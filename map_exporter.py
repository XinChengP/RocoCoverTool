#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""洛克王国地图 SWF → 可循环 MOV。

把手工导出地图的流程固化成可复用模块：

1. FFDec 导出地图 XML / 脚本 / 背景图 / 主时间轴首帧 SVG；
2. 解析主类构造函数里的 visible / removeChild / gotoAndStop 初始化；
3. 沿显示列表找出自动循环播放的叶子 Sprite，并计算最小公倍数循环周期；
4. 用主帧 SVG 作静态底图，把循环 Sprite 按原放置矩阵逐帧叠回去；
5. 生成偶数尺寸帧并用 ffmpeg 编码成 H.264 / ProRes MOV。

只依赖 Python 标准库和 Toolchain 里的 ffdec / magick / ffmpeg。
"""

from __future__ import annotations

import copy
import hashlib
import math
import re
import shutil
import threading
import time
import xml.etree.ElementTree as ET
from collections import defaultdict
from concurrent.futures import ThreadPoolExecutor, as_completed
from dataclasses import dataclass, field
from pathlib import Path

SVG_NS = "http://www.w3.org/2000/svg"
XLINK_NS = "http://www.w3.org/1999/xlink"
FFDEC_NS = "https://www.free-decompiler.com/flash"
ET.register_namespace("", SVG_NS)
ET.register_namespace("xlink", XLINK_NS)
ET.register_namespace("ffdec", FFDEC_NS)

MAP_CACHE_VERSION = "map-v1"
INVALID_FILENAME_RE = re.compile(r'[<>:"/\\|?*\x00-\x1f]')
MAX_LOOP_FRAMES = 600


class MapExportError(RuntimeError):
    pass


def safe_name(value: str, maxlen: int = 60) -> str:
    value = INVALID_FILENAME_RE.sub("_", str(value)).strip(" ._")
    value = re.sub(r"\s+", "_", value)
    value = value[:maxlen].rstrip(" ._")
    return value or "map"


def _local(tag: str) -> str:
    return tag.rsplit("}", 1)[-1]


def _attr(el, name: str) -> str | None:
    for key, value in el.attrib.items():
        if key == name or key.rsplit("}", 1)[-1] == name:
            return value
    return None


def _num(value, default: float = 0.0) -> float:
    try:
        return float(str(value).replace("px", "").strip())
    except Exception:
        return default


# ---------------------------------------------------------------------------
# 二维仿射矩阵：SWF matrix 与 SVG matrix 都是 [a b c d e f]
# x' = a*x + c*y + e, y' = b*x + d*y + f
# ---------------------------------------------------------------------------

IDENTITY = (1.0, 0.0, 0.0, 1.0, 0.0, 0.0)


def mat_mul(A, B):
    a, b, c, d, e, f = A
    g, h, i, j, k, l = B
    return (
        a * g + c * h,
        b * g + d * h,
        a * i + c * j,
        b * i + d * j,
        a * k + c * l + e,
        b * k + d * l + f,
    )


def mat_apply(M, x, y):
    a, b, c, d, e, f = M
    return a * x + c * y + e, b * x + d * y + f


def mat_invert(M):
    a, b, c, d, e, f = M
    det = a * d - b * c
    if abs(det) < 1e-12:
        return IDENTITY
    ia = d / det
    ib = -b / det
    ic = -c / det
    id_ = a / det
    return (ia, ib, ic, id_, -(ia * e + ic * f), -(ib * e + id_ * f))


def parse_swf_matrix(el) -> tuple[float, ...]:
    if el is None:
        return IDENTITY

    def f(key, default):
        value = el.get(key)
        if value in (None, ""):
            return default
        return float(value)

    return (
        f("scaleX", 1.0),
        f("rotateSkew0", 0.0),
        f("rotateSkew1", 0.0),
        f("scaleY", 1.0),
        f("translateX", 0.0) / 20.0,
        f("translateY", 0.0) / 20.0,
    )


def parse_svg_transform(text: str | None) -> tuple[float, ...]:
    if not text:
        return IDENTITY
    result = IDENTITY
    for match in re.finditer(r"(matrix|translate|scale)\s*\(([^)]*)\)", text):
        kind = match.group(1)
        vals = []
        for part in re.split(r"[,\s]+", match.group(2).strip()):
            if part:
                try:
                    vals.append(float(part))
                except ValueError:
                    vals.append(0.0)
        if kind == "matrix" and len(vals) >= 6:
            M = tuple(vals[:6])
        elif kind == "translate":
            M = (1.0, 0.0, 0.0, 1.0, vals[0] if vals else 0.0,
                 vals[1] if len(vals) > 1 else 0.0)
        elif kind == "scale":
            sx = vals[0] if vals else 1.0
            sy = vals[1] if len(vals) > 1 else sx
            M = (sx, 0.0, 0.0, sy, 0.0, 0.0)
        else:
            continue
        result = mat_mul(result, M)
    return result


def format_matrix(M) -> str:
    a, b, c, d, e, f = M
    return f"matrix({a:.6f}, {b:.6f}, {c:.6f}, {d:.6f}, {e:.6f}, {f:.6f})"


# ---------------------------------------------------------------------------
# SWF XML 模型
# ---------------------------------------------------------------------------

@dataclass
class SpriteInfo:
    sid: int
    frame_count: int
    frames: list[dict[int, dict]] = field(default_factory=list)
    labels: list[set[str]] = field(default_factory=list)
    class_name: str | None = None

    def placements_at(self, frame_no: int) -> dict[int, dict]:
        if not self.frames:
            return {}
        idx = max(1, min(len(self.frames), int(frame_no))) - 1
        return self.frames[idx]

    def frame_labels(self, frame_no: int) -> set[str]:
        if not self.labels:
            return set()
        idx = max(1, min(len(self.labels), int(frame_no))) - 1
        return self.labels[idx]


@dataclass
class MapAnalysis:
    stage_w: float = 960.0
    stage_h: float = 560.0
    fps: float = 24.0
    scene_name: str | None = None
    doc_class: str | None = None
    bg_id: int | None = None
    bg_file: Path | None = None
    bg_color: str | None = None
    hidden: set[str] = field(default_factory=set)
    removed: set[str] = field(default_factory=set)
    goto: dict[str, int] = field(default_factory=dict)
    animations: list[dict] = field(default_factory=list)
    overrides: list[dict] = field(default_factory=list)
    excluded_long: list[dict] = field(default_factory=list)
    cycle_frames: int = 1
    warnings: list[str] = field(default_factory=list)
    sprite_count: int = 0
    placement_count: int = 0


def _build_states(items) -> tuple[list[dict[int, dict]], list[set[str]]]:
    state: dict[int, dict] = {}
    frames: list[dict[int, dict]] = []
    labels: list[set[str]] = []
    pending_labels: set[str] = set()
    for it in items:
        ty = it.get("type", "")
        if ty == "ShowFrameTag":
            frames.append({k: dict(v) for k, v in state.items()})
            labels.append(set(pending_labels))
            pending_labels.clear()
            continue
        if ty == "FrameLabelTag":
            name = it.get("name")
            if name:
                pending_labels.add(name)
            continue
        if ty in ("RemoveObject2Tag", "RemoveObjectTag"):
            try:
                state.pop(int(it.get("depth", "0")), None)
            except ValueError:
                pass
            continue
        if not ty.startswith("PlaceObject"):
            continue
        try:
            depth = int(it.get("depth", "0"))
        except ValueError:
            continue
        old = state.get(depth)
        char_id = it.get("characterId")
        if char_id not in (None, ""):
            try:
                char = int(char_id)
            except ValueError:
                char = old["char"] if old else None
        else:
            char = old["char"] if old else None
        name = it.get("name") or (old["name"] if old else None)
        matrix_el = it.find("matrix")
        if matrix_el is not None:
            matrix = parse_swf_matrix(matrix_el)
        elif old is not None:
            matrix = old["M"]
        else:
            matrix = IDENTITY
        state[depth] = {
            "char": char,
            "name": name,
            "M": matrix,
            "depth": depth,
        }
    if not frames and state:
        frames.append({k: dict(v) for k, v in state.items()})
        labels.append(set(pending_labels))
    return frames, labels


def parse_scene_xml(xml_path: Path):
    root = ET.parse(xml_path).getroot()
    tags = root.find("tags")
    if tags is None:
        raise MapExportError("场景 XML 缺少 tags 节点")

    rect = root.find("displayRect")
    stage_w = 960.0
    stage_h = 560.0
    if rect is not None:
        try:
            xmin = float(rect.get("Xmin", "0")) / 20.0
            xmax = float(rect.get("Xmax", "19200")) / 20.0
            ymin = float(rect.get("Ymin", "0")) / 20.0
            ymax = float(rect.get("Ymax", "11200")) / 20.0
            stage_w = max(1.0, xmax - xmin)
            stage_h = max(1.0, ymax - ymin)
        except Exception:
            pass

    try:
        fps = float(root.get("frameRate", "24") or 24)
    except ValueError:
        fps = 24.0

    sprites: dict[int, SpriteInfo] = {}
    symbol_classes: dict[int, str] = {}
    main_items = []
    bg_color = None
    for tag in tags:
        ty = tag.get("type", "")
        if ty == "DefineSpriteTag":
            try:
                sid = int(tag.get("spriteId"))
                frame_count = int(tag.get("frameCount", "1"))
            except ValueError:
                continue
            sub = tag.find("subTags")
            frames, labels = _build_states(list(sub)) if sub is not None else ([], [])
            if not frames:
                frames = [{} for _ in range(max(1, frame_count))]
                labels = [set() for _ in range(max(1, frame_count))]
            sprites[sid] = SpriteInfo(
                sid=sid,
                frame_count=max(1, frame_count, len(frames)),
                frames=frames,
                labels=labels,
            )
        elif ty == "SymbolClassTag":
            ids_el = tag.find("tags")
            names_el = tag.find("names")
            ids = []
            if ids_el is not None:
                for item in ids_el:
                    if item.tag == "item" and (item.text or "").strip():
                        try:
                            ids.append(int(item.text.strip()))
                        except ValueError:
                            ids.append(None)
            names = []
            if names_el is not None:
                for item in names_el:
                    if item.tag == "item":
                        names.append((item.text or "").strip())
            for cid, name in zip(ids, names):
                if cid is not None and name:
                    symbol_classes[cid] = name
        elif ty == "SetBackgroundColorTag":
            color = tag.find("color")
            if color is not None:
                bg_color = color.get("rgb") or color.get("value") or _attr(color, "rgb")
        elif ty.startswith("PlaceObject") or ty.startswith("RemoveObject2") or ty == "ShowFrameTag":
            main_items.append(tag)

    main_frames, _ = _build_states(main_items)
    if not main_frames:
        main_frames = [{}]
    for sid, info in sprites.items():
        info.class_name = symbol_classes.get(sid)
    return {
        "stage_w": stage_w,
        "stage_h": stage_h,
        "fps": fps,
        "sprites": sprites,
        "symbol_classes": symbol_classes,
        "doc_class": symbol_classes.get(0),
        "root_frames": main_frames,
        "bg_color": bg_color,
    }


# ---------------------------------------------------------------------------
# AS3 脚本解析
# ---------------------------------------------------------------------------

def build_script_index(scripts_root: Path) -> dict[str, tuple[Path, str]]:
    index: dict[str, tuple[Path, str]] = {}
    simple_index: dict[str, tuple[Path, str]] = {}
    if not scripts_root.exists():
        return index
    for path in scripts_root.rglob("*.as"):
        try:
            text = path.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        pm = re.search(r"\bpackage\s+([\w.]+)", text)
        cm = re.search(
            r"\b(?:public\s+)?(?:dynamic\s+)?(?:final\s+)?class\s+(\w+)", text
        )
        if not cm:
            continue
        simple = cm.group(1)
        full = f"{pm.group(1)}.{simple}" if pm else simple
        index[full] = (path, text)
        simple_index.setdefault(simple, (path, text))
    for simple, value in simple_index.items():
        index.setdefault(simple, value)
    return index


def find_script(index: dict[str, tuple[Path, str]], class_name: str | None):
    if not class_name:
        return None
    if class_name in index:
        return index[class_name]
    simple = class_name.rsplit(".", 1)[-1]
    return index.get(simple)


def extract_function(text: str, name: str) -> str:
    pattern = (
        r"function\s+" + re.escape(name)
        + r"\s*\([^)]*\)\s*(?::\s*[*\w<>]+)?\s*\{"
    )
    match = re.search(pattern, text)
    if not match:
        return ""
    start = match.end() - 1
    depth = 0
    quote = ""
    escape = False
    for i in range(start, len(text)):
        ch = text[i]
        if quote:
            if escape:
                escape = False
            elif ch == "\\":
                escape = True
            elif ch == quote:
                quote = ""
            continue
        if ch in ("'", '"'):
            quote = ch
        elif ch == "{":
            depth += 1
        elif ch == "}":
            depth -= 1
            if depth == 0:
                return text[start + 1:i]
    return text[start + 1:]


def parse_constructor_rules(text: str, class_name: str) -> dict:
    simple = class_name.rsplit(".", 1)[-1]
    body = extract_function(text, simple)
    aliases: dict[str, str] = {}
    hidden: set[str] = set()
    removed: set[str] = set()
    goto: dict[str, int] = {}

    def resolve(expr: str) -> str | None:
        expr = expr.strip()
        match = re.search(r"\[\s*[\"']([^\"']+)[\"']\s*\]\s*$", expr)
        if match:
            return match.group(1)
        match = re.search(
            r"getChildByName\s*\(\s*[\"']([^\"']+)[\"']\s*\)", expr
        )
        if match:
            return match.group(1)
        base = expr.split(".")[-1]
        if base in aliases:
            return aliases[base]
        if re.fullmatch(r"\w+", expr):
            return expr
        return None

    for raw in re.split(r"[;\n]+", body):
        stmt = raw.strip()
        if not stmt:
            continue
        match = re.match(
            r"(?:var\s+)?(\w+)\s*=\s*(?:this\.)?(\w+)\s*\[\s*[\"']([^\"']+)[\"']\s*\]",
            stmt,
        )
        if match:
            aliases[match.group(1)] = match.group(3)
            continue
        match = re.match(
            r"(?:var\s+)?(\w+)\s*=\s*(?:this\.)?getChildByName\s*\(\s*[\"']([^\"']+)[\"']\s*\)",
            stmt,
        )
        if match:
            aliases[match.group(1)] = match.group(2)
            continue
        match = re.search(r"^(.+?)\.visible\s*=\s*(true|false)\s*$", stmt)
        if match:
            name = resolve(match.group(1))
            if name:
                if match.group(2) == "false":
                    hidden.add(name)
                else:
                    hidden.discard(name)
            continue
        match = re.search(
            r"^(.+?)\.parent\.removeChild\s*\(\s*(\w+)\s*\)\s*$", stmt
        )
        if match:
            arg = match.group(2)
            name = aliases.get(arg, arg)
            if name:
                removed.add(name)
            continue
        match = re.search(r"^.+?\.removeChild\s*\(\s*(.+?)\s*\)\s*$", stmt)
        if match:
            arg = match.group(1).strip()
            name = aliases.get(arg, arg)
            if name:
                removed.add(name)
            continue
        match = re.search(r"^(.+?)\.gotoAndStop\s*\(\s*(\d+)\s*\)\s*$", stmt)
        if match:
            name = resolve(match.group(1))
            if name:
                goto[name] = int(match.group(2))
            continue
    return {
        "hidden": hidden,
        "removed": removed,
        "goto": goto,
        "aliases": aliases,
        "ctor": body,
    }


def parse_timeline_stops(text: str) -> dict[int, str]:
    """返回 {0-based frame index: 该帧脚本源码}，只保留带 stop() 的帧。"""
    stops: dict[int, str] = {}
    for match in re.finditer(r"addFrameScript\s*\(([^)]*)\)", text):
        parts = [p.strip() for p in match.group(1).split(",") if p.strip()]
        for i in range(0, len(parts) - 1, 2):
            try:
                index = int(parts[i])
            except ValueError:
                continue
            body = extract_function(text, parts[i + 1])
            if re.search(r"(?<![\w.])stop\s*\(\s*\)", body):
                stops[index] = body
    return stops


def _scene_name_from_script(text: str) -> str | None:
    match = re.search(r"\bsceneName\s*=\s*[\"']([^\"']+)[\"']", text)
    if match:
        name = match.group(1).strip()
        if name:
            return name
    return None


# ---------------------------------------------------------------------------
# 分析显示列表
# ---------------------------------------------------------------------------

def analyze_scene(
    xml_path: Path,
    scripts_root: Path,
    bg_file: Path | None = None,
    max_loop_frames: int = MAX_LOOP_FRAMES,
) -> tuple[MapAnalysis, dict]:
    model = parse_scene_xml(xml_path)
    sprites: dict[int, SpriteInfo] = model["sprites"]
    symbol_classes: dict[int, str] = model["symbol_classes"]
    doc_class = model["doc_class"]
    scripts = build_script_index(scripts_root)

    rules = {"hidden": set(), "removed": set(), "goto": {}}
    scene_name = None
    doc_script = find_script(scripts, doc_class)
    if doc_script:
        doc_path, doc_text = doc_script
        rules = parse_constructor_rules(doc_text, doc_class)
        scene_name = _scene_name_from_script(doc_text)
    else:
        doc_path = None

    timeline_stops: dict[int, dict[int, str]] = {}
    for sid, info in sprites.items():
        if not info.class_name:
            continue
        found = find_script(scripts, info.class_name)
        if found:
            stops = parse_timeline_stops(found[1])
            if stops:
                timeline_stops[sid] = stops

    bg_id = None
    for sid, name in symbol_classes.items():
        if name == "BGImage" or name.endswith(".BGImage"):
            bg_id = sid
            break
    if bg_id is None and 1 in symbol_classes:
        bg_id = 1

    analysis = MapAnalysis(
        stage_w=model["stage_w"],
        stage_h=model["stage_h"],
        fps=model["fps"],
        scene_name=scene_name,
        doc_class=doc_class,
        bg_id=bg_id,
        bg_file=bg_file if bg_file and bg_file.is_file() else None,
        bg_color=model["bg_color"],
        hidden=set(rules["hidden"]),
        removed=set(rules["removed"]),
        goto=dict(rules["goto"]),
        sprite_count=len(sprites),
    )

    def classify(sid: int, name: str | None) -> tuple[str, int]:
        info = sprites.get(sid)
        if info is None:
            return "static", 1
        if info.frame_count <= 1:
            return "static", 1
        first_labels = info.frame_labels(1) if info.labels else set()
        all_labels = set().union(*info.labels) if info.labels else set()
        if "up" in first_labels or {"up", "over", "down"}.issubset(all_labels):
            return "static", info.frame_count
        if name and name.startswith("door_") and info.frame_count <= 4:
            return "static", info.frame_count
        stops = timeline_stops.get(sid, {})
        if 0 in stops:
            return "static", info.frame_count
        if stops:
            # 播放到 stop() 所在帧后停住：最终静止画面应是 stop 帧而不是第 1 帧
            rest = max(stops.keys()) + 1
            rest = max(1, min(info.frame_count, rest))
            return "oneshot", rest
        return "loop", info.frame_count

    raw_anims: list[dict] = []
    overrides: list[dict] = []
    removed_instances: list[dict] = []

    def walk(placements: dict, parent_matrix, path: str, depth_guard: int = 0,
             root_char: int | None = None, z_path: tuple = ()):
        if depth_guard > 64:
            return
        for depth in sorted(placements):
            p = placements[depth]
            char = p["char"]
            name = p["name"]
            if not char:
                continue
            if name and (name in analysis.hidden or name in analysis.removed):
                removed_instances.append({"sid": char, "name": name})
                continue
            matrix = mat_mul(parent_matrix, p["M"])
            z_key = z_path + (depth,)
            top_char = root_char if root_char is not None else char
            analysis.placement_count += 1
            if name and name in analysis.goto:
                info = sprites.get(char)
                if info is not None:
                    frame_no = max(1, min(info.frame_count, analysis.goto[name]))
                    if frame_no > 1 or info.frame_count > 1:
                        overrides.append({
                            "sid": char,
                            "name": name,
                            "frame": frame_no,
                            "M": matrix,
                            "root_char": top_char,
                            "z_key": z_key,
                        })
                        continue
            info = sprites.get(char)
            if info is None:
                continue
            kind, frames = classify(char, name)
            if kind == "loop":
                raw_anims.append({
                    "sid": char,
                    "name": name or f"sprite_{char}",
                    "frames": frames,
                    "M": matrix,
                    "path": path,
                    "root_char": top_char,
                    "z_key": z_key,
                })
            elif kind == "oneshot":
                # 首次播放会停在 stop 帧，用该帧作为静态叠加层
                overrides.append({
                    "sid": char,
                    "name": name,
                    "frame": frames,
                    "M": matrix,
                    "root_char": top_char,
                    "z_key": z_key,
                })
                continue
            else:
                walk(
                    info.placements_at(1),
                    matrix,
                    f"{path}/{char}@{depth}",
                    depth_guard + 1,
                    top_char,
                    z_key,
                )

    walk(model["root_frames"][0], IDENTITY, "")

    # 去掉同一角色的重复路径（同一角色在多个位置时无法用一个实例表示）
    by_sid: dict[int, list[dict]] = {}
    for anim in raw_anims:
        by_sid.setdefault(anim["sid"], []).append(anim)
    candidates: list[dict] = []
    for sid, items in by_sid.items():
        if len(items) == 1:
            candidates.append(items[0])
        else:
            analysis.warnings.append(
                f"Sprite {sid} 在地图中出现 {len(items)} 个活动实例，"
                "暂只保留首个实例。"
            )
            candidates.append(items[0])
    analysis.animations = []
    for anim in candidates:
        if anim["frames"] > max_loop_frames:
            analysis.excluded_long.append(anim)
            analysis.warnings.append(
                f"动画 {anim['name']}（Sprite {anim['sid']}）共 {anim['frames']} 帧，"
                f"超过单层上限 {max_loop_frames} 帧，按静态首帧保留。"
            )
        else:
            analysis.animations.append(anim)

    cycle = 1
    for anim in analysis.animations:
        cycle = cycle // math.gcd(cycle, anim["frames"]) * anim["frames"]
    if cycle > max_loop_frames and analysis.animations:
        longest = max(a["frames"] for a in analysis.animations)
        analysis.warnings.append(
            f"多个循环层的最小公倍数周期为 {cycle} 帧，超过上限 "
            f"{max_loop_frames} 帧；改用最长层 {longest} 帧作为循环周期，"
            "其余动画会在循环点提前复位。"
        )
        cycle = longest
    analysis.cycle_frames = max(1, int(cycle))
    analysis.overrides = overrides
    model["scripts"] = scripts
    model["doc_path"] = doc_path
    return analysis, model


# ---------------------------------------------------------------------------
# SVG 处理
# ---------------------------------------------------------------------------

def _bg_rect_patch(root, stage_w: float, stage_h: float, bg_name: str | None,
                   include_bg: bool = True):
    target = None
    parent = None
    parent_map = {child: par for par in root.iter() for child in par}
    for el in root.iter():
        if _local(el.tag) != "rect":
            continue
        w = _num(el.get("width"), -1)
        h = _num(el.get("height"), -1)
        if abs(w - stage_w) <= 1.0 and abs(h - stage_h) <= 1.0:
            target = el
            parent = parent_map.get(el)
            break
    if not include_bg:
        if target is not None and parent is not None:
            parent.remove(target)
        return
    if target is None:
        groups = [c for c in list(root) if _local(c.tag) == "g"]
        parent = groups[0] if groups else root
        target_index = 0
    else:
        target_index = list(parent).index(target)
    if not bg_name:
        return
    image = ET.Element(f"{{{SVG_NS}}}image")
    image.set("x", "0")
    image.set("y", "0")
    image.set("width", f"{stage_w:g}")
    image.set("height", f"{stage_h:g}")
    image.set("preserveAspectRatio", "none")
    image.set(f"{{{XLINK_NS}}}href", bg_name)
    if target is not None:
        parent.remove(target)
    parent.insert(target_index, image)


def patch_base_svg(
    main_svg: Path,
    out_svg: Path,
    stage_w: float,
    stage_h: float,
    target_w: int,
    target_h: int,
    bg_name: str | None,
    remove_names: set[str],
    remove_chars: set[int],
    stage_root_keep: set[int] | None = None,
    include_bg: bool = True,
) -> None:
    tree = ET.parse(main_svg)
    root = tree.getroot()
    _bg_rect_patch(root, stage_w, stage_h, bg_name, include_bg)

    # 只保留指定顶层舞台对象（用于按深度拆出底图分层，保持动画与静态元素前后关系）
    if stage_root_keep is not None:
        stage_group = None
        for child in root:
            if _local(child.tag) == "g":
                stage_group = child
                break
        if stage_group is not None:
            for child in list(stage_group):
                if _local(child.tag) != "use":
                    continue
                char_text = _attr(child, "characterId")
                try:
                    char = int(char_text) if char_text not in (None, "") else None
                except ValueError:
                    char = None
                if char not in stage_root_keep:
                    stage_group.remove(child)

    parent_map = {child: par for par in root.iter() for child in par}
    to_remove = []
    for el in root.iter():
        if _local(el.tag) != "use":
            continue
        ident = el.get("id")
        char_text = _attr(el, "characterId")
        try:
            char = int(char_text) if char_text not in (None, "") else None
        except ValueError:
            char = None
        if (ident and ident in remove_names) or (char in remove_chars):
            to_remove.append(el)
    for el in to_remove:
        parent = parent_map.get(el)
        if parent is not None:
            parent.remove(el)

    root.set("width", f"{target_w}px")
    root.set("height", f"{target_h}px")
    root.set("viewBox", f"0 0 {stage_w:g} {stage_h:g}")
    out_svg.parent.mkdir(parents=True, exist_ok=True)
    xml = ET.tostring(root, encoding="unicode")
    out_svg.write_text(
        '<?xml version="1.0" encoding="UTF-8" standalone="no"?>\n' + xml,
        encoding="utf-8",
    )


def stage_root_uses(main_svg: Path) -> list[tuple[int | None, str]]:
    """返回主 SVG 顶层舞台 <g> 下按绘制顺序排列的 <use>（characterId, id）。"""
    try:
        tree = ET.parse(main_svg)
    except Exception:
        return []
    root = tree.getroot()
    stage = None
    for child in root:
        if _local(child.tag) == "g":
            stage = child
            break
    if stage is None:
        return []
    out: list[tuple[int | None, str]] = []
    for child in stage:
        if _local(child.tag) != "use":
            continue
        char_text = _attr(child, "characterId")
        try:
            char = int(char_text) if char_text not in (None, "") else None
        except ValueError:
            char = None
        out.append((char, child.get("id") or ""))
    return out


def plan_base_bands(stage_roots: list[tuple[int | None, str]],
                    analysis) -> list[dict]:
    """按顶层舞台对象拆底图分层，并把动画/覆盖层挂到对应的前后位置。"""
    root_chars = {c for c, _n in stage_roots if c is not None}
    anim_by: dict = defaultdict(list)
    for idx, anim in enumerate(analysis.animations):
        anim_by[anim.get("root_char")].append(
            (anim.get("z_key") or (), "anim", idx)
        )
    ov_by: dict = defaultdict(list)
    for idx, item in enumerate(analysis.overrides):
        ov_by[item.get("root_char")].append(
            (item.get("z_key") or (), "override", idx)
        )
    keys = list(anim_by.keys()) + list(ov_by.keys())
    if (not stage_roots
            or any(k is None or k not in root_chars for k in keys)):
        items = (
            [("anim", i) for i in range(len(analysis.animations))]
            + [("override", i) for i in range(len(analysis.overrides))]
        )
        return [{"roots": [c for c, _n in stage_roots], "items": items,
                 "keep_all": True}]

    bands: list[dict] = []
    pending: list[int] = []
    for char, _name in stage_roots:
        if char is None:
            pending.append(char)
            continue
        items = sorted(
            anim_by.get(char, []) + ov_by.get(char, []),
            key=lambda x: x[0],
        )
        if items:
            if pending:
                bands.append({"roots": pending[:], "items": []})
                pending = []
            bands.append({
                "roots": [char],
                "items": [(kind, idx) for _z, kind, idx in items],
            })
        else:
            pending.append(char)
    if pending:
        bands.append({"roots": pending[:], "items": []})
    return bands


def make_layer_svg(
    frame_svg: Path,
    out_svg: Path,
    placement: tuple[float, ...],
    stage_scale: float,
) -> tuple[int, int, int, int]:
    """把独立 Sprite 帧套上地图放置矩阵，输出一张 stage 尺度的图层 SVG。

    返回 (像素宽, 像素高, 合成 x, 合成 y)。
    """
    tree = ET.parse(frame_svg)
    root = tree.getroot()
    source_w = _num(root.get("width"), 0.0)
    source_h = _num(root.get("height"), 0.0)
    if source_w <= 0 or source_h <= 0:
        vb = root.get("viewBox")
        if vb:
            vals = [float(x) for x in re.split(r"[\s,]+", vb.strip()) if x]
            if len(vals) == 4:
                source_w, source_h = vals[2], vals[3]
    source_w = max(1.0, source_w)
    source_h = max(1.0, source_h)

    outer = IDENTITY
    for child in list(root):
        if _local(child.tag) == "g" and child.get("transform"):
            outer = parse_svg_transform(child.get("transform"))
            break
    # N = placement * inverse(outer)：视图坐标 → stage 坐标
    N = mat_mul(placement, mat_invert(outer))
    corners = [(0.0, 0.0), (source_w, 0.0), (source_w, source_h), (0.0, source_h)]
    points = [mat_apply(N, x, y) for x, y in corners]
    min_x = min(p[0] for p in points)
    max_x = max(p[0] for p in points)
    min_y = min(p[1] for p in points)
    max_y = max(p[1] for p in points)
    box_w = max(1e-6, max_x - min_x)
    box_h = max(1e-6, max_y - min_y)
    px_w = max(1, int(round(box_w * stage_scale)))
    px_h = max(1, int(round(box_h * stage_scale)))

    new_root = ET.Element(
        f"{{{SVG_NS}}}svg",
        {
            "width": f"{px_w}px",
            "height": f"{px_h}px",
            "viewBox": f"{min_x:.6f} {min_y:.6f} {box_w:.6f} {box_h:.6f}",
        },
    )
    group = ET.SubElement(new_root, f"{{{SVG_NS}}}g")
    group.set("transform", format_matrix(N))
    for child in list(root):
        if _local(child.tag) == "defs":
            new_root.append(copy.deepcopy(child))
        else:
            group.append(copy.deepcopy(child))
    out_svg.parent.mkdir(parents=True, exist_ok=True)
    xml = ET.tostring(new_root, encoding="unicode")
    out_svg.write_text(
        '<?xml version="1.0" encoding="UTF-8" standalone="no"?>\n' + xml,
        encoding="utf-8",
    )
    return (
        px_w,
        px_h,
        int(round(min_x * stage_scale)),
        int(round(min_y * stage_scale)),
    )


# ---------------------------------------------------------------------------
# 导出器
# ---------------------------------------------------------------------------

@dataclass
class MapExportOptions:
    swf: Path
    out_dir: Path
    filename: str = ""
    target_long_edge: int = 4096
    duration: float = 10.0
    fps: float | None = None
    codec: str = "h264"
    max_loop_frames: int = MAX_LOOP_FRAMES
    overwrite: bool = True
    on_log: object = None
    on_progress: object = None
    stop_event: threading.Event | None = None


class MapExporter:
    def __init__(self, tool, cache_root: Path):
        self.tool = tool
        self.cache_root = Path(cache_root)

    # -- 外部命令 -----------------------------------------------------

    def _canceled(self) -> bool:
        ev = getattr(self, "_stop_event", None)
        return bool(ev is not None and ev.is_set())

    def _check_cancel(self) -> None:
        if self._canceled():
            raise MapExportError("已取消")

    def _run(self, cmd: list[str], label: str, timeout: float = 900,
             announce: bool = True) -> list[str]:
        self._check_cancel()
        if announce and self._log_cb:
            self._log_cb(label)
        code, lines = self.tool.run_command(
            cmd, cancel=getattr(self, "_stop_event", None), timeout=timeout
        )
        if code == -999:
            raise MapExportError("已取消")
        if code != 0:
            tail = "\n".join(lines[-8:]) if lines else f"退出码 {code}"
            raise MapExportError(f"{label}失败：{tail}")
        return lines

    def _render(self, svg: Path, png: Path, label: str,
                announce: bool = True) -> None:
        png.parent.mkdir(parents=True, exist_ok=True)
        cmd = [
            self.tool.magick, "-background", "none", str(svg),
            "-depth", "8", str(png),
        ]
        self._run(cmd, label, timeout=300, announce=announce)
        if not png.is_file() or png.stat().st_size == 0:
            raise MapExportError(f"SVG 渲染失败：{svg.name}")

    def _prepare_bg_image(self, bg_file: Path, cache_dir: Path,
                          target_w: int, target_h: int) -> str:
        """把 960×560 左右的底图用 Lanczos 预放大到目标尺寸并轻微锐化。

        直接让 SVG 渲染器缩放内嵌位图会偏软；预放大后 base SVG 里的 <image>
        与输出像素 1:1，底图边缘更清晰。结果按目标尺寸缓存。
        """
        bg_up = cache_dir / f"bg_up_{target_w}x{target_h}.png"
        if not bg_up.is_file() or bg_up.stat().st_size == 0:
            src_w = src_h = 0
            code, out, _err = self.tool.run_capture(
                [self.tool.magick, "identify", "-format", "%w %h", str(bg_file)],
                timeout=30,
            )
            if code == 0 and out:
                parts = out.strip().split()
                if len(parts) >= 2:
                    try:
                        src_w, src_h = int(parts[0]), int(parts[1])
                    except ValueError:
                        src_w = src_h = 0
            cmd = [
                self.tool.magick, str(bg_file),
                "-filter", "Lanczos",
                "-resize", f"{target_w}x{target_h}!",
            ]
            if src_w > 0 and max(target_w / src_w, target_h / src_h) > 1.1:
                cmd += ["-unsharp", "0x0.6+0.7+0.008"]
            cmd += ["-depth", "8", str(bg_up)]
            try:
                self._run(cmd, "高质量放大底图", timeout=300, announce=False)
            except MapExportError:
                # 失败则退回直接复制原图，不阻塞导出
                try:
                    bg_up.unlink(missing_ok=True)
                except OSError:
                    pass
                bg_copy = cache_dir / bg_file.name
                if bg_copy.resolve() != bg_file.resolve():
                    shutil.copy2(bg_file, bg_copy)
                return bg_copy.name
        return bg_up.name

    def _report(self, fraction: float, text: str) -> None:
        if self._progress_cb:
            try:
                self._progress_cb(max(0.0, min(1.0, fraction)), text)
            except Exception:
                pass

    def _log(self, message: str) -> None:
        if self._log_cb and message:
            try:
                self._log_cb(message)
            except Exception:
                pass

    def _ffprobe_check(self, path: Path) -> None:
        try:
            if path.is_file() and path.stat().st_size > 0:
                return
        except OSError:
            pass
        raise MapExportError("ffmpeg 没有生成有效的 MOV 文件")

    # -- 主流程 -------------------------------------------------------

    def export(self, options: MapExportOptions) -> Path:
        swf = Path(options.swf)
        if not swf.is_file():
            raise MapExportError(f"找不到地图 SWF：{swf}")
        if not getattr(self.tool, "ffdec_ok", False):
            raise MapExportError("未配置 FFDec（ffdec-cli.exe）")
        if not getattr(self.tool, "magick_ok", False):
            raise MapExportError("未配置 ImageMagick（magick.exe）")
        if not getattr(self.tool, "ffmpeg_ok", False):
            raise MapExportError("未配置 FFmpeg（ffmpeg.exe）")

        self._stop_event = options.stop_event
        self._log_cb = options.on_log
        self._progress_cb = options.on_progress
        self._check_cancel()

        started = time.time()
        out_dir = Path(options.out_dir)
        out_dir.mkdir(parents=True, exist_ok=True)
        self._log(f"分析地图：{swf}")
        self._report(0.01, f"分析地图：{swf}")

        cache_dir = self._cache_dir(swf)
        self._ensure_ffdec_cache(swf, cache_dir)

        bg_dir = cache_dir / "images"
        bg_file = self._find_bg_file(bg_dir)
        xml_path = cache_dir / "scene.xml"
        analysis, model = analyze_scene(
            xml_path,
            cache_dir / "scripts",
            bg_file=bg_file,
            max_loop_frames=options.max_loop_frames,
        )
        self._report(0.18, "地图结构解析完成")
        self._log_analysis(analysis)

        bg_id = analysis.bg_id
        if bg_id is not None:
            bg_file = self._ensure_bg_image(swf, bg_dir, bg_id)
            if bg_file is not None:
                analysis.bg_file = bg_file
        # 没有 BGImage 时，如果导出的第一张图不是背景，仍不改主帧。

        fps = float(options.fps or analysis.fps or 24.0)
        fps = max(1.0, min(60.0, fps))
        target = max(256, min(8192, int(options.target_long_edge)))
        stage_w = analysis.stage_w
        stage_h = analysis.stage_h
        scale = target / max(stage_w, stage_h)
        target_w = max(1, int(round(stage_w * scale)))
        target_h = max(1, int(round(stage_h * scale)))

        title = analysis.scene_name or swf.parent.name or swf.stem
        title = safe_name(title, 40)
        res_label = "4K" if target in (3840, 4096) else f"{target}px"
        auto_name = f"{title}_{res_label}_loop.mov"
        filename = safe_name(Path(options.filename).name, 120) if options.filename else ""
        if filename:
            if not filename.lower().endswith(".mov"):
                filename += ".mov"
        else:
            filename = auto_name
        out_mov = out_dir / filename
        if out_mov.exists() and not options.overwrite:
            raise MapExportError(f"输出文件已存在：{out_mov}")

        staging = out_dir / f".map_export_{safe_name(out_mov.stem, 40)}"
        if staging.exists():
            shutil.rmtree(staging, ignore_errors=True)
        staging.mkdir(parents=True, exist_ok=True)

        try:
            cycle = analysis.cycle_frames
            max_cycle = max(1, int(options.max_loop_frames))
            if cycle > max_cycle:
                analysis.warnings.append(
                    f"循环周期 {cycle} 帧超过上限 {max_cycle}，截取前 {max_cycle} 帧。"
                )
                cycle = max_cycle
                analysis.cycle_frames = cycle
            repeats = max(1, int(math.ceil(max(0.1, options.duration) * fps / cycle)))
            total_frames = repeats * cycle

            self._log("准备底图与动画图层 SVG…")
            self._report(0.22, "导出主帧与动画图层 SVG…")
            remove_names = set(analysis.hidden) | set(analysis.removed) | set(analysis.goto)
            anim_ids = {a["sid"] for a in analysis.animations}
            override_ids = {o["sid"] for o in analysis.overrides}
            sprite_ids = sorted(anim_ids | override_ids)
            sprites_svg = cache_dir / "sprites_svg"
            self._ensure_sprites_svg(swf, sprites_svg, sprite_ids)

            bg_name = None
            if analysis.bg_file and analysis.bg_file.is_file():
                bg_name = self._prepare_bg_image(
                    analysis.bg_file, cache_dir, target_w, target_h
                )
            main_svg = self._main_frame_svg(cache_dir / "main_svg")
            stage_roots = stage_root_uses(main_svg)
            bands = plan_base_bands(stage_roots, analysis)
            self._log(
                f"渲染底图 {target_w}×{target_h}（按深度分 {len(bands)} 层）…"
            )
            self._report(0.30, f"渲染底图 {target_w}×{target_h}…")
            for bi, band in enumerate(bands):
                band_svg = cache_dir / f"base_stage_{bi}.svg"
                patch_base_svg(
                    main_svg, band_svg, stage_w, stage_h, target_w, target_h,
                    bg_name if bi == 0 else None, remove_names,
                    anim_ids | override_ids,
                    stage_root_keep=(None if band.get("keep_all")
                                     else set(band["roots"])),
                    include_bg=(bi == 0),
                )
                band_png = staging / f"base_{bi}.png"
                self._render(band_svg, band_png, f"渲染底图 {bi + 1}/{len(bands)}",
                             announce=False)
                band["png"] = band_png

            # 预处理放置：动画实例 → 图层
            layers = []
            for index, anim in enumerate(analysis.animations):
                folder = self._find_sprite_dir(sprites_svg, anim["sid"])
                frame_files = self._sprite_frames(folder)
                if not frame_files:
                    raise MapExportError(f"找不到 Sprite {anim['sid']} 的 SVG 帧")
                layers.append({
                    "anim": anim,
                    "index": index,
                    "frames": frame_files,
                })
            override_layers = []
            for index, item in enumerate(analysis.overrides):
                folder = self._find_sprite_dir(sprites_svg, item["sid"])
                frame_files = self._sprite_frames(folder)
                if not frame_files:
                    raise MapExportError(f"找不到 Sprite {item['sid']} 的 SVG 帧")
                fi = max(1, min(len(frame_files), item["frame"])) - 1
                override_layers.append({
                    "item": item,
                    "index": index,
                    "frame": frame_files[fi],
                })

            # 渲染需要叠加的独立帧
            layer_tasks = []
            total_tasks = 0
            for layer in layers:
                n = min(len(layer["frames"]), cycle) if cycle else len(layer["frames"])
                layer["count"] = n
                for fi in range(n):
                    total_tasks += 1
                    layer_tasks.append((layer, fi))
            for layer in override_layers:
                total_tasks += 1
                layer_tasks.append((layer, 0))

            wrap_dir = staging / "wrap"
            layer_dir = staging / "layers"
            wrap_dir.mkdir(parents=True, exist_ok=True)
            layer_dir.mkdir(parents=True, exist_ok=True)

            def render_layer(task):
                layer, fi = task
                self._check_cancel()
                if "anim" in layer:
                    anim = layer["anim"]
                    frame_file = layer["frames"][fi]
                    key = f"a{layer['index']}_{fi:04d}"
                    placement = anim["M"]
                else:
                    item = layer["item"]
                    frame_file = layer["frame"]
                    key = f"o{layer['index']}"
                    placement = item["M"]
                wrap = wrap_dir / f"{key}.svg"
                png = layer_dir / f"{key}.png"
                px_w, px_h, ox, oy = make_layer_svg(
                    frame_file, wrap, placement, scale
                )
                self._render(wrap, png, f"渲染图层 {key}", announce=False)
                return key, png, ox, oy, px_w, px_h

            self._log(f"渲染 {total_tasks} 张动画图层…")
            self._report(0.36, f"渲染 {total_tasks} 张动画图层…")
            rendered: dict[str, tuple[Path, int, int]] = {}
            done = 0
            workers = 2 if target > 4096 else 4
            with ThreadPoolExecutor(max_workers=workers) as pool:
                futures = [pool.submit(render_layer, task) for task in layer_tasks]
                try:
                    for future in as_completed(futures):
                        self._check_cancel()
                        key, png, ox, oy, _pw, _ph = future.result()
                        rendered[key] = (png, ox, oy)
                        done += 1
                        self._report(
                            0.36 + 0.34 * done / max(1, total_tasks),
                            f"渲染图层 {done}/{total_tasks}",
                        )
                except Exception:
                    for future in futures:
                        future.cancel()
                    raise

            # 合成循环帧
            frame_dir = staging / "frames"
            if frame_dir.exists():
                shutil.rmtree(frame_dir, ignore_errors=True)
            frame_dir.mkdir(parents=True, exist_ok=True)
            self._log(f"合成 {cycle} 帧循环画面…")
            self._report(0.71, f"合成 {cycle} 帧循环画面…")

            # 每个底图分层 + 其上的动画/覆盖层，按 SWF 显示列表深度交错合成
            band_cmds = []
            for band in bands:
                ordered: list[tuple[str, int, tuple[Path, int, int] | None]] = []
                for kind, idx in band["items"]:
                    if kind == "override":
                        entry = rendered.get(f"o{idx}")
                        if entry:
                            ordered.append(("static", idx, entry))
                    else:
                        ordered.append(("anim", idx, None))
                band_cmds.append((band["png"], ordered))

            anim_cmds: list[list[tuple[Path, int, int]]] = []
            for t in range(cycle):
                frame_layers: list[tuple[Path, int, int]] = []
                for band_png, ordered in band_cmds:
                    frame_layers.append((band_png, 0, 0))
                    for kind, idx, entry in ordered:
                        if kind == "static":
                            png, ox, oy = entry
                            frame_layers.append((png, ox, oy))
                        else:
                            layer = layers[idx]
                            n = max(1, min(layer["count"], len(layer["frames"])))
                            fi = t % n
                            found = rendered.get(f"a{idx}_{fi:04d}")
                            if found:
                                png, ox, oy = found
                                frame_layers.append((png, ox, oy))
                anim_cmds.append(frame_layers)

            compose_workers = 2 if target > 4096 else 3

            def compose_one(t: int):
                self._check_cancel()
                out_png = frame_dir / f"frame_{t + 1:04d}.png"
                cmd = [self.tool.magick]
                for png, ox, oy in anim_cmds[t]:
                    if ox == 0 and oy == 0:
                        cmd += ["(", str(png), ")"]
                    else:
                        cmd += [
                            "(", str(png), "-repage",
                            f"{ox:+d}{oy:+d}", ")",
                        ]
                cmd += [
                    "-background", "none", "-layers", "flatten",
                    "-depth", "8", str(out_png),
                ]
                self._run(cmd, f"合成第 {t + 1}/{cycle} 帧", timeout=300,
                          announce=False)
                if not out_png.is_file():
                    raise MapExportError(f"第 {t + 1} 帧合成失败")
                return t

            done = 0
            with ThreadPoolExecutor(max_workers=compose_workers) as pool:
                futures = [pool.submit(compose_one, t) for t in range(cycle)]
                try:
                    for future in as_completed(futures):
                        self._check_cancel()
                        future.result()
                        done += 1
                        self._report(
                            0.71 + 0.20 * done / max(1, cycle),
                            f"合成 {done}/{cycle} 帧",
                        )
                except Exception:
                    for future in futures:
                        future.cancel()
                    raise

            # 编码
            even_w = target_w - target_w % 2
            even_h = target_h - target_h % 2
            if even_w != target_w or even_h != target_h:
                self._log(
                    f"编码前裁掉 1px 奇数边：{target_w}×{target_h} → {even_w}×{even_h}"
                )
            self._log(f"编码 MOV（{repeats} 个循环，共 {total_frames} 帧）…")
            self._report(0.92, f"编码 MOV（{repeats} 个循环，共 {total_frames} 帧）…")
            temp_mov = staging / "output.mov"
            cmd = [
                self.tool.ffmpeg, "-hide_banner", "-y",
                "-framerate", f"{fps:.4f}",
                "-stream_loop", str(max(0, repeats - 1)),
                "-start_number", "1",
                "-i", str(frame_dir / "frame_%04d.png"),
            ]
            vf = []
            if even_w != target_w or even_h != target_h:
                vf.append(f"crop={even_w}:{even_h}:0:0")
            vf.append("scale=out_color_matrix=bt709:out_range=tv")
            if options.codec == "prores":
                cmd += ["-c:v", "prores_ks", "-profile:v", "3",
                        "-pix_fmt", "yuv422p10le", "-vendor", "apl0",
                        "-qscale:v", "4",
                        "-colorspace", "bt709", "-color_primaries", "bt709",
                        "-color_trc", "bt709"]
            else:
                cmd += ["-c:v", "libx264", "-preset", "slow",
                        "-crf", "10", "-pix_fmt", "yuv420p",
                        "-tune", "animation",
                        "-colorspace", "bt709", "-color_primaries", "bt709",
                        "-color_trc", "bt709", "-color_range", "tv"]
            cmd += ["-sws_flags", "accurate_rnd+full_chroma_int"]
            if vf:
                cmd += ["-vf", ",".join(vf)]
            cmd += [
                "-frames:v", str(total_frames),
                "-movflags", "+faststart", "-an", str(temp_mov),
            ]
            self._run(cmd, "ffmpeg 编码循环 MOV", timeout=3600)
            self._ffprobe_check(temp_mov)
            if out_mov.exists():
                out_mov.unlink()
            shutil.move(str(temp_mov), str(out_mov))
            elapsed = time.time() - started
            done_text = (
                f"完成：{out_mov.name} · {even_w}×{even_h} · {fps:.0f}fps · "
                f"{total_frames} 帧 · 用时 {elapsed:.1f}s"
            )
            self._log(done_text)
            self._report(1.0, done_text)
            return out_mov
        finally:
            shutil.rmtree(staging, ignore_errors=True)

    # -- 缓存与 FFDec -------------------------------------------------

    def _cache_dir(self, swf: Path) -> Path:
        stat = swf.stat()
        token = hashlib.sha1(
            f"{swf.resolve()}|{stat.st_size}|{stat.st_mtime_ns}".encode("utf-8")
        ).hexdigest()[:10]
        folder = self.cache_root / "maps" / f"{safe_name(swf.parent.name or swf.stem, 32)}_{token}"
        marker = folder / "cache_version.txt"
        if folder.exists():
            try:
                current = marker.read_text(encoding="utf-8").strip()
            except OSError:
                current = ""
            if current != MAP_CACHE_VERSION:
                shutil.rmtree(folder, ignore_errors=True)
        folder.mkdir(parents=True, exist_ok=True)
        try:
            marker.write_text(MAP_CACHE_VERSION, encoding="utf-8")
        except OSError:
            pass
        return folder

    def _ensure_ffdec_cache(self, swf: Path, cache_dir: Path) -> None:
        xml_path = cache_dir / "scene.xml"
        xml_ok = False
        if xml_path.is_file():
            try:
                ET.parse(xml_path)
                xml_ok = True
            except Exception:
                try:
                    xml_path.unlink()
                except OSError:
                    pass
        if not xml_ok:
            self._run(
                [self.tool.ffdec, "-swf2xml", str(swf), str(xml_path)],
                "解析地图 XML…", timeout=300,
            )
        scripts_dir = cache_dir / "scripts"
        has_scripts = scripts_dir.exists() and any(scripts_dir.rglob("*.as"))
        if not has_scripts:
            if scripts_dir.exists():
                shutil.rmtree(scripts_dir, ignore_errors=True)
            scripts_dir.mkdir(parents=True, exist_ok=True)
            self._run(
                [
                    self.tool.ffdec, "-format", "script:as",
                    "-export", "script", str(scripts_dir), str(swf),
                ],
                "导出地图脚本…", timeout=300,
            )
        main_dir = cache_dir / "main_svg"
        main_svg = self._main_frame_svg(main_dir, required=False)
        main_ok = False
        if main_svg is not None:
            try:
                ET.parse(main_svg)
                main_ok = True
            except Exception:
                pass
        if not main_ok:
            if main_dir.exists():
                shutil.rmtree(main_dir, ignore_errors=True)
            main_dir.mkdir(parents=True, exist_ok=True)
            self._run(
                [
                    self.tool.ffdec, "-config", "export.zoom=1",
                    "-format", "frame:svg", "-export", "frame",
                    str(main_dir), str(swf),
                ],
                "导出地图主帧 SVG…", timeout=300,
            )

    def _main_frame_svg(self, main_dir: Path, required: bool = True) -> Path | None:
        if main_dir.exists():
            svgs = sorted(main_dir.glob("*.svg"), key=lambda p: (
                0 if p.stem.isdigit() else 1,
                int(p.stem) if p.stem.isdigit() else 0,
                p.name.lower(),
            ))
            if svgs:
                return svgs[0]
        if required:
            raise MapExportError("FFDec 没有生成主帧 SVG")
        return None

    def _ensure_bg_image(self, swf: Path, bg_dir: Path, bg_id: int) -> Path | None:
        if bg_dir.exists():
            existing = self._find_bg_file(bg_dir)
            if existing is not None:
                return existing
        bg_dir.mkdir(parents=True, exist_ok=True)
        try:
            self._run(
                [
                    self.tool.ffdec, "-selectid", str(bg_id),
                    "-format", "image:png", "-export", "image",
                    str(bg_dir), str(swf),
                ],
                f"导出背景图（Sprite/Image {bg_id}）…", timeout=120,
            )
        except MapExportError as exc:
            if self._log_cb:
                self._log_cb(f"背景图导出失败，将沿用主帧底色：{exc}")
            return None
        return self._find_bg_file(bg_dir)

    def _find_bg_file(self, bg_dir: Path) -> Path | None:
        if not bg_dir.exists():
            return None
        pngs = sorted(bg_dir.glob("*.png"))
        if not pngs:
            return None
        named = [p for p in pngs if "BGImage" in p.name]
        return (named or pngs)[0]

    def _ensure_sprites_svg(self, swf: Path, out_dir: Path, sprite_ids: list[int]) -> None:
        if not sprite_ids:
            return
        complete = True
        for sid in sprite_ids:
            folder = self._find_sprite_dir(out_dir, sid)
            if folder is None or not self._sprite_frames(folder):
                complete = False
                break
        if complete:
            return
        if out_dir.exists():
            shutil.rmtree(out_dir, ignore_errors=True)
        out_dir.mkdir(parents=True, exist_ok=True)
        cmd = [
            self.tool.ffdec, "-config", "export.zoom=1",
            "-selectid", ",".join(str(x) for x in sprite_ids),
            "-format", "sprite:svg", "-export", "sprite",
            str(out_dir), str(swf),
        ]
        self._run(cmd, "导出动画 Sprite SVG…", timeout=600)

    def _find_sprite_dir(self, root: Path, sid: int) -> Path | None:
        if not root.exists():
            return None
        exact = root / f"DefineSprite_{sid}"
        if exact.is_dir():
            return exact
        prefix = f"DefineSprite_{sid}_"
        for child in root.iterdir():
            if child.is_dir() and (
                child.name == f"DefineSprite_{sid}" or child.name.startswith(prefix)
            ):
                return child
        return None

    def _sprite_frames(self, folder: Path | None) -> list[Path]:
        if folder is None or not folder.exists():
            return []
        def usable(paths):
            result = []
            for path in paths:
                try:
                    if path.is_file() and path.stat().st_size > 0:
                        result.append(path)
                except OSError:
                    pass
            return result

        files = sorted(
            usable(folder.glob("*.svg")),
            key=lambda p: (
                0, int(p.stem), p.name.lower()
            ) if p.stem.isdigit() else (1, 0, p.name.lower()),
        )
        if not files:
            # FFDec 某些版本会输出到子目录
            files = sorted(usable(folder.rglob("*.svg")), key=lambda p: p.name)
        return files

    def _log_analysis(self, a: MapAnalysis) -> None:
        if not self._log_cb:
            return
        log = self._log_cb
        log(
            f"地图：{a.scene_name or '未命名'} · 舞台 {a.stage_w:g}×{a.stage_h:g} · "
            f"{a.fps:g}fps · 主类 {a.doc_class or '未知'}"
        )
        if a.hidden:
            log("初始化隐藏：" + "、".join(sorted(a.hidden)))
        if a.removed:
            log("初始化移除：" + "、".join(sorted(a.removed)))
        if a.goto:
            log("初始帧覆盖：" + "、".join(
                f"{k}→第{v}帧" for k, v in sorted(a.goto.items())
            ))
        if a.animations:
            parts = [
                f"{x['name']}(Sprite {x['sid']}, {x['frames']}帧)"
                for x in a.animations
            ]
            log("循环动画层：" + "；".join(parts))
        else:
            log("未检测到自动循环动画，将导出静态地图。")
        log(f"循环周期：{a.cycle_frames} 帧（{a.cycle_frames / max(1.0, a.fps):.2f} 秒）")
        for warning in a.warnings:
            log("提示：" + warning)


def suggest_output_name(swf: Path, target: int) -> str:
    title = safe_name(Path(swf).parent.name or Path(swf).stem, 40)
    label = "4K" if target in (3840, 4096) else f"{target}px"
    return f"{title}_{label}_loop.mov"
