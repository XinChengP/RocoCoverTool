#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
洛克封面工具
=============

把洛克王国宠物/场景 SWF 或 FLA 里的动画解析成矢量 SVG，
在界面里逐帧预览，再按指定尺寸导出透明 PNG。

优点：
  - 不再需要「硕思闪客 → 导出 FLA → Animate 选帧导出」的重复点击；
  - 3313 这类 200KB 的 SWF 全量解包约 10 秒；
  - 6K 单帧导出约 10–15 秒，画质为矢量放大；
  - 支持直接添加 XFL/ZIP 格式 FLA；旧版二进制 FLA 会用
    Animate 导出修改后的实际帧；
  - 保留「导出 FLA」按钮，需要编辑工程时可回退到 Animate。

依赖：
  - JPEXS Free Flash Decompiler（ffdec-cli.exe）
  - ImageMagick 7（magick.exe）
  - Python 3.10+（自带 Tkinter）

用法：
  双击「启动.bat」，或 python RocoCoverTool.py
  自测：python RocoCoverTool.py --selftest
"""

from __future__ import annotations

import ctypes
import copy
import hashlib
import io
import json
import math
import os
import queue
import re
import shutil
import subprocess
import sys
import tempfile
import threading
import time
import tkinter as tk
import xml.etree.ElementTree as ET
import zipfile
import zlib
from concurrent.futures import ThreadPoolExecutor, as_completed, CancelledError, wait
from dataclasses import dataclass, field
from pathlib import Path
from statistics import median
from tkinter import filedialog, messagebox, simpledialog, ttk
from tkinter.scrolledtext import ScrolledText
from urllib.parse import quote, unquote
import urllib.error
import urllib.request
from html import unescape

from xfl_source import export_fla_to_svg, read_fla_meta
from map_exporter import MapExporter, MapExportOptions, MapExportError

from cover_utils import (
    CACHE_AUTO_DIRS,
    CACHE_AUTO_DIR_LABELS,
    CACHE_AUTO_GRACE_SECONDS,
    CACHE_AUTO_MAX_AGE_DAYS,
    CACHE_AUTO_MAX_MB,
    _png_dimensions,
    cleanup_cache,
    frame_sort_key,
    human_size,
    iter_cache_files,
    onion_cache_path,
    playback_cache_dir,
)


APP_TITLE = "洛克封面工具"
APP_VERSION = "0.7.0"
BASE_DIR = Path(__file__).resolve().parent
CONFIG_PATH = BASE_DIR / "config.json"
PRESETS_PATH = BASE_DIR / "presets.json"
APP_ICON_ICO = BASE_DIR / "app_icon.ico"
APP_ICON_PNG = BASE_DIR / "app_icon.png"
CACHE_DIR = BASE_DIR / "cache"
EXPORT_DIR = BASE_DIR / "导出"
PREVIEW_DIR = CACHE_DIR / "preview"
MAX_TARGET = 8192
MIN_TARGET = 256
CROP_MODE_LABELS = {
    "raw": "原始画布（不裁边）",
    "uniform": "统一内容裁剪",
    "frame": "逐帧裁边",
}
CROP_MODE_VALUES = {v: k for k, v in CROP_MODE_LABELS.items()}
FLA_TIMEOUT_SECONDS = 1800
CREATE_NO_WINDOW = 0x08000000

# -- 界面配色 ---------------------------------------------------------------
UI_BG = "#f1f6fa"
UI_SURFACE = "#ffffff"
UI_SURFACE_ALT = "#f7fbfd"
UI_SIDEBAR = "#e5f2fa"
UI_BORDER = "#d5e5ef"
UI_TEXT = "#1f2937"
UI_MUTED = "#5f7383"
UI_FAINT = "#8ea4b5"
UI_ACCENT = "#66ccff"
UI_ACCENT_HOVER = "#7bd6ff"
UI_ACCENT_PRESSED = "#48b9e9"
UI_ACCENT_SOFT = "#e8f7ff"
UI_ACCENT_BORDER = "#a7e1fa"
UI_ACCENT_TEXT = "#0a7297"
UI_ACCENT_INK = "#0b2a3a"
UI_DANGER = "#dc2626"
UI_DANGER_SOFT = "#fff1f1"
UI_DANGER_BORDER = "#f3c4c4"
UI_SUCCESS = "#16a34a"
UI_PREVIEW_BG = "#141821"
UI_PREVIEW_BAR = "#1d2432"
UI_PREVIEW_BUTTON = "#2b3548"
UI_PREVIEW_HOVER = "#3a4760"

EXPORT_AFTER_OPTIONS = (
    ("不处理", "none"),
    ("复制到剪贴板", "copy"),
    ("打开导出目录", "open"),
    ("复制并打开目录", "both"),
)
EXPORT_AFTER_VALUES = {label: value for label, value in EXPORT_AFTER_OPTIONS}
EXPORT_AFTER_LABELS = {value: label for label, value in EXPORT_AFTER_OPTIONS}

ANSI_RE = re.compile(r"\x1b\[[0-9;]*[A-Za-z]")
FRAME_RE = re.compile(r"Exported frame\s+(\d+)\s*/\s*(\d+)")
SPRITE_DIR_RE = re.compile(r"^DefineSprite_(\d+)(?:_(.+))?$")
INVALID_FILENAME_RE = re.compile(r'[<>:"/\\|?*\x00-\x1f]')
FILTER_BLOCK_RE = re.compile(r"<filter[^>]*>.*?</filter>", re.DOTALL)
FILTER_ATTR_RE = re.compile(r'filter="url\(#[^"]*\)"')
STRIP_LOCK = threading.Lock()


# ---------------------------------------------------------------------------
# 小工具
# ---------------------------------------------------------------------------

def set_dpi_awareness() -> None:
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except Exception:
        try:
            ctypes.windll.user32.SetProcessDPIAware()
        except Exception:
            pass


_HIGH_RES_TIMER = False


def _begin_high_res_timer() -> None:
    """播放期间把 Windows 计时器精度提到 1ms，after() 才能按帧间隔准时触发。

    默认精度约 15.6ms，24fps 的 41ms 间隔会被量化到 47ms 左右，帧间隔
    忽长忽短，看起来就是卡顿。非 Windows 或调用失败时静默跳过。
    """
    global _HIGH_RES_TIMER
    if _HIGH_RES_TIMER or os.name != "nt":
        return
    try:
        ctypes.windll.winmm.timeBeginPeriod(1)
    except Exception:
        return
    _HIGH_RES_TIMER = True


def _end_high_res_timer() -> None:
    global _HIGH_RES_TIMER
    if not _HIGH_RES_TIMER:
        return
    _HIGH_RES_TIMER = False
    try:
        ctypes.windll.winmm.timeEndPeriod(1)
    except Exception:
        pass


def strip_ansi(text: str) -> str:
    return ANSI_RE.sub("", text).replace("\r", "").strip()


def safe_name(value: str, maxlen: int = 60) -> str:
    value = INVALID_FILENAME_RE.sub("_", str(value)).strip(" ._")
    value = re.sub(r"\s+", "_", value)
    value = value[:maxlen].rstrip(" ._")
    return value or "unnamed"


class ToolTip:
    """轻量悬浮提示：鼠标停留约 0.45 秒后显示。"""

    def __init__(self, widget, text: str):
        self.widget = widget
        self.text = text
        self._after = None
        self._tip: tk.Toplevel | None = None
        widget.bind("<Enter>", self._schedule, add="+")
        widget.bind("<Leave>", self._hide, add="+")
        widget.bind("<ButtonPress>", self._hide, add="+")

    def _schedule(self, _event=None) -> None:
        self._cancel()
        try:
            self._after = self.widget.after(450, self._show)
        except Exception:
            self._after = None

    def _cancel(self) -> None:
        if self._after is not None:
            try:
                self.widget.after_cancel(self._after)
            except Exception:
                pass
            self._after = None

    def _show(self) -> None:
        self._after = None
        if self._tip is not None or not self.text:
            return
        try:
            x = self.widget.winfo_rootx() + 12
            y = self.widget.winfo_rooty() + self.widget.winfo_height() + 8
            tip = tk.Toplevel(self.widget)
            tip.wm_overrideredirect(True)
            tip.wm_geometry(f"+{x}+{y}")
            tip.configure(bg=UI_TEXT)
            tk.Label(
                tip, text=self.text, bg=UI_TEXT, fg="#ffffff",
                font=("Microsoft YaHei UI", 9), justify="left",
                wraplength=320, padx=8, pady=4,
            ).pack()
            self._tip = tip
        except Exception:
            self._tip = None

    def _hide(self, _event=None) -> None:
        self._cancel()
        if self._tip is not None:
            try:
                self._tip.destroy()
            except Exception:
                pass
            self._tip = None


def apply_window_icon(window) -> None:
    """给主窗口和对话框设置应用图标（Windows 优先 .ico）。"""
    try:
        if sys.platform == "win32" and APP_ICON_ICO.is_file():
            window.iconbitmap(str(APP_ICON_ICO))
            return
    except Exception:
        pass
    try:
        if APP_ICON_PNG.is_file():
            img = tk.PhotoImage(master=window, file=str(APP_ICON_PNG))
            window.iconphoto(True, img)
            window._app_icon_photo = img
    except Exception:
        pass


def make_check_indicator(master, checked: bool, disabled: bool = False) -> tk.PhotoImage:
    """生成清晰的 16px 复选框图标（避免 clam 主题默认的 X 形勾选标记）。"""
    img = tk.PhotoImage(master=master, width=16, height=16)
    if disabled:
        border = "#afe3f8" if checked else "#dbe8f0"
        fill = "#bfeafd" if checked else "#f4f8fb"
    else:
        border = "#3fb4e5" if checked else "#a9c4d3"
        fill = UI_ACCENT if checked else UI_SURFACE
    box = 14
    for y in range(box):
        for x in range(box):
            if (x in (0, box - 1)) and (y in (0, box - 1)):
                continue
            color = border if (x in (0, box - 1) or y in (0, box - 1)) else fill
            img.put(color, to=(x, y, x + 1, y + 1))
    if checked:
        mark = UI_ACCENT_INK if not disabled else "#5c7889"
        for x, y in ((3, 7), (4, 8), (5, 9), (6, 10),
                     (7, 9), (8, 8), (9, 7), (10, 6), (11, 5)):
            img.put(mark, to=(x, y, min(box - 3, x + 2), min(box - 3, y + 2)))
    return img


def read_swf_frame_rate(swf: Path) -> float:
    """读取 SWF 头部帧率；失败时按 24fps。"""
    try:
        data = Path(swf).read_bytes()
        sig = data[:3]
        if sig == b"CWS":
            body = zlib.decompress(data[8:])
        elif sig == b"FWS":
            body = data[8:]
        else:
            return 24.0
        nbits = body[0] >> 3
        total_bits = 5 + 4 * nbits
        offset = (total_bits + 7) // 8
        rate = int.from_bytes(body[offset:offset + 2], "little") / 256.0
        if 1.0 <= rate <= 60.0:
            return rate
    except Exception:
        pass
    return 24.0


XFL_NS = "http://ns.adobe.com/xfl/2008/"
XFL = "{" + XFL_NS + "}"
SVG_NS = "http://www.w3.org/2000/svg"
SVG = "{" + SVG_NS + "}"
XLINK_NS = "http://www.w3.org/1999/xlink"
XLINK = "{" + XLINK_NS + "}"
FFDEC_NS = "https://www.free-decompiler.com/flash"
FFDEC = "{" + FFDEC_NS + "}"
ET.register_namespace("", XFL_NS)
ET.register_namespace("xlink", XLINK_NS)
ET.register_namespace("ffdec", FFDEC_NS)


def _read_sprite_dependencies(xml_path: Path) -> dict[int, set[int]]:
    """从 FFDec 的 SWF XML 里读出每个 DefineSprite 直接引用的角色 ID。"""
    root = ET.parse(str(xml_path)).getroot()
    tags = root.find("tags")
    sprites: dict[int, set[int]] = {}
    if tags is None:
        return sprites
    for item in tags.findall("item"):
        if item.get("type") != "DefineSpriteTag":
            continue
        sid = item.get("spriteId")
        if not sid:
            continue
        refs: set[int] = set()
        for sub in item.iter("item"):
            if not sub.get("type", "").startswith("PlaceObject"):
                continue
            cid = sub.get("characterId")
            if cid:
                try:
                    refs.add(int(cid))
                except ValueError:
                    pass
        sprites[int(sid)] = refs
    return sprites


def compute_sprite_closure(xml_path: Path, sprite_id: int) -> tuple[set[int], set[int]]:
    """返回 (选中 Sprite 的依赖闭包, 全部 Sprite ID)。"""
    sprites = _read_sprite_dependencies(xml_path)
    if sprite_id not in sprites:
        return set(), set(sprites)
    seen: set[int] = set()
    stack = [sprite_id]
    while stack:
        current = stack.pop()
        if current in seen:
            continue
        seen.add(current)
        for child in sprites.get(current, ()):
            if child in sprites and child not in seen:
                stack.append(child)
    return seen, set(sprites)


def promote_fla_selected(whole_fla: Path, sprite_id: int, class_label: str,
                         out_fla: Path) -> tuple[bool, str]:
    """把 FLA 里选中的 Sprite 时间轴提升为主时间轴。

    FFDec 的 `-export fla` 总是导出整个 SWF：主场景通常是待机，
    选中的动画只是库里的 `Symbol <id>`。这里把该符号的 timeline
    复制到 DOMDocument 的主 timeline，打开 FLA 就是选中的动画。
    """
    whole_fla = Path(whole_fla)
    out_fla = Path(out_fla)
    try:
        with zipfile.ZipFile(whole_fla) as zin:
            names = zin.namelist()
            if "DOMDocument.xml" not in names:
                return False, "FLA 缺少 DOMDocument.xml"
            dom = ET.fromstring(zin.read("DOMDocument.xml"))

            candidates = [f"LIBRARY/Symbol {sprite_id}.xml"]
            candidates += [n for n in names if n.startswith("LIBRARY/") and n.endswith(".xml")
                           and n not in candidates]
            symbol_name = None
            symbol_root = None
            for name in candidates:
                try:
                    root = ET.fromstring(zin.read(name))
                except Exception:
                    continue
                if root.attrib.get("name") == f"Symbol {sprite_id}" or \
                        (name == f"LIBRARY/Symbol {sprite_id}.xml"):
                    symbol_name, symbol_root = name, root
                    break
                if class_label and root.attrib.get("linkageClassName") == class_label:
                    symbol_name, symbol_root = name, root
                    break
            if symbol_root is None:
                return False, f"库里找不到 Sprite {sprite_id} 对应的 Symbol"

            timeline = symbol_root.find(f"{XFL}timeline/{XFL}DOMTimeline")
            if timeline is None:
                return False, f"{symbol_name} 没有 timeline"

            new_timeline = copy.deepcopy(timeline)
            new_timeline.set("name", "场景 1")

            stage_w = float(dom.attrib.get("width", "960") or 960)
            stage_h = float(dom.attrib.get("height", "560") or 560)

            # 判断该 Symbol 的内部坐标是否以舞台中心为原点：
            # 有些 Sprite 内容已经在舞台坐标里，有些则围绕 (0,0)，
            # 后者提升到主时间轴后需要平移，否则会跑到舞台外。
            xs: list[float] = []
            ys: list[float] = []
            for layer in new_timeline.findall(f"{XFL}layers/{XFL}DOMLayer"):
                for frame in layer.findall(f"{XFL}frames/{XFL}DOMFrame"):
                    for el in frame.findall(f"{XFL}elements/*"):
                        matrix = el.find(f"{XFL}matrix/{XFL}Matrix")
                        if matrix is not None:
                            xs.append(float(matrix.get("tx", "0") or 0))
                            ys.append(float(matrix.get("ty", "0") or 0))

            dx = dy = 0.0
            if xs and ys:
                cx = median(xs)
                cy = median(ys)
                if cx < stage_w * 0.3 and cy < stage_h * 0.3:
                    dx = stage_w / 2.0 - cx
                    dy = stage_h / 2.0 - cy

            if dx or dy:
                for layer in new_timeline.findall(f"{XFL}layers/{XFL}DOMLayer"):
                    for frame in layer.findall(f"{XFL}frames/{XFL}DOMFrame"):
                        for el in frame.findall(f"{XFL}elements/*"):
                            matrix = el.find(f"{XFL}matrix/{XFL}Matrix")
                            if matrix is not None:
                                matrix.set("tx", str(float(matrix.get("tx", "0") or 0) + dx))
                                matrix.set("ty", str(float(matrix.get("ty", "0") or 0) + dy))
                            for key in ("centerPoint3DX", "centerPoint3DY"):
                                if key in el.attrib:
                                    delta = dx if key.endswith("X") else dy
                                    try:
                                        el.set(key, str(float(el.get(key)) + delta))
                                    except Exception:
                                        pass

            timelines = dom.find(f"{XFL}timelines")
            if timelines is None:
                timelines = ET.SubElement(dom, f"{XFL}timelines")
            for child in list(timelines):
                timelines.remove(child)
            timelines.append(new_timeline)

            # 校验引用闭包：FFDec 只导出主场景可达的符号，提升后的时间轴
            # 可能引用不在库里的 Symbol，Animate 打开会直接报错。
            lib_names = {
                n[len("LIBRARY/"):-len(".xml")]
                for n in names
                if n.startswith("LIBRARY/") and n.endswith(".xml")
            }
            media_names = {
                el.get("name") for el in dom.iter()
                if el.tag in (f"{XFL}DOMBitmapItem", f"{XFL}DOMSoundItem")
                and el.get("name")
            }
            missing: set[str] = set()
            visited: set[str] = set()

            def _check_refs(node):
                for el in node.iter():
                    tag = el.tag.split("}")[-1]
                    if tag not in ("DOMSymbolInstance", "DOMBitmapInstance", "DOMSoundItem"):
                        continue
                    ref = el.get("libraryItemName")
                    if not ref:
                        continue
                    if tag == "DOMSymbolInstance":
                        if ref not in lib_names:
                            missing.add(ref)
                            continue
                        if ref in visited:
                            continue
                        visited.add(ref)
                        try:
                            child_root = ET.fromstring(zin.read(f"LIBRARY/{ref}.xml"))
                            child_tl = child_root.find(f".//{XFL}DOMTimeline")
                            if child_tl is not None:
                                _check_refs(child_tl)
                        except Exception:
                            missing.add(ref)
                    elif tag == "DOMBitmapInstance":
                        if ref not in media_names:
                            missing.add(ref)

            _check_refs(new_timeline)
            if missing:
                sample = ", ".join(sorted(missing)[:5])
                return False, f"选中动画依赖的符号未包含在 FLA 中：{sample}（请重新解包/导出）"

            new_dom = ET.tostring(dom, encoding="utf-8", xml_declaration=True)
            out_fla.parent.mkdir(parents=True, exist_ok=True)
            with zipfile.ZipFile(out_fla, "w", zipfile.ZIP_DEFLATED) as zout:
                for name in names:
                    if name == "DOMDocument.xml":
                        continue
                    zout.writestr(name, zin.read(name))
                zout.writestr("DOMDocument.xml", new_dom)
        return True, str(out_fla)
    except Exception as exc:
        return False, str(exc)


def _relative_href(href: str, base_dir: Path, dest_dir: Path) -> str:
    if not href or href.startswith(("#", "data:", "file:", "http:", "https:")):
        return href
    try:
        src = (Path(base_dir) / unquote(href)).resolve()
        dest = Path(dest_dir).resolve()
        if not src.is_file():
            return href
        if src.parent == dest:
            return href
        name = "roco_" + hashlib.md5(str(src).encode("utf-8")).hexdigest()[:10] + src.suffix.lower()
        target = dest / name
        if not target.exists() or target.stat().st_size != src.stat().st_size:
            dest.mkdir(parents=True, exist_ok=True)
            shutil.copy2(src, target)
        return quote(name)
    except Exception:
        return href


def rebase_svg_text(text: str, base_dir: Path, dest_dir: Path) -> str:
    def repl(match):
        return match.group(1) + '="' + _relative_href(
            match.group(2), base_dir, dest_dir
        ) + '"'

    return re.sub(r'(xlink:href|href)="([^"]+)"', repl, text)


def rebase_tree_hrefs(root, base_dir: Path, dest_dir: Path) -> None:
    for el in root.iter():
        for key in ("href", XLINK + "href"):
            value = el.get(key)
            if value:
                el.set(key, _relative_href(value, base_dir, dest_dir))


def make_stripped_svg(src: Path, out_dir: Path) -> Path:
    """生成去掉 SVG filter 的副本，用于快速预览/快速导出。

    FFDec 会为每个图形生成 feGaussianBlur 滤镜，librsvg 渲染这些滤镜
    比普通矢量慢几十倍；去掉后画面仍可见，只是少了发光/阴影。
    """
    src = Path(src)
    stat = src.stat()
    key = hashlib.md5(
        f"{src}|{stat.st_mtime_ns}|{stat.st_size}".encode("utf-8")
    ).hexdigest()
    dst_dir = Path(out_dir)
    dst_dir.mkdir(parents=True, exist_ok=True)
    dst = dst_dir / f"{key}.svg"

    with STRIP_LOCK:
        if dst.exists() and dst.stat().st_mtime_ns >= stat.st_mtime_ns:
            return dst
        text = src.read_text(encoding="utf-8", errors="ignore")
        text = FILTER_BLOCK_RE.sub("", text)
        text = FILTER_ATTR_RE.sub("", text)
        dst.write_text(rebase_svg_text(text, src.parent, dst.parent), encoding="utf-8")
    return dst


SVG_FILTER_PAD_MARK = "data-roco-pad"
SVG_FILTER_TAG_RE = re.compile(r"<filter\b([^>]*)>(.*?)</filter>", re.S)
SVG_BLUR_TAG_RE = re.compile(r"<feGaussianBlur\b([^>]*?)/?>", re.S)
SVG_OFFSET_TAG_RE = re.compile(r"<feOffset\b([^>]*?)/?>", re.S)
SVG_ATTR_RE = re.compile(r'([A-Za-z0-9_:-]+)="([^"]*)"')


def svg_filter_padding(text: str) -> float:
    """估算 SVG 滤镜（高斯模糊/偏移）需要向外扩展多少像素的透明边距。"""
    if "<filter" not in text:
        return 0.0
    pads: list[tuple[float, float]] = []
    for match in SVG_FILTER_TAG_RE.finditer(text):
        body = match.group(2)
        sx2 = sy2 = 0.0
        dx = dy = 0.0
        for blur in SVG_BLUR_TAG_RE.finditer(body):
            attrs = dict(SVG_ATTR_RE.findall(blur.group(1)))
            parts = (attrs.get("stdDeviation") or "0").replace(",", " ").split()
            try:
                ux = float(parts[0]) if parts else 0.0
                uy = float(parts[1]) if len(parts) > 1 else ux
            except ValueError:
                ux = uy = 0.0
            sx2 += ux * ux
            sy2 += uy * uy
        for off in SVG_OFFSET_TAG_RE.finditer(body):
            attrs = dict(SVG_ATTR_RE.findall(off.group(1)))
            try:
                dx += float(attrs.get("dx") or 0.0)
                dy += float(attrs.get("dy") or 0.0)
            except ValueError:
                pass
        pads.append((
            abs(dx) + 3.0 * math.sqrt(sx2),
            abs(dy) + 3.0 * math.sqrt(sy2),
        ))
    if not pads:
        return 0.0
    value = max(max(px, py) for px, py in pads)
    return min(256.0, float(math.ceil(value)) + 2.0)


def ensure_svg_filter_padding(svg: Path) -> bool:
    """给带滤镜的 FFDec 帧 SVG 加透明边距，防止发光/阴影被画布边缘裁掉。

    保持画布原点不变：把所有绘制内容包进 translate(pad, pad) 的 <g>，
    同时把根节点 width/height 扩大 2*pad；已处理过的文件带 data-roco-pad 标记。
    """
    svg = Path(svg)
    try:
        text = svg.read_text(encoding="utf-8", errors="ignore")
    except OSError:
        return False
    if "<filter" not in text or SVG_FILTER_PAD_MARK in text[:1200]:
        return False
    root_start = text.find("<svg")
    end = text.find(">", root_start)
    if root_start < 0 or end < 0:
        return False
    pad = svg_filter_padding(text)
    if pad <= 0:
        return False
    head = text[:end]
    wm = re.search(r'width="([0-9.]+)(?:px)?"', head)
    hm = re.search(r'height="([0-9.]+)(?:px)?"', head)
    if not wm or not hm:
        return False
    width = float(wm.group(1))
    height = float(hm.group(1))
    new_w = width + 2.0 * pad
    new_h = height + 2.0 * pad
    head = re.sub(r'width="[^"]*"', f'width="{new_w:g}px"', head, count=1)
    head = re.sub(r'height="[^"]*"', f'height="{new_h:g}px"', head, count=1)
    head = head.rstrip() + f' {SVG_FILTER_PAD_MARK}="1"'
    tail_end = text.rfind("</svg>")
    if tail_end < 0:
        return False
    body = text[end + 1:tail_end]
    defs_at = body.find("<defs")
    if defs_at >= 0:
        content = body[:defs_at]
        defs_part = body[defs_at:]
    else:
        content = body
        defs_part = ""
    new_body = (
        f'<g transform="translate({pad:g},{pad:g})">'
        + content
        + "</g>\n"
        + defs_part
        + "\n"
    )
    try:
        svg.write_text(head + ">" + new_body + "</svg>\n", encoding="utf-8")
        return True
    except OSError:
        return False


def ensure_svg_dir_filter_padding(svg_root: Path) -> None:
    """为一个缓存目录下所有带滤镜的帧 SVG 补齐滤镜边距（幂等，带标记文件）。"""
    svg_root = Path(svg_root)
    if not svg_root.is_dir():
        return
    marker = svg_root / "_filter_padded_v1"
    if marker.is_file():
        return
    for path in svg_root.rglob("*.svg"):
        if path.is_file():
            ensure_svg_filter_padding(path)
    try:
        marker.write_text("1", encoding="utf-8")
    except OSError:
        pass


@dataclass
class FrameLayer:
    index: int
    chid: str
    name: str
    ancestors: list[int]
    subtree: list[int]


def _resolve_svg_use(use, defs):
    href = use.get(XLINK + "href") or use.get("href") or ""
    return defs.get(href.lstrip("#"))


def analyze_frame_layers(frame_svg: Path, label_map: dict[int, str] | None = None) -> list[FrameLayer]:
    """把当前帧拆成部件图层（按 SVG 里的 use 层级选一层）。"""
    root = ET.parse(str(frame_svg)).getroot()
    defs = {el.get("id"): el for el in root.iter(SVG + "g") if el.get("id")}
    fla_groups = [
        el for el in root.iter(SVG + "g")
        if el.get("data-fla-layer") == "1"
    ]
    if fla_groups:
        layers: list[FrameLayer] = []
        for i, group in enumerate(fla_groups):
            name = group.get("data-name") or f"部件_{i + 1:02d}"
            name = re.sub(r'[\/:*?"<>|]', "_", name)
            layers.append(FrameLayer(i, "", f"{i + 1:02d}_{name}", [], []))
        return layers
    root_g = root.find(SVG + "g")
    if root_g is None:
        if any(el.tag == SVG + "image" for el in root.iter()):
            return [FrameLayer(0, "", "01_整帧", [], [])]
        return []
    root_uses = root_g.findall(SVG + "use")

    def choose(use, depth=0):
        target = _resolve_svg_use(use, defs)
        if target is None:
            return [use]
        children = target.findall(SVG + "use")
        has_paths = any(True for _ in target.iter(SVG + "path"))
        if len(children) > 1:
            return children
        if len(children) == 1 and not has_paths and depth < 8:
            return choose(children[0], depth + 1)
        return [use]

    if len(root_uses) > 1:
        targets = root_uses
    elif len(root_uses) == 1:
        targets = choose(root_uses[0])
    else:
        targets = []

    all_uses = list(root.iter(SVG + "use"))
    index_of = {id(u): i for i, u in enumerate(all_uses)}
    parent_map = {child: parent for parent in root.iter() for child in parent}
    refs_by_href: dict[str, list] = {}
    for u in all_uses:
        href = u.get(XLINK + "href") or u.get("href") or ""
        if href:
            refs_by_href.setdefault(href, []).append(u)

    layers: list[FrameLayer] = []
    for i, target in enumerate(targets):
        chid = str(target.get(FFDEC + "characterId") or "")
        ancestors: list[int] = []
        # 部件实际定义在 <defs> 的 <g id="spriteN"> 里，父级 <use> 不在
        # 元素树父链上；需要通过 href 找到实例化这个 g 的 use 作为祖先。
        node = target
        while True:
            parent = parent_map.get(node)
            while parent is not None and not (parent.tag == SVG + "g" and parent.get("id")):
                parent = parent_map.get(parent)
            if parent is None:
                break
            gid = parent.get("id")
            ref = next((u for u in refs_by_href.get("#" + gid, []) if id(u) in index_of), None)
            if ref is None:
                break
            ancestors.append(index_of[id(ref)])
            node = ref
        # use 元素本身不包含它引用的 defs g，必须沿着 href 递归收集
        # 引用链里的所有 use，否则子部件会被当成“不可见”隐藏掉。
        def collect_use_tree(use, seen):
            if id(use) in seen:
                return []
            seen.add(id(use))
            result = [index_of[id(use)]] if id(use) in index_of else []
            ref = _resolve_svg_use(use, defs)
            if ref is not None:
                for child in ref.findall(SVG + "use"):
                    result.extend(collect_use_tree(child, seen))
            return result

        subtree = collect_use_tree(target, set())
        base_name = ""
        if chid.isdigit() and label_map:
            base_name = label_map.get(int(chid), "")
        if not base_name:
            base_name = f"部件_chid{chid}" if chid else f"部件_{i + 1:02d}"
        base_name = re.sub(r'[\/:*?"<>|]', "_", base_name)
        layers.append(FrameLayer(index_of[id(target)], chid,
                                 f"{i + 1:02d}_{base_name}", ancestors, subtree))
    return layers


def render_frame_layers(frame_svg: Path, layers: list[FrameLayer], tool,
                        out_dir: Path, target: int, use_filters: bool,
                        strip_dir: Path, stop_event: threading.Event,
                        on_progress=None,
                        crop: tuple[int, int, int, int] | None = None
                        ) -> tuple[bool, list[tuple[Path, str]],
                                   tuple[int, int] | None, str]:
    """为每个 FrameLayer 生成一张同画布 PNG。"""
    base = ET.parse(str(frame_svg)).getroot()
    out_dir = Path(out_dir)
    out_dir.mkdir(parents=True, exist_ok=True)
    results: list[tuple[Path, str]] = []
    dims: tuple[int, int] | None = None
    crop_scale = None
    if crop:
        bx, by, bw, bh = crop
        crop_scale = target / max(bw, bh)
        dims = (max(1, int(round(bw * crop_scale))),
                max(1, int(round(bh * crop_scale))))

    variants: list[tuple[Path, FrameLayer]] = []
    try:
        for i, layer in enumerate(layers):
            if stop_event.is_set():
                return False, [], dims, "已取消"
            root = copy.deepcopy(base)
            rebase_tree_hrefs(root, Path(frame_svg).parent, out_dir)
            uses = list(root.iter(SVG + "use"))
            fla_groups = [
                el for el in root.iter(SVG + "g")
                if el.get("data-fla-layer") == "1"
            ]
            if fla_groups and not uses:
                for j, group in enumerate(fla_groups):
                    if j != layer.index:
                        group.set("display", "none")
            else:
                visible = set(layer.ancestors) | set(layer.subtree)
                for j, use in enumerate(uses):
                    if j not in visible:
                        use.set("display", "none")

            ET.register_namespace("", SVG_NS)
            variant = out_dir / f"layer_{i:03d}.svg"
            variant.write_bytes(ET.tostring(root, encoding="utf-8", xml_declaration=True))
            variants.append((variant, layer))
        if not use_filters:
            variants = [(make_stripped_svg(v, strip_dir), layer) for v, layer in variants]
    finally:
        ET.register_namespace("", XFL_NS)

    results: list[tuple[Path, str] | None] = [None] * len(variants)
    done = 0
    workers = 2 if use_filters else 4

    def render_one(i: int):
        variant, layer = variants[i]
        out_png = out_dir / f"layer_{i:03d}.png"
        if crop and crop_scale is not None:
            bx, by, bw, bh = crop
            percent = crop_scale * 100.0
            crop_x = max(0, int(round(bx * crop_scale)))
            crop_y = max(0, int(round(by * crop_scale)))
            ok, msg = tool.render_playback_frame(
                variant, out_png, percent, dims[0], dims[1], crop_x, crop_y
            )
            return ok, dims, msg
        return tool.render_export(variant, out_png, target, trim=False)

    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = {pool.submit(render_one, i): i for i in range(len(variants))}
        for future in as_completed(futures):
            if stop_event.is_set():
                for pending in futures:
                    pending.cancel()
                return False, [r for r in results if r], dims, "已取消"
            i = futures[future]
            try:
                ok, d, msg = future.result()
            except Exception as exc:
                ok, d, msg = False, (0, 0), str(exc)
            if not ok:
                for pending in futures:
                    pending.cancel()
                return False, [r for r in results if r], dims, f"{variants[i][1].name}: {msg}"
            dims = dims or d
            results[i] = (out_dir / f"layer_{i:03d}.png", variants[i][1].name)
            done += 1
            if on_progress:
                on_progress(done, len(variants), variants[i][1].name)

    return True, [r for r in results if r], dims, ""


def fix_layer_seams(layers: list[tuple[Path, str]], full_png: Path,
                    work_dir: Path, tool: Toolchain, target: int,
                    stop_event: threading.Event, on_progress=None
                    ) -> tuple[bool, list[tuple[Path, str]], str]:
    """只填补图层合成的真实缺口，不移动原本已经覆盖的色块边界。

    做法：整帧直出图作为覆盖参照，图层合成图与其比较得到 gap mask；
    每个图层只把膨胀 1px 后、且落在 gap 里的 alpha 补上，RGB 仍取原图层
    （新增边缘取整帧颜色），因此不会把相邻颜色往内糊 1px。
    """
    if not tool.magick_ok:
        return False, [], "未配置 ImageMagick"
    if not layers:
        return False, [], "没有图层"
    full_png = Path(full_png)
    if not full_png.is_file():
        return False, [], "整帧参照图不存在"

    work_dir = Path(work_dir)
    fixed_dir = work_dir / "seam_fixed"
    fixed_dir.mkdir(parents=True, exist_ok=True)
    base_png = work_dir / "seam_base.png"
    gap_png = work_dir / "seam_gap.png"
    layer_paths = [p for p, _ in layers]

    code, out, err = tool.run_capture(
        [tool.magick, *[str(p) for p in layer_paths],
         "-colorspace", "sRGB", "-background", "none", "-flatten",
         "-depth", "8", str(base_png)],
        timeout=600,
    )
    if code != 0 or not base_png.is_file():
        return False, [], (err or out or "图层合成参照失败").splitlines()[0][:300]

    code, out, err = tool.run_capture(
        [tool.magick,
         str(full_png), "-alpha", "extract",
         "-write", "mpr:fullA", "+delete",
         str(base_png), "-alpha", "extract",
         "-write", "mpr:baseA", "+delete",
         "mpr:fullA", "mpr:baseA", "-compose", "MinusSrc", "-composite",
         "-threshold", "8", "-depth", "8", str(gap_png)],
        timeout=600,
    )
    if code != 0 or not gap_png.is_file():
        return False, [], (err or out or "接缝缺口分析失败").splitlines()[0][:300]
    code, out, err = tool.run_capture(
        [tool.magick, str(gap_png), "-format", "%[max]", "info:"],
        timeout=30,
    )
    try:
        gap_max = int(float(out.strip() or "0"))
    except Exception:
        gap_max = 1
    if gap_max <= 0:
        return True, list(layers), "无需修复"

    def fix_one(item: tuple[Path, str]) -> tuple[bool, str]:
        layer_png, name = item
        out_png = fixed_dir / layer_png.name
        tmp_png = fixed_dir / f".tmp_{layer_png.name}"
        cmd = [
            tool.magick, str(layer_png), "-alpha", "extract",
            "-write", "mpr:O", "+delete",
            str(full_png), "-alpha", "extract",
            "-write", "mpr:fullA", "+delete",
            str(gap_png), "-write", "mpr:gap", "+delete",
            "mpr:O", "-morphology", "Dilate", "Diamond:1",
            "-write", "mpr:D", "+delete",
            "mpr:D", "mpr:fullA", "-compose", "Darken", "-composite",
            "-write", "mpr:cand", "+delete",
            "mpr:cand", "mpr:gap", "-compose", "Multiply", "-composite",
            "-write", "mpr:candg", "+delete",
            "mpr:O", "mpr:candg", "-compose", "Lighten", "-composite",
            "-write", "mpr:alpha_new", "+delete",
            str(full_png), str(layer_png), "-compose", "Over", "-composite",
            "-alpha", "off", "mpr:alpha_new", "-compose", "CopyOpacity",
            "-composite", "-depth", "8", str(tmp_png),
        ]
        code, out, err = tool.run_capture(cmd, timeout=600)
        if code != 0 or not tmp_png.is_file() or tmp_png.stat().st_size == 0:
            return False, (err or out or f"{name} 接缝修复失败").splitlines()[0][:300]
        try:
            os.replace(tmp_png, out_png)
        except OSError as exc:
            return False, f"{name} 接缝修复写入失败：{exc}"
        return True, name

    total = len(layers)
    done = 0
    fixed: list[tuple[Path, str] | None] = [None] * total
    workers = 2 if target >= 4096 else 4
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = {pool.submit(fix_one, item): i for i, item in enumerate(layers)}
        for future in as_completed(futures):
            if stop_event.is_set():
                for pending in futures:
                    pending.cancel()
                return False, [], "已取消"
            i = futures[future]
            try:
                ok, msg = future.result()
            except Exception as exc:
                ok, msg = False, str(exc)
            if not ok:
                for pending in futures:
                    pending.cancel()
                return False, [], msg
            layer_png, name = layers[i]
            fixed[i] = (fixed_dir / layer_png.name, name)
            done += 1
            if on_progress:
                on_progress(done, total, name)
    return True, [item for item in fixed if item], ""


def build_layered_svg(frame_svg: Path, out_svg: Path, tool: Toolchain,
                      margin: float = 0.015) -> tuple[bool, int, str]:
    """把当前帧写成单个多组 SVG：每个部件一个 <g>，保留矢量路径。"""
    frame_svg = Path(frame_svg)
    out_svg = Path(out_svg)
    try:
        root = ET.parse(str(frame_svg)).getroot()
    except Exception as exc:
        return False, 0, str(exc)
    root_g = root.find(SVG + "g")
    defs = root.find(SVG + "defs")
    layers = analyze_frame_layers(frame_svg)
    if not layers:
        return False, 0, "没有拆出图层"
    all_uses = list(root.iter(SVG + "use"))
    fla_groups = [
        el for el in root.iter(SVG + "g")
        if el.get("data-fla-layer") == "1"
    ]

    def transform_of(el) -> str:
        parts = []
        x = el.get("x")
        y = el.get("y")
        if x or y:
            parts.append(f"translate({x or '0'},{y or '0'})")
        tr = el.get("transform")
        if tr:
            parts.append(tr)
        return " ".join(parts)

    box = tool.native_bbox(frame_svg)
    if box is None:
        cw, ch = Toolchain._svg_canvas_size(frame_svg)
        box = (0.0, 0.0, float(cw), float(ch))
    bx, by, bw, bh = box
    m = margin * max(bw, bh)
    bx -= m
    by -= m
    bw += 2 * m
    bh += 2 * m

    ET.register_namespace("", SVG_NS)
    ET.register_namespace("xlink", XLINK_NS)
    ET.register_namespace("ffdec", FFDEC_NS)
    new_root = ET.Element(SVG + "svg", dict(root.attrib))
    new_root.set("width", f"{bw:.3f}px")
    new_root.set("height", f"{bh:.3f}px")
    new_root.set("viewBox", f"{bx:.4f} {by:.4f} {bw:.4f} {bh:.4f}")
    if defs is not None:
        new_root.append(copy.deepcopy(defs))
    for i, layer in enumerate(layers):
        group = ET.SubElement(
            new_root, SVG + "g",
            {"id": f"layer_{i + 1:02d}", "data-name": layer.name},
        )
        title = ET.SubElement(group, SVG + "title")
        title.text = layer.name
        parent = group
        if root_g is not None:
            tr = transform_of(root_g)
            if tr:
                parent = ET.SubElement(parent, SVG + "g", {"transform": tr})
        for ai in reversed(layer.ancestors):
            if ai < 0 or ai >= len(all_uses):
                continue
            tr = transform_of(all_uses[ai])
            if tr:
                parent = ET.SubElement(parent, SVG + "g", {"transform": tr})
        if fla_groups:
            if 0 <= layer.index < len(fla_groups):
                parent.append(copy.deepcopy(fla_groups[layer.index]))
            continue
        if not all_uses:
            for child in list(root):
                if child.tag != SVG + "defs":
                    parent.append(copy.deepcopy(child))
            continue
        target = all_uses[layer.index] if 0 <= layer.index < len(all_uses) else None
        if target is None:
            continue
        parent.append(copy.deepcopy(target))
    rebase_tree_hrefs(new_root, frame_svg.parent, out_svg.parent)
    try:
        out_svg.parent.mkdir(parents=True, exist_ok=True)
        out_svg.write_bytes(ET.tostring(
            new_root, encoding="utf-8", xml_declaration=True
        ))
    except Exception as exc:
        return False, 0, str(exc)
    return True, len(layers), ""


def assemble_layered_psd(layers: list[tuple[Path, str]], out_psd: Path,
                         width: int, height: int, work_dir: Path,
                         colors: list[str] | None = None) -> tuple[bool, str]:
    """调用 Photoshop JSX，把 PNG 图层合成为多图层 PSD。"""
    out_psd = Path(out_psd)
    work_dir = Path(work_dir)
    work_dir.mkdir(parents=True, exist_ok=True)
    jsx = work_dir / "assemble.jsx"
    ps1 = work_dir / "assemble.ps1"
    out_psd.parent.mkdir(parents=True, exist_ok=True)

    sep = "," + chr(10)
    files = sep.join(json.dumps(p.resolve().as_posix(), ensure_ascii=False)
                     for p, _ in layers)
    names = sep.join(json.dumps(n, ensure_ascii=False) for _, n in layers)
    out_js = json.dumps(out_psd.resolve().as_posix(), ensure_ascii=False)

    script = """#target photoshop
app.displayDialogs = DialogModes.NO;
var doc = app.documents.add(__WIDTH__, __HEIGHT__, 72, "RocoLayers", NewDocumentMode.RGB, DocumentFill.TRANSPARENT);
var baseLayer = doc.activeLayer;
var files = [
__FILES__
];
var names = [
__NAMES__
];
try {
    for (var i = 0; i < files.length; i++) {
        var src = app.open(new File(files[i]));
        try {
            var lyr = src.activeLayer.duplicate(doc, ElementPlacement.PLACEATBEGINNING);
            app.activeDocument = doc;
            doc.activeLayer.name = names[i];
        } finally {
            try { src.close(SaveOptions.DONOTSAVECHANGES); } catch (e) {}
        }
    }
    try { baseLayer.remove(); } catch (e) {}
    app.activeDocument = doc;
    var opts = new PhotoshopSaveOptions();
    opts.layers = true;
    opts.embedColorProfile = true;
    doc.saveAs(new File(__OUT__), opts, true);
} finally {
    try { doc.close(SaveOptions.DONOTSAVECHANGES); } catch (e) {}
}
"""
    script = (script.replace("__WIDTH__", str(width))
                    .replace("__HEIGHT__", str(height))
                    .replace("__FILES__", files)
                    .replace("__NAMES__", names)
                    .replace("__OUT__", out_js))
    jsx.write_text(script, encoding="utf-8")

    safe_jsx = str(jsx.resolve()).replace("'", "''")
    ps_lines = [
        "$ErrorActionPreference='Stop'",
        "$before = @(Get-Process Photoshop -ErrorAction SilentlyContinue | Select-Object -ExpandProperty Id)",
        "$newPids = @()",
        "$err = ''",
        "try {",
        "  $ps = New-Object -ComObject Photoshop.Application",
        "  $after = @(Get-Process Photoshop -ErrorAction SilentlyContinue | Select-Object -ExpandProperty Id)",
        "  $newPids = @($after | Where-Object { $before -notcontains $_ })",
        "  $tries = 0",
        "  while ($before.Count -eq 0 -and $newPids.Count -eq 0 -and $tries -lt 25) {",
        "    Start-Sleep -Milliseconds 200",
        "    $after = @(Get-Process Photoshop -ErrorAction SilentlyContinue | Select-Object -ExpandProperty Id)",
        "    $newPids = @($after | Where-Object { $before -notcontains $_ })",
        "    $tries++",
        "  }",
        "  if ($newPids.Count -gt 0) { $ps.Visible = $false }",
        f"  $ps.DoJavaScriptFile('{safe_jsx}')",
        "} catch {",
        "  $err = $_.Exception.Message",
        "} finally {",
        "  if ($newPids.Count -gt 0) {",
        "    try { $ps.Quit() } catch {}",
        "    Start-Sleep -Milliseconds 500",
        "    foreach ($procId in $newPids) {",
        "      Stop-Process -Id $procId -Force -ErrorAction SilentlyContinue",
        "    }",
        "  }",
        "}",
        "if ($err) { Write-Output ('ERR: ' + $err); exit 1 }",
    ]
    ps1.write_text(chr(10).join(ps_lines), encoding="utf-8")
    try:
        proc = subprocess.run(
            ["powershell", "-NoProfile", "-ExecutionPolicy", "Bypass", "-File", str(ps1)],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=600, creationflags=creation_flags(),
        )
    except Exception as exc:
        return False, str(exc)
    detail = (proc.stdout or proc.stderr or "").strip()
    if proc.returncode != 0:
        return False, detail or "Photoshop 脚本执行失败"
    if not out_psd.is_file() or out_psd.stat().st_size == 0:
        return False, detail or "Photoshop 没有生成 PSD"
    return True, str(out_psd)


def creation_flags() -> int:
    return CREATE_NO_WINDOW if os.name == "nt" else 0


# ---------------------------------------------------------------------------
# 工具路径检测
# ---------------------------------------------------------------------------

def detect_ffdec() -> str:
    # 优先用工具目录自带的便携版：26.2 及更早版本在部分 SWF 上
    # 的 morph shape 修复会卡到无法完成，26.4+ 才修好。
    bundled = BASE_DIR / "tools" / "ffdec-26.6.0" / "ffdec-cli.exe"
    if bundled.is_file():
        return str(bundled)
    for name in ("ffdec-cli.exe", "ffdec-cli"):
        found = shutil.which(name)
        if found:
            return found
    candidates = []
    for drive in ("W:", "C:", "D:", "E:"):
        candidates.extend([
            Path(f"{drive}/Program Files (x86)/FFDec/ffdec-cli.exe"),
            Path(f"{drive}/Program Files/FFDec/ffdec-cli.exe"),
            Path(f"{drive}/FFDec/ffdec-cli.exe"),
        ])
    for candidate in candidates:
        if candidate.is_file():
            return str(candidate)
    return ""


def detect_ffmpeg() -> str:
    """找一个可用的 ffmpeg：优先 PATH，其次常见软件自带的 full build。"""
    for name in ("ffmpeg.exe", "ffmpeg"):
        found = shutil.which(name)
        if found:
            return found

    bundled = BASE_DIR / "tools" / "ffmpeg" / "ffmpeg.exe"
    if bundled.is_file():
        return str(bundled)

    candidates: list[Path] = []
    # 常见播放器/剪辑软件自带的 ffmpeg（多数是 full build，带 prores/alpha 支持）
    for drive in ("W:", "C:", "D:", "E:"):
        candidates.extend([
            Path(f"{drive}/dandanplay/ffmpeg/ffmpeg.exe"),
            Path(f"{drive}/Program Files/ffmpeg/bin/ffmpeg.exe"),
            Path(f"{drive}/ffmpeg/bin/ffmpeg.exe"),
        ])
    try:
        for base_dir in (Path("W:/jianying"), Path("C:/Program Files"), Path("W:/Program Files")):
            if not base_dir.is_dir():
                continue
            for candidate in base_dir.glob("*/**/ffmpeg.exe"):
                candidates.append(candidate)
                if len(candidates) > 40:
                    break
    except OSError:
        pass

    for candidate in candidates:
        try:
            if not candidate.is_file():
                continue
            proc = subprocess.run(
                [str(candidate), "-hide_banner", "-version"],
                capture_output=True, text=True, timeout=15,
                creationflags=CREATE_NO_WINDOW,
            )
            if proc.returncode == 0:
                return str(candidate)
        except Exception:
            continue
    return ""


def photoshop_available() -> bool:
    """只查 COM 注册，不启动 Photoshop。"""
    try:
        proc = subprocess.run(
            ["powershell", "-NoProfile", "-Command",
             "if ([type]::GetTypeFromProgID('Photoshop.Application')) { 'ok' } else { 'no' }"],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=20, creationflags=CREATE_NO_WINDOW,
        )
        return "ok" in (proc.stdout or "")
    except Exception:
        return False


def detect_animate() -> str:
    for name in ("Animate.exe", "animate.exe"):
        found = shutil.which(name)
        if found:
            return found
    candidates: list[Path] = []
    for base in (Path("W:/Program Files"), Path("C:/Program Files"),
                 Path("C:/Program Files (x86)"), Path("D:/Program Files"),
                 Path("E:/Program Files"), Path("W:/Program Files (x86)")):
        if not base.is_dir():
            continue
        try:
            for pattern in ("Adobe Animate/Adobe Animate */Animate.exe",
                            "Adobe/Adobe Animate */Animate.exe",
                            "Adobe Animate/Animate.exe",
                            "Adobe Animate */Animate.exe",
                            "Adobe/Adobe Animate/Animate.exe"):
                candidates.extend(base.glob(pattern))
        except OSError:
            continue
    if not candidates:
        return ""
    return str(sorted(candidates, key=lambda p: p.parent.name.lower())[-1])


def detect_magick() -> str:
    for name in ("magick.exe", "magick"):
        found = shutil.which(name)
        if found:
            return found
    for base in (Path("W:/Program Files"), Path("C:/Program Files"),
                 Path("D:/Program Files"), Path("E:/Program Files")):
        if not base.exists():
            continue
        try:
            for candidate in base.glob("ImageMagick-*/magick.exe"):
                if candidate.is_file():
                    return str(candidate)
        except OSError:
            continue
    return ""


# ---------------------------------------------------------------------------
# 在线素材下载（洛克王国官方 CDN）
# ---------------------------------------------------------------------------

RESOURCE_BASE = "https://res.17roco.qq.com"
ANGEL_CONFIG_URL = f"{RESOURCE_BASE}/conf/Angel.config"
NPC_LIST_URL = f"{RESOURCE_BASE}/res/task2/sourceFile/publicNpcList.xml"
VER_CONFIG_URL = f"{RESOURCE_BASE}/ver.config"
NPC_SOURCE_STATIC = {
    "res/task2/sourceFile/publicNpcList.xml",
    "res/task2/sourceFile/920_SaveFile.xml",
    "conf/Angel.config",
}
NPC_SOURCE_RES = (
    re.compile(r"^res/scene/[^/]+/npc\.xml$"),
    re.compile(r"^res/task2/scripts/[^/]+\.xml$"),
)
RESOURCE_USER_AGENT = "Mozilla/4.0 (compatible; MSIE 6.0; Windows NT 5.0)"
PET_CATALOG_MAX_AGE = 7 * 24 * 3600
CATALOG_CHECK_INTERVAL = 120
CATALOG_AUTO_REFRESH_MS = 5 * 60 * 1000
SPIRIT_DES_RE = re.compile(r"<SpiritDes\b([^>]*)/>", re.S)
SKIN_DES_RE = re.compile(r"<spiritSkinDes\b([^>]*)/>", re.S)
NPC_ITEM_RE = re.compile(r"<npcItem\b([^>]*)/>", re.S)
XML_ATTR_RE = re.compile(r'([A-Za-z0-9_]+)="([^"]*)"')


def default_material_dir() -> str:
    """默认素材保存目录：工具上一级（洛克王国资源根目录），否则用工具目录。"""
    parent = BASE_DIR.parent
    if parent.is_dir() and parent != BASE_DIR:
        return str(parent)
    return str(BASE_DIR / "素材下载")


def resource_request(url: str, extra_headers: dict | None = None) -> urllib.request.Request:
    headers = {
        "User-Agent": RESOURCE_USER_AGENT,
        "Accept": "*/*",
        "Cache-Control": "no-cache",
    }
    if extra_headers:
        headers.update({k: v for k, v in extra_headers.items() if v})
    return urllib.request.Request(url, headers=headers)


def decompress_angel_config(raw: bytes) -> str:
    """官方 Angel.config 是偏移若干字节后的 zlib 压缩 XML；兼容未压缩版本。"""
    for offset in range(min(len(raw), 32)):
        try:
            data = zlib.decompress(raw[offset:])
        except zlib.error:
            continue
        if b"<SpiritDes" in data or b"<data" in data:
            return data.decode("utf-8", "replace")
    if b"<SpiritDes" in raw:
        return raw.decode("utf-8", "replace")
    raise ValueError("无法解压官方配置文件")


def parse_pet_catalog(text: str) -> list[dict]:
    """从 Angel.config / AngelConfig.xml 中提取宠物列表（按编号去重排序）。"""
    pets: list[dict] = []
    seen: set[str] = set()
    for match in SPIRIT_DES_RE.finditer(text):
        attrs = dict(XML_ATTR_RE.findall(match.group(1)))
        pid = str(attrs.get("id") or "").strip()
        if not pid or pid in seen:
            continue
        src = str(attrs.get("src") or "").strip()
        icon = str(attrs.get("iconSrc") or "").strip()
        if not src and not icon:
            continue
        seen.add(pid)
        pets.append({
            "id": pid,
            "num": int(pid) if pid.isdigit() else 0,
            "name": unescape(str(attrs.get("name") or "")),
            "src": src,
            "previewSrc": str(attrs.get("previewSrc") or "").strip(),
            "iconSrc": icon,
            "skinnum": str(attrs.get("skinnum") or "0"),
        })
    pets.sort(key=lambda p: (p["num"], p["id"]))
    return pets


def parse_skin_catalog(text: str) -> list[dict]:
    """从 Angel.config 的 <spiritSkinDes> 中提取皮肤列表。

    皮肤编号为 6 位：1 + 4 位宠物编号 + 1 位序号，资源文件名直接用皮肤编号
    （如 129280-.swf / 129280-idle.swf / 129280-.png）。
    """
    skins: list[dict] = []
    seen: set[str] = set()
    for match in SKIN_DES_RE.finditer(text):
        attrs = dict(XML_ATTR_RE.findall(match.group(1)))
        sid = str(attrs.get("id") or "").strip()
        if not sid or sid in seen:
            continue
        seen.add(sid)
        pet_id = ""
        seq = 0
        if sid.isdigit() and len(sid) == 6 and sid.startswith("1"):
            pet_id = sid[1:-1]
            seq = int(sid[-1])
        skins.append({
            "id": sid,
            "num": int(sid) if sid.isdigit() else 0,
            "name": unescape(str(attrs.get("name") or "")),
            "quality": str(attrs.get("quality") or ""),
            "pet_id": pet_id,
            "seq": seq,
            "src": f"{sid}-.swf",
            "previewSrc": f"{sid}-idle.swf",
            "iconSrc": f"{sid}-.png",
        })
    skins.sort(key=lambda s: (s["num"], s["id"]))
    return skins


def local_angel_config_paths() -> list[Path]:
    paths = []
    appdata = os.environ.get("APPDATA")
    if appdata:
        paths.append(
            Path(appdata) / "Tencent" / "MingXi" / "MxMicroClient"
            / "config" / "AngelConfig.xml"
        )
    return paths


CATALOG_SCHEMA = 2
SKILL_TYPE_LABELS = {"1": "物理", "2": "魔法"}
EQUIP_TYPE_LABELS = {"0": "武器", "1": "防具", "2": "饰品"}
CATALOG_KEYS = ("pets", "skins", "maps", "skills", "talents", "equipment", "weather")


def parse_property_map(text: str) -> dict[str, str]:
    result: dict[str, str] = {}
    for tag in re.findall(r"<PropertyDes\b([^>]*)/>", text, re.S):
        attrs = dict(XML_ATTR_RE.findall(tag))
        pid = str(attrs.get("id") or "").strip()
        name = str(attrs.get("name") or "").strip()
        if pid and name and pid not in result:
            result[pid] = name
    return result


def parse_skill_catalog(text: str) -> list[dict]:
    props = parse_property_map(text)
    skills: list[dict] = []
    seen: set[str] = set()
    for tag in re.findall(r"<SpiritSkillDes\b([^>]*)/>", text, re.S):
        attrs = dict(XML_ATTR_RE.findall(tag))
        sid = str(attrs.get("id") or "").strip()
        if not sid or sid in seen:
            continue
        seen.add(sid)
        prop_id = str(attrs.get("property") or "").strip()
        power = str(attrs.get("power") or "").strip()
        pp = str(attrs.get("ppMax") or "").strip()
        attack = str(attrs.get("attackType") or "").strip()
        skills.append({
            "id": sid,
            "num": int(sid) if sid.isdigit() else 0,
            "name": unescape(str(attrs.get("name") or "")),
            "property_id": prop_id,
            "property": props.get(prop_id, prop_id),
            "power": power or "--",
            "pp": pp or "--",
            "speed": str(attrs.get("speed") or "").strip(),
            "attack_type": SKILL_TYPE_LABELS.get(attack, "变化") if attack else "变化",
            "description": unescape(str(attrs.get("description") or "")),
            "src": str(attrs.get("src") or "").strip(),
            "super_src": str(attrs.get("superFormSrc") or "").strip(),
        })
    skills.sort(key=lambda k: (k["num"], k["id"]))
    return skills


def parse_map_catalog(text: str) -> list[dict]:
    best: dict[str, tuple[tuple[int, float], dict]] = {}
    for tag in re.findall(r"<SceneDes\b([^>]*)/>", text, re.S):
        attrs = dict(XML_ATTR_RE.findall(tag))
        mid = str(attrs.get("id") or "").strip()
        if not mid or not mid.isdigit():
            continue
        try:
            scene_ver = int(str(attrs.get("sceneVer") or "0").strip() or 0)
        except ValueError:
            scene_ver = 0
        try:
            ver = float(str(attrs.get("ver") or "0").strip() or 0)
        except ValueError:
            ver = 0.0
        bgm = [
            b.strip() for b in re.split(r"[|,]", str(attrs.get("bgMusic") or ""))
            if b.strip()
        ]
        item = {
            "id": mid,
            "num": int(mid),
            "name": unescape(str(attrs.get("name") or "")),
            "bgm": bgm,
            "bgm_text": "|".join(bgm),
            "scene_ver": scene_ver,
            "ver": ver,
        }
        score = (scene_ver, ver)
        if mid not in best or score > best[mid][0]:
            best[mid] = (score, item)
    maps = [item for _score, item in best.values()]
    maps.sort(key=lambda m: (m["num"], m["id"]))
    return maps


def parse_talent_catalog(text: str) -> list[dict]:
    talents: list[dict] = []
    seen: set[str] = set()
    for tag in re.findall(r"<talentDes\b([^>]*)/>", text, re.S):
        attrs = dict(XML_ATTR_RE.findall(tag))
        tid = str(attrs.get("id") or "").strip()
        if not tid or tid in seen or tid == "0":
            continue
        seen.add(tid)
        talents.append({
            "id": tid,
            "num": int(tid) if tid.isdigit() else 0,
            "name": unescape(str(attrs.get("name") or "")),
            "description": unescape(str(attrs.get("des") or "")),
        })
    talents.sort(key=lambda t: (t["num"], t["id"]))
    return talents


def parse_equipment_catalog(text: str) -> list[dict]:
    items: list[dict] = []
    seen: set[str] = set()
    for tag in re.findall(r"<EquipmentDes\b([^>]*)/>", text, re.S):
        attrs = dict(XML_ATTR_RE.findall(tag))
        eid = str(attrs.get("id") or "").strip()
        if not eid or eid in seen:
            continue
        seen.add(eid)
        etype = str(attrs.get("type") or "0").strip()
        items.append({
            "id": eid,
            "num": int(eid) if eid.isdigit() else 0,
            "name": unescape(str(attrs.get("name") or "")),
            "type": etype,
            "type_label": EQUIP_TYPE_LABELS.get(etype, etype),
            "level": str(attrs.get("level") or "").strip(),
            "get_from": unescape(str(attrs.get("getFrom") or "")),
        })
    items.sort(key=lambda e: (e["num"], e["id"]))
    return items


def local_combat_config_paths() -> list[Path]:
    paths = []
    appdata = os.environ.get("APPDATA")
    if appdata:
        paths.append(
            Path(appdata) / "Tencent" / "MingXi" / "MxMicroClient"
            / "config" / "CombatConfig.xml"
        )
    return paths


def parse_weather_catalog() -> list[dict]:
    for candidate in local_combat_config_paths():
        try:
            if not candidate.is_file():
                continue
            text = candidate.read_text(encoding="utf-8", errors="replace")
        except OSError:
            continue
        weathers: list[dict] = []
        seen: set[str] = set()
        for tag in re.findall(r"<Weather\b([^>]*)>", text, re.S):
            attrs = dict(XML_ATTR_RE.findall(tag))
            wid = str(attrs.get("id") or "").strip()
            tooltip = unescape(str(attrs.get("tooltip") or "")).strip()
            if not wid or wid in seen or not tooltip or not wid.isdigit():
                continue
            if int(wid) >= 100:
                continue
            seen.add(wid)
            name = tooltip.split("：", 1)[0].split(":", 1)[0].strip() or f"天气 {wid}"
            weathers.append({
                "id": wid,
                "num": int(wid),
                "name": name,
                "description": tooltip,
                "src": f"{wid}.swf",
            })
        weathers.sort(key=lambda w: (w["num"], w["id"]))
        return weathers
    return []


def load_cached_catalog(cache_dir: Path) -> tuple[dict, dict] | None:
    """同步读取本地缓存（宠物/皮肤/技能/地图/天赋/装备/天气），供界面秒开。"""
    path = Path(cache_dir) / "angel_pets.json"
    if not path.is_file():
        return None
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(data, dict):
            return None
        if int(data.get("schema") or 0) != CATALOG_SCHEMA:
            return None
        catalog = {
            key: data.get(key) if isinstance(data.get(key), list) else []
            for key in CATALOG_KEYS
        }
        if not catalog["pets"]:
            return None
        mtime = path.stat().st_mtime
        meta = {
            "mtime": mtime,
            "lastModified": str(data.get("lastModified") or ""),
            "etag": str(data.get("etag") or ""),
            "checkedAt": float(data.get("checkedAt") or 0),
        }
        return catalog, meta
    except Exception:
        return None


def _save_catalog_cache(json_path: Path, catalog: dict,
                        last_modified: str = "", etag: str = "",
                        checked_at: int | None = None) -> None:
    payload = {
        "schema": CATALOG_SCHEMA,
        "saved": time.strftime("%Y-%m-%d %H:%M:%S"),
        "checkedAt": int(time.time()) if checked_at is None else int(checked_at),
        "lastModified": last_modified,
        "etag": etag,
    }
    for key in CATALOG_KEYS:
        payload[key] = catalog.get(key) or []
    json_path.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8")


def fetch_pet_catalog(cache_dir: Path, force: bool = False,
                      check_interval: int = CATALOG_CHECK_INTERVAL) -> tuple[dict, str]:
    """读取/自动爬取宠物、皮肤、技能、地图、天赋、装备、天气目录。

    每次调用都会在线检查一次官方 Angel.config（带 If-Modified-Since / ETag 条件请求，
    未变化时服务端返回 304，不重复下载）；2 分钟内重复调用直接复用缓存。
    官方在线失败时依次回退：本机微端 AngelConfig.xml → 旧缓存。
    """
    cache_dir = Path(cache_dir)
    cache_dir.mkdir(parents=True, exist_ok=True)
    json_path = cache_dir / "angel_pets.json"
    cached = load_cached_catalog(cache_dir)
    if cached:
        c_cat, c_meta = cached
        if (not force and c_meta["checkedAt"]
                and time.time() - c_meta["checkedAt"] < check_interval):
            stamp = time.strftime("%Y-%m-%d %H:%M", time.localtime(c_meta["mtime"]))
            return c_cat, f"本地缓存（{stamp}）"

    conditional: dict[str, str] = {}
    if cached:
        if cached[1]["lastModified"]:
            conditional["If-Modified-Since"] = cached[1]["lastModified"]
        if cached[1]["etag"]:
            conditional["If-None-Match"] = cached[1]["etag"]

    text = None
    source = ""
    last_modified = ""
    etag = ""
    not_modified = False
    errors: list[str] = []
    try:
        with urllib.request.urlopen(
            resource_request(ANGEL_CONFIG_URL, conditional), timeout=25
        ) as resp:
            raw = resp.read()
            last_modified = str(resp.headers.get("Last-Modified") or "")
            etag = str(resp.headers.get("ETag") or "")
        text = decompress_angel_config(raw)
        source = "官方配置（自动更新）"
        try:
            (cache_dir / "Angel.config").write_bytes(raw)
        except OSError:
            pass
    except urllib.error.HTTPError as exc:
        if exc.code == 304 and cached:
            not_modified = True
        else:
            errors.append(f"在线获取失败：{exc}")
    except Exception as exc:
        errors.append(f"在线获取失败：{exc}")

    if not_modified and cached:
        c_cat, c_meta = cached
        try:
            _save_catalog_cache(
                json_path, c_cat,
                c_meta["lastModified"], c_meta["etag"], int(time.time()),
            )
        except OSError:
            pass
        stamp = time.strftime("%Y-%m-%d %H:%M", time.localtime(c_meta["mtime"]))
        return c_cat, f"官方配置（已是最新，{stamp}）"

    if text is None:
        for candidate in local_angel_config_paths():
            try:
                if candidate.is_file():
                    text = candidate.read_text(encoding="utf-8", errors="replace")
                    source = f"本机微端配置（{candidate}）"
                    break
            except Exception as exc:
                errors.append(f"读取 {candidate} 失败：{exc}")

    if text is None and cached:
        c_cat, c_meta = cached
        stamp = time.strftime("%Y-%m-%d %H:%M", time.localtime(c_meta["mtime"]))
        return c_cat, f"旧缓存（{stamp}，离线）"

    if text is None:
        raise RuntimeError("；".join(errors) or "无法获取宠物列表")

    pets = parse_pet_catalog(text)
    if not pets:
        raise RuntimeError("已获取配置，但没有解析到宠物数据")
    weather = parse_weather_catalog()
    if not weather and cached:
        weather = list(cached[0].get("weather") or [])
    catalog = {
        "pets": pets,
        "skins": parse_skin_catalog(text),
        "maps": parse_map_catalog(text),
        "skills": parse_skill_catalog(text),
        "talents": parse_talent_catalog(text),
        "equipment": parse_equipment_catalog(text),
        "weather": weather,
    }
    try:
        _save_catalog_cache(json_path, catalog, last_modified, etag)
    except OSError:
        pass
    return catalog, source


# -- NPC 列表（publicNpcList + 场景 npc.xml + 任务脚本，自动爬取并缓存） ----

NPC_TAG_RE = re.compile(r"<(\w+)\b([^>]*)>", re.S)
NPC_COMMENT_RE = re.compile(r"<!--.*?-->", re.S)
NPC_PARSER_VERSION = 2


def is_npc_source_path(path: str) -> bool:
    if path in NPC_SOURCE_STATIC:
        return True
    return any(rx.match(path) for rx in NPC_SOURCE_RES)


def parse_ver_config(raw: bytes) -> tuple[dict[str, str], list[str]]:
    """解析官方 ver.config（zip → ver.xml）。

    返回 (NPC 相关 XML 的 path → version, res/npc/<id>/ 资源里出现的全部 NPC 编号)。
    """
    try:
        with zipfile.ZipFile(io.BytesIO(raw)) as zf:
            name = "ver.xml" if "ver.xml" in zf.namelist() else zf.namelist()[0]
            text = zf.read(name).decode("utf-8", "replace")
    except zipfile.BadZipFile:
        text = raw.decode("utf-8", "replace")
    result: dict[str, str] = {}
    for match in re.finditer(r'<file\s+path="([^"]+)"\s+version="([^"]*)"', text):
        path, ver = match.group(1), match.group(2)
        if is_npc_source_path(path):
            result[path] = ver
    res_ids = sorted({
        m.group(1) for m in re.finditer(r'res/npc/(\d+)/', text)
        if _valid_npc_id(m.group(1))
    })
    return result, res_ids


def _valid_npc_id(nid: str) -> bool:
    return nid.isdigit() and len(nid) >= 6


def _normalize_npc_name(name: str) -> str:
    value = str(name or "").strip()
    return "" if value.lower() in ("null", "none") else value


def _valid_npc_name(name: str) -> bool:
    return bool(_normalize_npc_name(name))


def extract_npc_pairs(text: str) -> list[list[str]]:
    """从一个配置/脚本 XML 中提取 [npcID, name, remark] 去重列表。

    无名 NPC（name=""）也保留，name 为空字符串，后续界面显示为「未命名」。
    """
    text = NPC_COMMENT_RE.sub("", text)
    pairs: dict[tuple[str, str], str] = {}
    for match in re.finditer(r"<npcItem\b([^>]*)/>", text):
        attrs = dict(XML_ATTR_RE.findall(match.group(1)))
        nid = str(attrs.get("id") or "").strip()
        name = _normalize_npc_name(unescape(str(attrs.get("name") or "")))
        remark = unescape(str(attrs.get("remark") or "")).strip()
        if _valid_npc_id(nid):
            pairs.setdefault((nid, name), remark)
    for match in NPC_TAG_RE.finditer(text):
        attrs = dict(XML_ATTR_RE.findall(match.group(2)))
        nid = str(
            attrs.get("npcID") or attrs.get("npcId") or attrs.get("npcid") or ""
        ).strip()
        if not _valid_npc_id(nid):
            continue
        raw_name = attrs.get("npcName")
        if raw_name is None:
            raw_name = attrs.get("name") or ""
        name = _normalize_npc_name(unescape(str(raw_name)))
        pairs.setdefault((nid, name), "")
    return [[nid, name, remark] for (nid, name), remark in pairs.items()]


def _merge_npc_votes(votes: dict[str, dict[str, int]],
                     remarks: dict[str, str]) -> list[dict]:
    npcs: list[dict] = []
    for nid, names in votes.items():
        nonempty = {n: c for n, c in names.items() if n}
        if nonempty:
            best = max(nonempty.items(), key=lambda kv: (kv[1], kv[0]))[0]
        else:
            best = ""
        npcs.append({
            "id": nid,
            "num": int(nid),
            "name": best,
            "remark": remarks.get(nid, ""),
        })
    npcs.sort(key=lambda n: (n["num"], n["id"]))
    return npcs


def parse_npc_catalog(text: str) -> list[dict]:
    """兼容旧接口：从单个 publicNpcList.xml 提取 NPC 列表。"""
    votes: dict[str, dict[str, int]] = {}
    remarks: dict[str, str] = {}
    for nid, name, remark in extract_npc_pairs(text):
        votes.setdefault(nid, {})
        votes[nid][name] = votes[nid].get(name, 0) + 1
        if remark:
            remarks.setdefault(nid, remark)
    return _merge_npc_votes(votes, remarks)


def load_cached_npc_catalog(cache_dir: Path) -> tuple[list[dict], dict] | None:
    """同步读取 NPC 缓存（npc_list.json），供界面秒开。"""
    path = Path(cache_dir) / "npc_list.json"
    if not path.is_file():
        return None
    try:
        data = json.loads(path.read_text(encoding="utf-8"))
        if not isinstance(data, dict):
            return None
        npcs = data.get("npcs")
        if not isinstance(npcs, list) or not npcs:
            return None
        sources = data.get("sources")
        ver_paths = data.get("verPaths")
        res_npc_ids = data.get("resNpcIds")
        mtime = path.stat().st_mtime
        meta = {
            "mtime": mtime,
            "lastModified": str(data.get("lastModified") or ""),
            "etag": str(data.get("etag") or ""),
            "checkedAt": float(data.get("checkedAt") or 0),
            "sources": sources if isinstance(sources, dict) else {},
            "verPaths": ver_paths if isinstance(ver_paths, dict) else {},
            "resNpcIds": res_npc_ids if isinstance(res_npc_ids, list) else None,
            "parser": int(data.get("parser") or 0),
        }
        return npcs, meta
    except Exception:
        return None


def _save_npc_cache(json_path: Path, npcs: list[dict],
                    last_modified: str = "", etag: str = "",
                    checked_at: int | None = None,
                    sources: dict | None = None,
                    ver_paths: dict | None = None,
                    res_npc_ids: list[str] | None = None) -> None:
    payload = {
        "saved": time.strftime("%Y-%m-%d %H:%M:%S"),
        "checkedAt": int(time.time()) if checked_at is None else int(checked_at),
        "lastModified": last_modified,
        "etag": etag,
        "parser": NPC_PARSER_VERSION,
        "verPaths": ver_paths or {},
        "resNpcIds": res_npc_ids or [],
        "sources": sources or {},
        "npcs": npcs,
    }
    json_path.write_text(json.dumps(payload, ensure_ascii=False), encoding="utf-8")


def fetch_npc_catalog(cache_dir: Path, force: bool = False,
                      check_interval: int = CATALOG_CHECK_INTERVAL) -> tuple[list[dict], str]:
    """自动爬取完整 NPC 列表，返回 (NPC 列表, 来源说明)。

    数据来源（全部为官方 CDN 上 ver.config 登记的 XML）：
      - res/task2/sourceFile/publicNpcList.xml（公共 NPC 列表）
      - res/scene/*/npc.xml（各场景 NPC）
      - res/task2/scripts/*.xml（任务脚本里的 npcID / npcName 对话）
      - res/task2/sourceFile/920_SaveFile.xml
      - conf/Angel.config（NPC 对话 npcID / npcName）
    先条件请求 ver.config（304 则直接用缓存），再按 ver.xml 的 version 增量下载
    有变化的文件；解析结果和每个来源文件的版本一起缓存到 cache/npc_list.json。
    """
    cache_dir = Path(cache_dir)
    cache_dir.mkdir(parents=True, exist_ok=True)
    json_path = cache_dir / "npc_list.json"
    cached = load_cached_npc_catalog(cache_dir)
    if cached:
        c_npcs, c_meta = cached
        if (not force and c_meta["checkedAt"]
                and time.time() - c_meta["checkedAt"] < check_interval):
            stamp = time.strftime("%Y-%m-%d %H:%M", time.localtime(c_meta["mtime"]))
            return c_npcs, f"本地缓存（{stamp}）"

    conditional: dict[str, str] = {}
    if (cached and cached[1].get("verPaths")
            and cached[1].get("resNpcIds") is not None
            and cached[1].get("parser") == NPC_PARSER_VERSION):
        if cached[1]["lastModified"]:
            conditional["If-Modified-Since"] = cached[1]["lastModified"]
        if cached[1]["etag"]:
            conditional["If-None-Match"] = cached[1]["etag"]

    raw = None
    last_modified = ""
    etag = ""
    not_modified = False
    errors: list[str] = []
    try:
        with urllib.request.urlopen(
            resource_request(VER_CONFIG_URL, conditional), timeout=30
        ) as resp:
            raw = resp.read()
            last_modified = str(resp.headers.get("Last-Modified") or "")
            etag = str(resp.headers.get("ETag") or "")
    except urllib.error.HTTPError as exc:
        if exc.code == 304 and cached:
            not_modified = True
        else:
            errors.append(f"在线获取失败：{exc}")
    except Exception as exc:
        errors.append(f"在线获取失败：{exc}")

    relevant: dict[str, str] = {}
    res_npc_ids: list[str] | None = None
    if not_modified and cached:
        c_npcs, c_meta = cached
        relevant = c_meta.get("verPaths") or {}
        res_npc_ids = c_meta.get("resNpcIds") or []
        last_modified = c_meta["lastModified"]
        etag = c_meta["etag"]
        old_sources = c_meta.get("sources") or {}
        complete = bool(relevant) and all(
            path in old_sources
            and str(old_sources[path].get("version")) == str(ver)
            and isinstance(old_sources[path].get("pairs"), list)
            for path, ver in relevant.items()
        )
        if complete:
            try:
                _save_npc_cache(
                    json_path, c_npcs, last_modified, etag, int(time.time()),
                    old_sources, relevant, res_npc_ids,
                )
            except OSError:
                pass
            stamp = time.strftime("%Y-%m-%d %H:%M", time.localtime(c_meta["mtime"]))
            return c_npcs, f"官方 NPC 列表（已是最新，{stamp}）"
        # 代码升级新增了 NPC 来源文件，继续走增量下载补齐
    elif raw is None:
        if cached:
            c_npcs, c_meta = cached
            stamp = time.strftime("%Y-%m-%d %H:%M", time.localtime(c_meta["mtime"]))
            return c_npcs, f"旧缓存（{stamp}，离线）"
        raise RuntimeError("；".join(errors) or "无法获取 NPC 列表")
    else:
        relevant, res_npc_ids = parse_ver_config(raw)
        if not relevant:
            errors.append("ver.config 中没有找到 NPC 列表文件")

    old_sources = (
        (cached[1].get("sources") if cached else {})
        if cached and cached[1].get("parser") == NPC_PARSER_VERSION
        else {}
    ) or {}
    new_sources: dict[str, dict] = {}
    to_fetch: list[tuple[str, str]] = []
    for path, ver in relevant.items():
        old = old_sources.get(path)
        if (old and str(old.get("version")) == str(ver)
                and isinstance(old.get("pairs"), list)):
            new_sources[path] = old
        else:
            to_fetch.append((path, ver))

    fetch_errors: list[str] = []

    def fetch_one(item: tuple[str, str]):
        path, ver = item
        last_err = None
        for attempt in range(3):
            try:
                with urllib.request.urlopen(
                    resource_request(f"{RESOURCE_BASE}/{path}"), timeout=30
                ) as resp:
                    raw_bytes = resp.read()
                if path == "conf/Angel.config":
                    text = decompress_angel_config(raw_bytes)
                else:
                    text = raw_bytes.decode("utf-8", "replace")
                return path, ver, extract_npc_pairs(text), None
            except Exception as exc:
                last_err = exc
                time.sleep(0.4 * (attempt + 1))
        return path, ver, None, str(last_err)

    if to_fetch:
        with ThreadPoolExecutor(max_workers=8) as ex:
            for path, ver, pairs, err in ex.map(fetch_one, to_fetch):
                if pairs is not None:
                    new_sources[path] = {"version": str(ver), "pairs": pairs}
                else:
                    fetch_errors.append(f"{path}: {err}")
                    old = old_sources.get(path)
                    if old and isinstance(old.get("pairs"), list):
                        new_sources[path] = old

    votes: dict[str, dict[str, int]] = {}
    remarks: dict[str, str] = {}
    for src in new_sources.values():
        for item in src.get("pairs", []):
            if not isinstance(item, list) or len(item) < 2:
                continue
            nid, name = str(item[0]), _normalize_npc_name(str(item[1]))
            if not _valid_npc_id(nid):
                continue
            remark = str(item[2]) if len(item) > 2 else ""
            votes.setdefault(nid, {})
            if name:
                votes[nid][name] = votes[nid].get(name, 0) + 1
            if remark and nid not in remarks:
                remarks[nid] = remark
    # res/npc/<id>/ 资源目录里存在的编号也全部收录（无名显示为未命名）
    for rid in (res_npc_ids or []):
        if _valid_npc_id(rid):
            votes.setdefault(rid, {})
    npcs = _merge_npc_votes(votes, remarks)

    if not npcs:
        if cached:
            c_npcs, c_meta = cached
            stamp = time.strftime("%Y-%m-%d %H:%M", time.localtime(c_meta["mtime"]))
            return c_npcs, f"旧缓存（{stamp}，离线）"
        raise RuntimeError("；".join(errors + fetch_errors) or "没有解析到 NPC 数据")

    try:
        _save_npc_cache(
            json_path, npcs, last_modified, etag, int(time.time()),
            new_sources, relevant, res_npc_ids,
        )
    except OSError:
        pass
    source = (
        f"官方 NPC 列表（{len(npcs)} 个，来源 {len(new_sources)} 个文件，"
        f"本次更新 {len(to_fetch)} 个）"
    )
    if fetch_errors:
        source += f"，{len(fetch_errors)} 个失败"
    return npcs, source


@dataclass
class DownloadTask:
    url: str
    dest: Path
    label: str
    add_to_queue: bool = False
    optional: bool = False


class MaterialDownloadWorker(threading.Thread):
    """后台下载素材文件并向界面发送进度事件（并发 + 重试 + 跳过已存在）。"""

    MAX_WORKERS = 4
    MAX_RETRIES = 2

    def __init__(self, app, dialog, tasks: list[DownloadTask],
                 stop_event: threading.Event, skip_existing: bool = False):
        super().__init__(daemon=True)
        self.app = app
        self.dialog = dialog
        self.tasks = tasks
        self.stop_event = stop_event
        self.skip_existing = bool(skip_existing)

    @staticmethod
    def _retryable(exc: Exception) -> bool:
        if isinstance(exc, urllib.error.HTTPError):
            return exc.code in (408, 425, 429) or exc.code >= 500
        if isinstance(exc, (urllib.error.URLError, TimeoutError, ConnectionError)):
            return True
        return False

    def _download_once(self, task: DownloadTask) -> int:
        dest = task.dest
        dest.parent.mkdir(parents=True, exist_ok=True)
        tmp = dest.with_name(dest.name + ".part")
        size = 0
        try:
            with urllib.request.urlopen(
                resource_request(task.url), timeout=30
            ) as resp, open(tmp, "wb") as fh:
                while True:
                    if self.stop_event.is_set():
                        raise RuntimeError("已取消")
                    chunk = resp.read(65536)
                    if not chunk:
                        break
                    fh.write(chunk)
                    size += len(chunk)
            if self.stop_event.is_set():
                raise RuntimeError("已取消")
            if size <= 0:
                raise RuntimeError("服务器返回空文件")
            tmp.replace(dest)
            return size
        except Exception:
            try:
                if tmp.exists():
                    tmp.unlink()
            except OSError:
                pass
            raise

    def _process_task(self, task: DownloadTask):
        dest = task.dest
        if self.skip_existing and dest.is_file() and dest.stat().st_size > 0:
            return "skipped", dest.stat().st_size, None
        last_exc: Exception | None = None
        for attempt in range(self.MAX_RETRIES + 1):
            if self.stop_event.is_set():
                return "canceled", 0, None
            try:
                size = self._download_once(task)
                return "downloaded", size, None
            except Exception as exc:
                if isinstance(exc, RuntimeError) and str(exc) == "已取消":
                    return "canceled", 0, None
                last_exc = exc
                if attempt >= self.MAX_RETRIES or not self._retryable(exc):
                    break
                if self.stop_event.wait(0.5 * (attempt + 1)):
                    return "canceled", 0, None
        return "failed", 0, last_exc

    def run(self) -> None:
        total = len(self.tasks)
        downloaded: list[Path] = []
        added: list[Path] = []
        skipped: list[Path] = []
        failures: list[str] = []
        failed_tasks: list[DownloadTask] = []
        canceled = False
        completed = 0
        if total == 0:
            self.app.post((
                "material_done", self.dialog, True, False,
                downloaded, added, failures, total, skipped, failed_tasks,
            ))
            return
        max_workers = min(self.MAX_WORKERS, total)
        with ThreadPoolExecutor(max_workers=max_workers) as pool:
            future_map: dict = {}
            for task in self.tasks:
                if self.stop_event.is_set():
                    canceled = True
                    break
                fut = pool.submit(self._process_task, task)
                future_map[fut] = task
            pending = set(future_map)
            while pending:
                if self.stop_event.is_set():
                    canceled = True
                    for fut in list(pending):
                        fut.cancel()
                ready = [fut for fut in pending if fut.done()]
                if not ready:
                    time.sleep(0.04)
                    continue
                for fut in ready:
                    pending.discard(fut)
                    task = future_map[fut]
                    try:
                        status, size, exc = fut.result()
                    except CancelledError:
                        canceled = True
                        continue
                    except Exception as exc:
                        if isinstance(exc, RuntimeError) and str(exc) == "已取消":
                            canceled = True
                            continue
                        status, size, exc = "failed", 0, exc
                    if status == "canceled":
                        canceled = True
                        continue
                    if status == "skipped":
                        skipped.append(task.dest)
                        if task.add_to_queue:
                            added.append(task.dest)
                        completed += 1
                        self.app.post((
                            "material_log", f"跳过已存在：{task.dest}",
                        ))
                        self.app.post((
                            "material_progress", self.dialog, completed, total,
                            f"跳过已存在 {completed}/{total}：{task.label}",
                        ))
                    elif status == "downloaded":
                        downloaded.append(task.dest)
                        if task.add_to_queue:
                            added.append(task.dest)
                        completed += 1
                        self.app.post((
                            "material_log",
                            f"已下载：{task.dest}（{human_size(size)}）",
                        ))
                        self.app.post((
                            "material_progress", self.dialog, completed, total,
                            f"已完成 {completed}/{total}：{task.label}",
                        ))
                    else:
                        completed += 1
                        if (task.optional and isinstance(exc, urllib.error.HTTPError)
                                and exc.code == 404):
                            self.app.post((
                                "material_log",
                                f"跳过（官方无此文件）：{task.label}",
                            ))
                            self.app.post((
                                "material_progress", self.dialog, completed, total,
                                f"跳过 {completed}/{total}：{task.label}",
                            ))
                        else:
                            failures.append(task.label)
                            failed_tasks.append(task)
                            self.app.post((
                                "material_log", f"下载失败：{task.label}：{exc}",
                            ))
                            self.app.post((
                                "material_progress", self.dialog, completed, total,
                                f"失败 {completed}/{total}：{task.label}",
                            ))
        if self.stop_event.is_set():
            canceled = True
        self.app.post((
            "material_done", self.dialog, True, canceled,
            downloaded, added, failures, total, skipped, failed_tasks,
        ))


# ---------------------------------------------------------------------------
# 配置
# ---------------------------------------------------------------------------

class Config:
    DEFAULTS = {
        "download_dir": "",
        "ffdec": "",
        "magick": "",
        "ffmpeg": "",
        "animate": "",
        "output_dir": str(EXPORT_DIR),
        "output_mode": "source",
        "source_subdir": "导出",
        "cache_dir": str(CACHE_DIR),
        "target_size": 4096,
        "trim": True,
        "crop_mode": "raw",
        "last_dir": str(Path.home()),
        "window_geometry": "",
        "paned_sashes": [],
        "log_collapsed": False,
        "window_topmost": False,
        "compact_mode": False,
        "last_queue": [],
        "download_options": {},
        "auto_extract_after_download": True,
        "search_history": {},
        "recent_downloads": [],
        "export_name_template": "",
        "export_after": "none",
        "cache_max_mb": CACHE_AUTO_MAX_MB,
        "cache_max_age_days": CACHE_AUTO_MAX_AGE_DAYS,
    }

    def __init__(self):
        self.data = dict(self.DEFAULTS)
        self.load()

    def load(self) -> None:
        if CONFIG_PATH.exists():
            try:
                loaded = json.loads(CONFIG_PATH.read_text(encoding="utf-8"))
                if isinstance(loaded, dict):
                    self.data.update(loaded)
            except Exception:
                pass

        for key in ("ffdec", "magick", "ffmpeg", "animate"):
            path = self.data.get(key) or ""
            if path and not Path(path).is_file():
                self.data[key] = ""
        if not self.data.get("ffdec"):
            self.data["ffdec"] = detect_ffdec()
        if not self.data.get("magick"):
            self.data["magick"] = detect_magick()
        if not self.data.get("animate"):
            self.data["animate"] = detect_animate()
        if not self.data.get("ffmpeg"):
            self.data["ffmpeg"] = detect_ffmpeg()

        for key, fallback in (("output_dir", EXPORT_DIR), ("cache_dir", CACHE_DIR)):
            value = Path(str(self.data.get(key) or fallback))
            if not value.is_absolute():
                value = BASE_DIR / value
            self.data[key] = str(value)

        try:
            self.data["target_size"] = int(self.data.get("target_size", 4096))
        except Exception:
            self.data["target_size"] = 4096
        self.data["trim"] = bool(self.data.get("trim", True))
        mode = str(self.data.get("output_mode", "source")).lower()
        self.data["output_mode"] = mode if mode in ("source", "custom") else "source"
        subdir = str(self.data.get("source_subdir", "导出")).strip() or "导出"
        self.data["source_subdir"] = subdir
        last = Path(str(self.data.get("last_dir") or Path.home()))
        self.data["last_dir"] = str(last if last.exists() else Path.home())
        dl_dir = str(self.data.get("download_dir") or "").strip()
        if not dl_dir:
            dl_dir = default_material_dir()
        dl_path = Path(dl_dir)
        if not dl_path.is_absolute():
            dl_path = BASE_DIR / dl_path
        self.data["download_dir"] = str(dl_path)

        for key, fallback in (
            ("cache_max_mb", CACHE_AUTO_MAX_MB),
            ("cache_max_age_days", CACHE_AUTO_MAX_AGE_DAYS),
        ):
            try:
                self.data[key] = max(0, int(self.data.get(key, fallback)))
            except Exception:
                self.data[key] = fallback

    def save(self) -> None:
        try:
            CONFIG_PATH.write_text(
                json.dumps(self.data, ensure_ascii=False, indent=2),
                encoding="utf-8",
            )
        except Exception:
            pass

    def get(self, key: str, default=None):
        return self.data.get(key, self.DEFAULTS.get(key, default))

    def set(self, key: str, value) -> None:
        self.data[key] = value


# ---------------------------------------------------------------------------
# FFDec / ImageMagick 封装
# ---------------------------------------------------------------------------

class Toolchain:
    # SVG 探测结果缓存：键为 (类别, 路径, mtime_ns, size)。
    # 预览、导出、播放构建会对同一帧反复探测尺寸/包围盒，每次探测都是一次
    # ImageMagick 子进程；这里按文件签名记忆化，文件被重写后自动失效。
    _probe_lock = threading.Lock()
    _probe_cache: dict = {}

    def __init__(self, cfg: Config):
        self.ffdec = cfg.get("ffdec", "") or ""
        self.magick = cfg.get("magick", "") or ""
        Toolchain._static_magick = self.magick
        self.ffmpeg = cfg.get("ffmpeg", "") or ""
        self.current_proc: subprocess.Popen | None = None
        self._proc_lock = threading.Lock()

    @property
    def ffdec_ok(self) -> bool:
        return bool(self.ffdec and Path(self.ffdec).is_file())

    @property
    def magick_ok(self) -> bool:
        return bool(self.magick and Path(self.magick).is_file())

    @property
    def ffmpeg_ok(self) -> bool:
        return bool(self.ffmpeg and Path(self.ffmpeg).is_file())

    @property
    def ready(self) -> bool:
        return self.ffdec_ok and self.magick_ok

    # -- 进程 ---------------------------------------------------------

    def _kill_proc(self, proc: subprocess.Popen) -> None:
        try:
            if os.name == "nt":
                subprocess.run(
                    ["taskkill", "/PID", str(proc.pid), "/T", "/F"],
                    capture_output=True,
                    creationflags=creation_flags(),
                    timeout=10,
                )
            else:
                proc.terminate()
        except Exception:
            try:
                proc.kill()
            except Exception:
                pass

    def terminate_current(self) -> None:
        with self._proc_lock:
            proc = self.current_proc
        if proc is not None:
            self._kill_proc(proc)

    def run_command(self, cmd: list[str], on_line=None, cancel: threading.Event | None = None,
                    timeout: float | None = None) -> tuple[int, list[str]]:
        """运行命令并实时回调输出行；支持取消。返回 (returncode, 最后若干行)。"""
        lines: list[str] = []
        if cancel is not None and cancel.is_set():
            return -999, ["已取消"]

        try:
            proc = subprocess.Popen(
                cmd,
                stdout=subprocess.PIPE,
                stderr=subprocess.STDOUT,
                text=True,
                encoding="utf-8",
                errors="replace",
                bufsize=1,
                creationflags=creation_flags(),
            )
        except Exception as exc:
            return -1, [f"无法启动进程：{exc}"]

        with self._proc_lock:
            self.current_proc = proc

        line_queue: queue.Queue = queue.Queue()

        def _reader():
            try:
                assert proc.stdout is not None
                for raw in proc.stdout:
                    line_queue.put(raw)
            except Exception:
                pass
            finally:
                line_queue.put(None)

        reader = threading.Thread(target=_reader, daemon=True)
        reader.start()

        started = time.time()
        cancelled = False
        while True:
            if cancel is not None and cancel.is_set():
                cancelled = True
                self._kill_proc(proc)
                break
            if timeout is not None and time.time() - started > timeout:
                self._kill_proc(proc)
                lines.append("命令超时，已终止")
                break
            try:
                raw = line_queue.get(timeout=0.2)
            except queue.Empty:
                if proc.poll() is not None:
                    break
                continue
            if raw is None:
                break
            clean = strip_ansi(raw)
            if clean:
                lines.append(clean)
                if len(lines) > 200:
                    lines = lines[-200:]
                if on_line is not None:
                    try:
                        on_line(clean)
                    except Exception:
                        pass

        try:
            proc.wait(timeout=5)
        except Exception:
            pass
        with self._proc_lock:
            self.current_proc = None

        if cancelled:
            return -999, lines[-40:]
        code = proc.returncode if proc.returncode is not None else -1
        return code, lines[-40:]

    def run_capture(self, cmd: list[str], timeout: float = 60) -> tuple[int, str, str]:
        try:
            proc = subprocess.run(
                cmd,
                capture_output=True,
                text=True,
                encoding="utf-8",
                errors="replace",
                timeout=timeout,
                creationflags=creation_flags(),
            )
            return proc.returncode, proc.stdout.strip(), proc.stderr.strip()
        except Exception as exc:
            return -1, "", str(exc)

    # -- 版本 ---------------------------------------------------------

    def probe_ffdec(self) -> str:
        if not self.ffdec_ok:
            return "未找到 ffdec-cli.exe"
        code, out, err = self.run_capture([self.ffdec, "-help"], timeout=30)
        for line in out.splitlines():
            clean = strip_ansi(line)
            if "JPEXS" in clean:
                return clean
        return strip_ansi((out or err).splitlines()[0] if (out or err) else "未知版本")

    def ffdec_version(self) -> tuple[int, ...]:
        """返回 (主, 次, 修订)；解析失败返回 ()。"""
        text = self.probe_ffdec()
        match = re.search(r"v?(\d+)\.(\d+)(?:\.(\d+))?", text)
        if not match:
            return ()
        return tuple(int(g) for g in match.groups() if g is not None)

    def probe_magick(self) -> str:
        if not self.magick_ok:
            return "未找到 magick.exe"
        code, out, err = self.run_capture([self.magick, "-version"], timeout=20)
        first = strip_ansi(out.splitlines()[0]) if out else strip_ansi(err.splitlines()[0] if err else "未知版本")
        return first

    def probe_ffmpeg(self) -> str:
        if not self.ffmpeg_ok:
            return "未找到 ffmpeg.exe"
        code, out, err = self.run_capture(
            [self.ffmpeg, "-hide_banner", "-version"], timeout=20
        )
        first = strip_ansi(out.splitlines()[0]) if out else strip_ansi(
            err.splitlines()[0] if err else "未知版本"
        )
        return first

    # -- 视频 ---------------------------------------------------------

    def encode_mov(self, frames: list[Path], out_mov: Path, fps: float,
                   codec: str = "prores4444", size: tuple[int, int] | None = None,
                   cancel: threading.Event | None = None,
                   on_line=None, bits_per_mb: int = 4000) -> tuple[bool, str]:
        """用 ffmpeg 把 PNG 序列编码成带 alpha 的 MOV。

        codec: prores4444（画质好、体积大）或 qtrle（无损 RLE、体积更大但兼容性强）
        """
        if not self.ffmpeg_ok:
            return False, "未配置 ffmpeg"
        frames = [Path(p) for p in frames if Path(p).is_file()]
        if not frames:
            return False, "没有可用帧"

        out_mov = Path(out_mov)
        out_mov.parent.mkdir(parents=True, exist_ok=True)
        work = out_mov.parent / f".frames_{out_mov.stem}"
        shutil.rmtree(work, ignore_errors=True)
        work.mkdir(parents=True, exist_ok=True)

        try:
            for index, src in enumerate(frames):
                target = work / f"f{index:05d}.png"
                try:
                    shutil.copy2(src, target)
                except OSError as exc:
                    return False, f"复制帧失败：{exc}"

            fps_value = max(1.0, min(60.0, float(fps or 24)))
            cmd = [
                self.ffmpeg, "-hide_banner", "-y",
                "-framerate", f"{fps_value:.4f}",
                "-i", str(work / "f%05d.png"),
            ]
            # RGB → YUV 转换使用精确舍入和 BT.709 矩阵，避免 MOV 颜色发灰/偏暗
            vf = None
            if codec == "qtrle":
                if size and size[0] > 0 and size[1] > 0:
                    vf = f"scale={size[0]}:{size[1]}:flags=lanczos"
            else:
                if size and size[0] > 0 and size[1] > 0:
                    vf = (
                        f"scale={size[0]}:{size[1]}:flags=lanczos:"
                        "out_color_matrix=bt709:out_range=tv"
                    )
                else:
                    vf = "scale=out_color_matrix=bt709:out_range=tv"
            if vf:
                cmd += ["-vf", vf]
            if codec != "qtrle":
                cmd += ["-sws_flags", "accurate_rnd+full_chroma_int"]
            if codec == "qtrle":
                cmd += ["-c:v", "qtrle", "-pix_fmt", "argb",
                        "-colorspace", "bt709", "-color_primaries", "bt709",
                        "-color_trc", "bt709"]
            elif codec == "h264":
                cmd += ["-c:v", "libx264", "-pix_fmt", "yuv420p",
                        "-crf", "12", "-preset", "slow", "-tune", "animation",
                        "-colorspace", "bt709", "-color_primaries", "bt709",
                        "-color_trc", "bt709", "-color_range", "tv"]
            else:
                cmd += ["-c:v", "prores_ks", "-profile:v", "4444",
                        "-pix_fmt", "yuva444p10le", "-vendor", "apl0",
                        "-alpha_bits", "16",
                        "-bits_per_mb", str(max(800, int(bits_per_mb))),
                        "-colorspace", "bt709", "-color_primaries", "bt709",
                        "-color_trc", "bt709"]
            cmd += ["-an", "-movflags", "+faststart", str(out_mov)]

            code, lines = self.run_command(
                cmd,
                on_line=lambda line: on_line(line) if on_line else None,
                cancel=cancel,
                timeout=1800,
            )
            if code == -999:
                return False, "已取消"
            if code != 0 or not out_mov.is_file() or out_mov.stat().st_size == 0:
                detail = "\n".join(lines[-6:])
                return False, "ffmpeg 编码失败：" + detail
            return True, str(out_mov)
        finally:
            shutil.rmtree(work, ignore_errors=True)

    # -- 解包 ---------------------------------------------------------

    def export_svg(self, swf: Path, out_dir: Path, on_line=None,
                   cancel: threading.Event | None = None,
                   select_id: int | None = None) -> tuple[bool, str]:
        if not self.ffdec_ok:
            return False, "未配置 FFDec（ffdec-cli.exe）"

        out_dir = Path(out_dir)
        out_dir.mkdir(parents=True, exist_ok=True)
        for child in out_dir.iterdir():
            try:
                if child.is_dir():
                    shutil.rmtree(child)
                else:
                    child.unlink()
            except OSError:
                pass

        cmd = [self.ffdec, "-config", "export.zoom=1"]
        if select_id is not None:
            cmd += ["-selectid", str(select_id)]
        cmd += [
            "-format", "sprite:svg",
            "-export", "sprite",
            str(out_dir),
            str(swf),
        ]
        code, lines = self.run_command(cmd, on_line=on_line, cancel=cancel)

        if code == -999:
            return False, "已取消"
        if code != 0:
            return False, "FFDec 退出码 %s\n%s" % (code, "\n".join(lines[-12:]))

        has_sprite = any(
            child.is_dir() and child.name.startswith("DefineSprite_")
            for child in out_dir.iterdir()
        )
        if not has_sprite:
            return False, "没有生成任何 DefineSprite 目录\n" + "\n".join(lines[-12:])
        return True, "OK"

    def export_fla(self, swf: Path, out_dir: Path, on_line=None,
                   cancel: threading.Event | None = None) -> tuple[bool, str]:
        if not self.ffdec_ok:
            return False, "未配置 FFDec（ffdec-cli.exe）"
        out_dir = Path(out_dir)
        out_dir.mkdir(parents=True, exist_ok=True)

        cmd = [
            self.ffdec,
            "-config", "export.zoom=1,openFolderAfterFlaExport=false",
            "-format", "fla:cc",
            "-export", "fla",
            str(out_dir),
            str(swf),
        ]
        code, lines = self.run_command(cmd, on_line=on_line, cancel=cancel)
        if code == -999:
            return False, "已取消"
        if code != 0:
            return False, "FFDec 退出码 %s\n%s" % (code, "\n".join(lines[-12:]))

        fla_files = list(out_dir.glob("*.fla"))
        if not fla_files:
            return False, "没有生成 .fla 文件\n" + "\n".join(lines[-12:])
        return True, str(fla_files[0])

    def trim_swf_for_sprite(self, swf: Path, sprite_id: int, work_dir: Path,
                            on_line=None, cancel: threading.Event | None = None
                            ) -> tuple[bool, Path | None, int, str]:
        """裁剪 SWF，只保留选中 Sprite 及其依赖闭包。

        FFDec 的 FLA 导出只包含主场景可达的符号，选中动画的依赖经常不在其中，
        导致 FLA 打开时报错。先裁剪 SWF，让选中动画成为可达符号树。
        返回 (ok, 裁剪后SWF, 闭包大小, 错误信息)。
        """
        work_dir = Path(work_dir)
        work_dir.mkdir(parents=True, exist_ok=True)
        xml_path = work_dir / "dump.xml"
        trimmed = work_dir / "trim.swf"

        if on_line:
            on_line("读取 SWF 结构，计算动画依赖…")
        code, lines = self.run_command(
            [self.ffdec, "-swf2xml", str(swf), str(xml_path)],
            on_line=on_line, cancel=cancel, timeout=600,
        )
        if cancel is not None and cancel.is_set():
            return False, None, 0, "已取消"
        if code != 0 or not xml_path.is_file():
            return False, None, 0, "swf2xml 失败：" + "\n".join(lines[-8:])

        try:
            closure, all_sprites = compute_sprite_closure(xml_path, sprite_id)
        except Exception as exc:
            return False, None, 0, f"解析 SWF 结构失败：{exc}"
        finally:
            try:
                xml_path.unlink()
            except OSError:
                pass

        if not closure:
            return False, None, 0, f"找不到 Sprite {sprite_id} 的依赖信息"

        removed = sorted(all_sprites - closure)
        if not removed:
            return False, None, len(closure), "没有可裁剪的无关 Sprite"

        if on_line:
            on_line(f"保留 {len(closure)} 个相关 Sprite，移除 {len(removed)} 个无关 Sprite…")
        cmd = [self.ffdec, "-removeCharacter", str(swf), str(trimmed)]
        cmd.extend(str(x) for x in removed)
        code, lines = self.run_command(cmd, on_line=on_line, cancel=cancel, timeout=600)
        if cancel is not None and cancel.is_set():
            return False, None, len(closure), "已取消"
        if code != 0 or not trimmed.is_file():
            return False, None, len(closure), "裁剪 SWF 失败：" + "\n".join(lines[-8:])
        return True, trimmed, len(closure), ""

    # -- 尺寸 / 渲染 --------------------------------------------------

    @staticmethod
    def _probe_key(kind: str, svg: Path) -> tuple | None:
        try:
            st = Path(svg).stat()
        except OSError:
            return None
        return (kind, str(Path(svg)), st.st_mtime_ns, st.st_size)

    @classmethod
    def _probe_get(cls, key: tuple | None):
        if key is None:
            return None
        with cls._probe_lock:
            return cls._probe_cache.get(key)

    @classmethod
    def _probe_put(cls, key: tuple | None, value) -> None:
        if key is None or value is None:
            return
        with cls._probe_lock:
            if len(cls._probe_cache) >= 2048:
                cls._probe_cache.clear()
            cls._probe_cache[key] = value

    @classmethod
    def clear_probe_cache(cls) -> None:
        with cls._probe_lock:
            cls._probe_cache.clear()

    @staticmethod
    def _svg_canvas_size(svg: Path) -> tuple[int, int]:
        svg = Path(svg)
        key = Toolchain._probe_key("canvas", svg)
        cached = Toolchain._probe_get(key)
        if cached is not None:
            return cached
        size = (1, 1)
        try:
            head = svg.read_text(encoding="utf-8", errors="ignore")[:4096]
            wm = re.search(r'width="([0-9.]+)(?:px)?"', head)
            hm = re.search(r'height="([0-9.]+)(?:px)?"', head)
            if wm and hm:
                width = max(1, int(round(float(wm.group(1)))))
                height = max(1, int(round(float(hm.group(1)))))
                size = (width, height)
        except Exception:
            pass
        Toolchain._probe_put(key, size)
        return size

    @staticmethod
    def _svg_image_source(svg: Path) -> Path | None:
        """Return the embedded PNG for a one-image SVG wrapper, if any."""
        svg = Path(svg)
        key = Toolchain._probe_key("source", svg)
        with Toolchain._probe_lock:
            if key is not None and key in Toolchain._probe_cache:
                cached = Toolchain._probe_cache[key]
                # 缓存命中时确认内嵌位图仍在，被清理后重新解析
                if cached is None or Path(cached).is_file():
                    return cached
        source: Path | None = None
        try:
            text = svg.read_text(encoding="utf-8", errors="ignore")
            match = re.search(r'xlink:href="([^"]+\.png)"', text, re.I)
            if match:
                href = unquote(match.group(1))
                if href.startswith("file:"):
                    candidate = Path(href[5:].lstrip("/"))
                else:
                    candidate = Path(svg).parent / href
                candidate = candidate.resolve()
                if candidate.is_file():
                    source = candidate
        except Exception:
            source = None
        # None 也缓存：矢量 SVG 没有内嵌位图是常态，不必每次重新读全文
        Toolchain._probe_put(key, source)
        return source

    @staticmethod
    def _raster_resize(src: Path, dst: Path, max_px: int,
                       alpha_floor: bool = False) -> bool:
        if not src.is_file() or max_px <= 0:
            return False
        try:
            # PNG 直接读文件头取尺寸，省掉每帧一次 magick identify 子进程
            w, h = _png_dimensions(src)
            if w <= 1 and h <= 1:
                code, out, err = Toolchain._static_run_capture([
                    Toolchain._static_magick, "identify", "-format", "%w %h",
                    str(src),
                ])
                nums = re.findall(r"\d+", out or "")
                if code != 0 or len(nums) < 2:
                    return False
                w, h = int(nums[0]), int(nums[1])
            scale = min(1.0, max_px / max(w, h))
        except Exception:
            return False
        try:
            if scale >= 0.999 and not alpha_floor:
                shutil.copy2(src, dst)
                return True
            nw, nh = max(1, int(round(w * scale))), max(1, int(round(h * scale)))
            resize = ["-filter", "Lanczos", "-resize", f"{nw}x{nh}!"] if scale < 0.999 else []
            floor = PLAYBACK_ALPHA_FLOOR if alpha_floor else []
            code, _out, _err = Toolchain._static_run_capture([
                Toolchain._static_magick, str(src), *resize, *floor,
                "-depth", "8", str(dst),
            ])
            return code == 0 and dst.is_file()
        except Exception:
            return False

    @staticmethod
    def _static_run_capture(cmd: list[str]) -> tuple[int, str, str]:
        try:
            proc = subprocess.run(
                cmd, capture_output=True, text=True, encoding="utf-8",
                errors="replace", timeout=600, creationflags=CREATE_NO_WINDOW,
            )
            return proc.returncode, proc.stdout or "", proc.stderr or ""
        except Exception as exc:
            return -1, "", str(exc)

    def native_size(self, svg: Path, trim: bool = True) -> tuple[int, int]:
        svg = Path(svg)
        raster = self._svg_image_source(svg)
        if raster is not None:
            return _png_dimensions(raster)
        if not self.magick_ok:
            return (1, 1)
        if trim:
            # 与 native_bbox 共用缓存；二者都是同一次 -trim 的结果，
            # 预览刚算过包围盒时这里直接命中，不再额外起 magick。
            box = self.native_bbox(svg)
            if box is not None:
                return (max(1, int(round(box[2]))), max(1, int(round(box[3]))))
        key = self._probe_key("size_trim" if trim else "size_canvas", svg)
        cached = self._probe_get(key)
        if cached is not None:
            return cached
        cmd = [self.magick, "-background", "none", str(svg)]
        if trim:
            cmd += ["-trim", "+repage"]
        cmd += ["-format", "%w %h", "info:"]
        code, out, err = self.run_capture(cmd, timeout=90)
        if code == 0 and out:
            numbers = re.findall(r"\d+", out)
            if len(numbers) >= 2:
                size = (max(1, int(numbers[0])), max(1, int(numbers[1])))
                self._probe_put(key, size)
                return size
        return self._svg_canvas_size(svg)

    def native_bbox(self, svg: Path) -> tuple[float, float, float, float] | None:
        """96dpi 下画面内容的包围盒（x,y,w,h），包含滤镜范围。"""
        svg = Path(svg)
        raster = self._svg_image_source(svg)
        if raster is not None:
            w, h = _png_dimensions(raster)
            if w > 1 and h > 1:
                return 0.0, 0.0, float(w), float(h)
        if not self.magick_ok:
            return None
        key = self._probe_key("bbox", svg)
        cached = self._probe_get(key)
        if cached is not None:
            return cached
        code, out, err = self.run_capture([
            self.magick, "-background", "none", str(svg),
            "-trim", "-format", "%w %h %X %Y", "info:",
        ], timeout=90)
        if code != 0 or not out:
            return None
        match = re.search(r"([0-9.]+)\s+([0-9.]+)\s+([+-]?[0-9.]+)\s+([+-]?[0-9.]+)", out)
        if not match:
            return None
        w, h, x, y = (float(v) for v in match.groups())
        if w <= 0 or h <= 0:
            return None
        box = (x, y, w, h)
        self._probe_put(key, box)
        return box

    def render_box(self, svg: Path, out_png: Path,
                   box: tuple[float, float, float, float], target: int,
                   trim: bool = False, alpha_floor: bool = False) -> tuple[bool, str]:
        """用 SVG viewBox 精确渲染指定区域，避免“先栅格化再放大”导致模糊。"""
        if not self.magick_ok:
            return False, "未配置 ImageMagick（magick.exe）"
        x, y, w, h = box
        if w <= 0 or h <= 0:
            return False, "渲染区域无效"
        out_png = Path(out_png)
        out_png.parent.mkdir(parents=True, exist_ok=True)
        target = max(MIN_TARGET, min(MAX_TARGET, int(target)))
        raster = self._svg_image_source(Path(svg))
        if raster is not None:
            if self._raster_resize(raster, out_png, target, alpha_floor=alpha_floor):
                return True, "OK"
            return False, "栅格帧缩放失败"

        density = 96.0 * target / max(w, h)

        try:
            text = svg.read_text(encoding="utf-8", errors="ignore")
            temp_dir = svg.parent if os.access(svg.parent, os.W_OK) else out_png.parent
            text = rebase_svg_text(text, svg.parent, temp_dir)
            svg_start = text.find("<svg")
            if svg_start < 0:
                return False, "SVG 根标签无效"
            end = text.find(">", svg_start)
            if end <= svg_start:
                return False, "SVG 根标签无效"
            prefix = text[:svg_start]
            root = text[svg_start:end]
            tail = text[end + 1:]
            root = re.sub(r'width="[^"]*"', f'width="{w:.4f}px"', root, count=1)
            root = re.sub(r'height="[^"]*"', f'height="{h:.4f}px"', root, count=1)
            root = re.sub(r'viewBox="[^"]*"', "", root)
            root = root.rstrip() + f' viewBox="{x:.4f} {y:.4f} {w:.4f} {h:.4f}"'
            payload = (prefix + root + ">" + tail).encode("utf-8")
            fd, tmp_name = tempfile.mkstemp(prefix=".roco_box_", suffix=".svg", dir=str(temp_dir))
            os.close(fd)
            tmp = Path(tmp_name)
            tmp.write_bytes(payload)
        except Exception as exc:
            return False, str(exc)

        try:
            cmd = [
                self.magick, "-background", "none",
                "-density", f"{density:.4f}",
                str(tmp),
                "-resize", f"{target}x{target}",
                *(PLAYBACK_ALPHA_FLOOR if alpha_floor else []),
                "-depth", "8", str(out_png),
            ]
            code, out, err = self.run_capture(cmd, timeout=600)
            if code != 0 or not out_png.exists() or out_png.stat().st_size == 0:
                return False, (err or out or "渲染失败").splitlines()[0][:300]
            return True, "OK"
        finally:
            try:
                tmp.unlink()
            except OSError:
                pass

    def render_preview(self, svg: Path, out_png: Path, max_px: int = 480) -> tuple[bool, str]:
        raster = self._svg_image_source(Path(svg))
        if raster is not None and self._raster_resize(raster, Path(out_png), max_px):
            return True, "OK"
        if not self.magick_ok:
            return False, "未配置 ImageMagick（magick.exe）"
        box = self.native_bbox(svg)
        if box is None:
            cw, ch = self._svg_canvas_size(svg)
            box = (0.0, 0.0, float(cw), float(ch))
        return self.render_box(svg, out_png, box, max_px)

    def make_onion_png(self, src: Path, out_png: Path,
                       opacity: float = 0.35,
                       size: tuple[int, int] | None = None) -> tuple[bool, str]:
        """把播放帧做成半透明蓝色残影，用于洋葱皮对比。"""
        if not self.magick_ok:
            return False, "未配置 ImageMagick（magick.exe）"
        out_png = Path(out_png)
        out_png.parent.mkdir(parents=True, exist_ok=True)
        # 先写线程独享的临时文件再原子替换：洋葱皮预取与当前帧构建可能
        # 同时生成同一张残影，读取方不会看到写了一半的 PNG。
        tmp_png = out_png.with_name(
            f"{out_png.stem}.{threading.get_ident()}.tmp.png"
        )
        cmd = [
            self.magick, "-background", "none", str(src),
            "-channel", "A", "-evaluate", "multiply", f"{opacity:.3f}", "+channel",
            "-fill", "#6fb7ff", "-colorize", "22%",
        ]
        if size is not None and size[0] > 0 and size[1] > 0:
            # 残影要和当前主预览位图同尺寸，才能在 1:1 显示时完全对齐
            cmd += ["-filter", "Lanczos", "-resize", f"{int(size[0])}x{int(size[1])}!"]
        cmd += ["-depth", "8", str(tmp_png)]
        code, out, err = self.run_capture(cmd, timeout=60)
        if code != 0 or not tmp_png.is_file() or tmp_png.stat().st_size == 0:
            try:
                tmp_png.unlink()
            except OSError:
                pass
            return False, (err or out or "洋葱皮渲染失败").splitlines()[0][:300]
        try:
            os.replace(tmp_png, out_png)
        except OSError as exc:
            try:
                tmp_png.unlink()
            except OSError:
                pass
            return False, f"洋葱皮写入失败：{exc}"
        return True, "OK"

    def trim_bbox(self, svg: Path, work_px: int = 200) -> tuple[int, int, int, int] | None:
        """在低分辨率下取得画面内容包围盒（返回 宽,高,x,y，单位是渲染像素）。"""
        svg = Path(svg)
        raster = self._svg_image_source(svg)
        if raster is not None:
            w, h = _png_dimensions(raster)
            if w > 1 and h > 1:
                scale = min(1.0, work_px / max(w, h))
                return (max(1, int(round(w * scale))),
                        max(1, int(round(h * scale))), 0, 0)
        if not self.magick_ok:
            return None
        key = self._probe_key(f"trim{int(work_px)}", svg)
        cached = self._probe_get(key)
        if cached is not None:
            return cached
        cmd = [
            self.magick,
            "-background", "none",
            str(svg),
            "-resize", f"{work_px}x{work_px}",
            "-trim",
            "-format", "%w %h %X %Y",
            "info:",
        ]
        code, out, err = self.run_capture(cmd, timeout=60)
        if code != 0 or not out:
            return None
        match = re.search(r"(\d+)\s+(\d+)\s+([+-]?\d+)\s+([+-]?\d+)", out)
        if not match:
            return None
        box = (int(match.group(1)), int(match.group(2)),
               int(match.group(3)), int(match.group(4)))
        self._probe_put(key, box)
        return box

    def render_playback_frame(self, svg: Path, out_png: Path, percent: float,
                              crop_w: int, crop_h: int, crop_x: int, crop_y: int,
                              alpha_floor: bool = False) -> tuple[bool, str]:
        """按固定裁剪窗口渲染播放帧，保证所有帧尺寸/位置一致。"""
        if not self.magick_ok:
            return False, "未配置 ImageMagick（magick.exe）"
        scale = max(0.0001, percent / 100.0)
        bbox = (
            crop_x / scale,
            crop_y / scale,
            crop_w / scale,
            crop_h / scale,
        )
        return self.render_box(svg, out_png, bbox, max(crop_w, crop_h),
                                alpha_floor=alpha_floor)

    def render_export(self, svg: Path, out_png: Path, target: int,
                      trim: bool = True) -> tuple[bool, tuple[int, int], str]:
        if not self.magick_ok:
            return False, (0, 0), "未配置 ImageMagick（magick.exe）"

        target = max(MIN_TARGET, min(MAX_TARGET, int(target)))
        if trim:
            box = self.native_bbox(svg)
            if box is None:
                cw, ch = self._svg_canvas_size(svg)
                box = (0.0, 0.0, float(cw), float(ch))
        else:
            cw, ch = self._svg_canvas_size(svg)
            box = (0.0, 0.0, float(cw), float(ch))

        out_png = Path(out_png)
        ok, msg = self.render_box(svg, out_png, box, target, trim=trim)
        if not ok:
            return False, (0, 0), msg

        # 输出一定是 PNG：直接读文件头，省掉一次 magick identify 子进程
        width, height = _png_dimensions(out_png)
        if width <= 1 and height <= 1:
            code2, dims, err2 = self.run_capture(
                [self.magick, "identify", "-format", "%wx%h", str(out_png)],
                timeout=30,
            )
            width = height = 0
            if code2 == 0:
                match = re.match(r"(\d+)x(\d+)", dims)
                if match:
                    width, height = int(match.group(1)), int(match.group(2))
        return True, (width, height), "OK"


# ---------------------------------------------------------------------------
# 缓存 / 动画模型
# ---------------------------------------------------------------------------

def cache_dir_for(swf: Path, cache_root: Path) -> Path:
    stat = swf.stat()
    tag = "|xfl3" if is_fla_path(Path(swf)) else ""
    digest = hashlib.md5(
        f"{stat.st_size}:{stat.st_mtime_ns}{tag}".encode("utf-8")
    ).hexdigest()[:8]
    return Path(cache_root) / f"{safe_name(swf.stem, 40)}_{digest}"


# 动画类名 -> 中文显示名。FFDec 的类名通常是 D_fla.attack_58 这种形式，
# 去掉前缀和末尾编号后按关键词映射。
ANIMATION_CN_RULES: list[tuple[tuple[str, ...], str]] = [
    (("magicstart",), "魔法起手"),
    (("magicfocus",), "魔法蓄力"),
    (("magicend",), "魔法结束"),
    (("underattack",), "受击"),
    (("beatdown",), "击倒"),
    (("appear",), "出场"),
    (("dead", "die", "death"), "死亡"),
    (("miss",), "闪避"),
    (("attack",), "攻击"),
    (("bts",), "回到待机"),
    (("stb", "standby", "stand"), "待机"),
    (("spirit",), "待机（主）"),
    (("timeline",), "时间轴"),
    (("idle",), "待机"),
    (("walk",), "行走"),
    (("run",), "奔跑"),
    (("jump",), "跳跃"),
    (("turn",), "转身"),
    (("hit",), "打击"),
    (("defend",), "防御"),
    (("skill",), "技能"),
    (("charge",), "蓄力"),
    (("cast",), "施法"),
    (("shoot",), "射击"),
    (("slash",), "斩击"),
    (("injured",), "受伤"),
    (("stun",), "眩晕"),
    (("sleep",), "睡眠"),
    (("angry",), "愤怒"),
    (("happy",), "开心"),
    (("sad",), "悲伤"),
    (("victory", "win"), "胜利"),
    (("defeat", "lose"), "失败"),
    (("summon",), "召唤"),
    (("transform",), "变身"),
    (("revive",), "复活"),
    (("heal",), "治疗"),
    (("buff",), "增益"),
    (("debuff",), "减益"),
    (("show",), "展示"),
    (("hide",), "隐藏"),
    (("move",), "移动"),
    (("start",), "开始"),
    (("end",), "结束"),
    (("loop",), "循环"),
    (("special",), "特殊"),
]

ANIMATION_PINYIN = {
    "待机（主）": "daiji dj",
    "待机": "daiji dj",
    "出场": "chuchang cc",
    "攻击": "gongji gj",
    "受击": "shouji sj",
    "击倒": "jidao jd",
    "闪避": "shanbi sb",
    "魔法起手": "mofaqishou mfqs",
    "魔法蓄力": "mofaxuli mfxl",
    "魔法结束": "mofajieshu mfjs",
    "死亡": "siwang sw",
    "回到待机": "huidaodaiji hddj",
    "时间轴": "shijianzhou sjz",
}


ANIMATION_CN_ORDER: dict[str, int] = {
    "待机（主）": 0,
    "待机": 1,
    "出场": 2,
    "攻击": 3,
    "受击": 4,
    "击倒": 5,
    "闪避": 6,
    "魔法起手": 7,
    "魔法蓄力": 8,
    "魔法结束": 9,
    "死亡": 10,
    "回到待机": 11,
    "时间轴": 12,
    "行走": 13,
    "奔跑": 14,
    "跳跃": 15,
    "转身": 16,
    "打击": 17,
    "防御": 18,
    "技能": 19,
    "蓄力": 20,
    "施法": 21,
    "射击": 22,
    "斩击": 23,
    "受伤": 24,
    "眩晕": 25,
    "睡眠": 26,
}


def cn_animation_name(label: str) -> str:
    """把 D_fla.attack_58 之类的类名映射成「攻击」这样的中文名。"""
    if not label:
        return ""
    base = label.split(".")[-1]
    base = re.sub(r"_\d+$", "", base)
    key = base.lower().replace("_", "")
    for keywords, cn_name in ANIMATION_CN_RULES:
        for keyword in keywords:
            if key == keyword:
                return cn_name
    for keywords, cn_name in ANIMATION_CN_RULES:
        for keyword in keywords:
            if keyword in key:
                return cn_name
    return base


SWF_DUMP_LINE_RE = re.compile(r"^([0-9a-f]+):( +)(\d+)\.\s+(\w+)(.*)$")
SWF_PLACE_RE = re.compile(r"chid:\s*(\d+)")
SWF_LABEL_RE = re.compile(r'name:\s*"([^"]*)"')


def parse_swf_animation_dump(text: str) -> dict:
    """从 ffdec -dumpSWF 的输出里读取各 DefineSprite 的帧标签与状态切换。

    宠物/皮肤战斗 SWF 通常有一个主容器 Sprite，用帧标签（IDLE/ATTACK/APPEAR...）
    在不同子动画之间切换；真正的动画是标签下放置的子 Sprite。这里返回
    容器列表和「子 Sprite → 状态标签」别名映射，供动画列表正确命名并隐藏容器。
    """
    sprites: dict[int, dict] = {}
    cur: int | None = None
    cur_label: str | None = None
    for line in text.splitlines():
        match = SWF_DUMP_LINE_RE.match(line)
        if not match:
            continue
        spaces = len(match.group(2))
        idx_digits = len(match.group(3))
        tag = match.group(4)
        rest = match.group(5)
        # FFDec: top-level tag 的缩进是 (5 - 索引位数) 个空格，嵌套 tag 再多 2 个
        nested = spaces >= (5 - idx_digits) + 2
        if tag == "DefineSprite" and not nested:
            cm = SWF_PLACE_RE.search(rest)
            cur = int(cm.group(1)) if cm else None
            if cur is not None:
                sprites[cur] = {"labels": [], "states": {}}
                cur_label = None
            continue
        if cur is None:
            continue
        if not nested:
            if tag not in (
                "FrameLabel", "PlaceObject2", "PlaceObject3", "PlaceObject",
                "RemoveObject2", "ShowFrame", "DoABC", "DoABC2", "SymbolClass",
            ):
                cur = None
                cur_label = None
            continue
        if tag == "FrameLabel":
            lm = SWF_LABEL_RE.search(rest)
            cur_label = lm.group(1) if lm else ""
            if cur_label and cur_label not in sprites[cur]["labels"]:
                sprites[cur]["labels"].append(cur_label)
        elif tag in ("PlaceObject2", "PlaceObject3", "PlaceObject"):
            pm = SWF_PLACE_RE.search(rest)
            if pm and cur_label:
                sprites[cur]["states"].setdefault(cur_label, int(pm.group(1)))

    containers: list[int] = []
    aliases: dict[str, str] = {}
    for sid, info in sprites.items():
        states = info["states"]
        children = {v for v in states.values() if v != sid}
        if len(states) >= 2 and len(children) >= 2:
            containers.append(sid)
            for label, child in states.items():
                if label and child != sid:
                    aliases.setdefault(str(child), label)
    return {"containers": sorted(containers), "aliases": aliases}


def load_swf_animation_meta(swf: Path, cache_dir: Path) -> dict:
    """读取/生成缓存的 SWF 动画标签映射（按 SWF 大小+mtime 失效）。"""
    empty = {"containers": [], "aliases": {}}
    swf = Path(swf)
    cache_dir = Path(cache_dir)
    if swf.suffix.lower() != ".swf" or not swf.is_file():
        return empty
    meta_path = cache_dir / "anim_labels.json"
    try:
        stat = swf.stat()
        if meta_path.is_file():
            data = json.loads(meta_path.read_text(encoding="utf-8"))
            if (int(data.get("size", -1)) == stat.st_size
                    and int(data.get("mtime_ns", -1)) == stat.st_mtime_ns):
                return {
                    "containers": data.get("containers") or [],
                    "aliases": data.get("aliases") or {},
                }
    except Exception:
        pass
    ffdec = detect_ffdec()
    if not ffdec:
        return empty
    try:
        proc = subprocess.run(
            [ffdec, "-dumpSWF", str(swf)],
            stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            timeout=180, creationflags=creation_flags(),
        )
        text = proc.stdout.decode("utf-8", "replace")
        if not text.strip():
            return empty
        data = parse_swf_animation_dump(text)
        payload = {
            "size": stat.st_size,
            "mtime_ns": stat.st_mtime_ns,
            "containers": data["containers"],
            "aliases": data["aliases"],
        }
        cache_dir.mkdir(parents=True, exist_ok=True)
        meta_path.write_text(
            json.dumps(payload, ensure_ascii=False, indent=1), encoding="utf-8",
        )
        return {"containers": data["containers"], "aliases": data["aliases"]}
    except Exception:
        return empty


@dataclass
class SpriteAnimation:
    sprite_id: int
    label: str
    path: Path
    frames: list[Path]
    priority: int = 0

    @property
    def cn_name(self) -> str:
        if not self.label:
            return ""
        return cn_animation_name(self.label)

    @property
    def display_name(self) -> str:
        if not self.label:
            return f"#{self.sprite_id}"
        return self.cn_name or self.label

    @property
    def file_label(self) -> str:
        base = self.label.split(".")[-1] if self.label else f"sprite{self.sprite_id}"
        return safe_name(base, 50)

    @classmethod
    def scan(cls, svg_root: Path, aliases: dict | None = None,
             skip_ids: set | None = None) -> list["SpriteAnimation"]:
        animations: list[SpriteAnimation] = []
        svg_root = Path(svg_root)
        if not svg_root.is_dir():
            return animations
        aliases = aliases or {}
        skip = {int(x) for x in (skip_ids or set())}
        for child in sorted(svg_root.iterdir(), key=lambda p: p.name.lower()):
            if not child.is_dir():
                continue
            match = SPRITE_DIR_RE.match(child.name)
            if not match:
                continue
            sprite_id = int(match.group(1))
            if sprite_id in skip:
                continue
            folder_label = (match.group(2) or "").strip()
            label = (aliases.get(str(sprite_id)) or aliases.get(sprite_id)
                     or folder_label)
            frames = sorted(
                (p for p in child.iterdir() if p.is_file() and p.suffix.lower() == ".svg"),
                key=frame_sort_key,
            )
            if not frames:
                continue
            priority = -1 if sprite_id == 0 and len(frames) > 1 else 0
            animations.append(cls(sprite_id, str(label), child, frames, priority))
        return animations

    @staticmethod
    def sort_key(anim: "SpriteAnimation"):
        cn = anim.cn_name if anim.label else ""
        order = ANIMATION_CN_ORDER.get(cn, 90 if anim.label else 100)
        return (0 if anim.label else 1, anim.priority, order, cn.lower(), anim.sprite_id)

    @staticmethod
    def default_score(anim: "SpriteAnimation"):
        label = anim.label.lower()
        if "spirit" in label:
            rank = 0
        elif any(k in label for k in ("idle", "standby", "stand", "wait", "normal", "stb")):
            rank = 1
        elif "appear" in label:
            rank = 2
        elif "attack" in label:
            rank = 3
        elif anim.label:
            rank = 4
        else:
            rank = 5
        return (anim.priority, rank, -len(anim.frames), label)


def uniform_crop_cache_path(anim: SpriteAnimation, cache_root: Path,
                            margin: float = 0.08,
                            work_px: int = 200) -> Path:
    stat = anim.path.stat()
    key = hashlib.md5(
        f"v2|{anim.path}|{stat.st_mtime_ns}|{len(anim.frames)}|"
        f"{margin}|{work_px}".encode("utf-8")
    ).hexdigest()[:12]
    return Path(cache_root) / "uniform" / f"{key}.json"


def load_uniform_crop(anim: SpriteAnimation, cache_root: Path,
                      margin: float = 0.08,
                      work_px: int = 200
                      ) -> tuple[int, int, int, int] | None:
    if not anim.frames:
        return None
    try:
        data = json.loads(
            uniform_crop_cache_path(anim, cache_root, margin, work_px)
            .read_text(encoding="utf-8")
        )
        box = data.get("crop")
        if isinstance(box, list) and len(box) == 4:
            bx, by, bw, bh = (int(v) for v in box)
            if bw > 0 and bh > 0:
                return bx, by, bw, bh
    except Exception:
        pass
    return None


def compute_uniform_crop(anim: SpriteAnimation, tool: Toolchain,
                         cache_root: Path, margin: float = 0.08,
                         work_px: int = 200,
                         stop_event: threading.Event | None = None,
                         on_progress=None
                         ) -> tuple[int, int, int, int] | None:
    """计算整段动画所有帧的联合内容包围盒，并加统一边距。"""
    if not anim.frames:
        return None
    cache_path = uniform_crop_cache_path(anim, cache_root, margin, work_px)
    cached = load_uniform_crop(anim, cache_root, margin, work_px)
    if cached is not None:
        return cached
    cache_path.parent.mkdir(parents=True, exist_ok=True)

    canvas_w, canvas_h = Toolchain._svg_canvas_size(anim.frames[0])
    if canvas_w < 2 or canvas_h < 2:
        canvas_w, canvas_h = 960, 560
    if canvas_w >= canvas_h:
        render_w = work_px
        render_h = max(1, int(round(work_px * canvas_h / canvas_w)))
    else:
        render_h = work_px
        render_w = max(1, int(round(work_px * canvas_w / canvas_h)))
    scale_x = canvas_w / render_w
    scale_y = canvas_h / render_h
    stripped_dir = Path(cache_root) / "preview" / "stripped"
    stripped = [make_stripped_svg(f, stripped_dir) for f in anim.frames]
    boxes: list[tuple[float, float, float, float]] = []
    workers = min(6, os.cpu_count() or 2)
    with ThreadPoolExecutor(max_workers=workers) as pool:
        futures = {pool.submit(tool.trim_bbox, svg, work_px): i
                   for i, svg in enumerate(stripped)}
        done = 0
        total = max(1, len(stripped))
        for future in as_completed(futures):
            if stop_event is not None and stop_event.is_set():
                for pending in futures:
                    pending.cancel()
                return None
            done += 1
            if on_progress:
                on_progress(done, total)
            try:
                b = future.result()
            except Exception:
                b = None
            if not b or b[0] <= 2 or b[1] <= 2:
                continue
            boxes.append((
                b[2] * scale_x, b[3] * scale_y,
                (b[2] + b[0]) * scale_x, (b[3] + b[1]) * scale_y,
            ))
    if boxes:
        x1 = min(b[0] for b in boxes)
        y1 = min(b[1] for b in boxes)
        x2 = max(b[2] for b in boxes)
        y2 = max(b[3] for b in boxes)
        m = margin * max(x2 - x1, y2 - y1)
        # 带滤镜的帧已被补过透明边距；把模糊/发光可能延伸的范围也算进裁剪框
        filter_pad = 0.0
        for frame in anim.frames:
            try:
                filter_pad = max(
                    filter_pad,
                    svg_filter_padding(frame.read_text(encoding="utf-8", errors="ignore")),
                )
            except OSError:
                pass
            if filter_pad >= 256.0:
                break
        bx = max(0.0, x1 - m - filter_pad)
        by = max(0.0, y1 - m - filter_pad)
        bx2 = min(float(canvas_w), x2 + m + filter_pad)
        by2 = min(float(canvas_h), y2 + m + filter_pad)
        bw = max(1, int(round(bx2 - bx)))
        bh = max(1, int(round(by2 - by)))
        bx = max(0, min(canvas_w - bw, int(round(bx))))
        by = max(0, min(canvas_h - bh, int(round(by))))
    else:
        bx, by, bw, bh = 0, 0, canvas_w, canvas_h
    try:
        cache_path.write_text(
            json.dumps({
                "source": str(anim.path),
                "crop": [bx, by, bw, bh],
                "margin": margin,
                "width": canvas_w,
                "height": canvas_h,
            }, ensure_ascii=False, indent=2),
            encoding="utf-8",
        )
    except Exception:
        pass
    return bx, by, bw, bh


PLAYBACK_MIN_EDGE = 320
PLAYBACK_MAX_EDGE = 1600
PLAYBACK_PIXEL_BUDGET = 100_000_000
PLAYBACK_FIT_MAX_FRAMES = 600  # 超过这个帧数不做 Lanczos 适配，直接按原尺寸播放
# Tk 载入「全透明像素紧挨着不透明像素」的 PNG 极慢（单帧可达数百毫秒甚至数秒），
# 播放缓存只是预览用，把 alpha 下限抬到 1/255 既看不出来又能快几十倍。
PLAYBACK_ALPHA_FLOOR = ["-channel", "A", "-fx", "max(a,0.004)"]


def playback_anim_meta_path(anim: SpriteAnimation, cache_root: Path) -> Path:
    """与分辨率无关的动画级播放元信息（内容裁剪框），供高清预览 / 导出复用。"""
    stat = anim.path.stat()
    key = hashlib.md5(
        f"anim|{anim.path}|{stat.st_mtime_ns}|{len(anim.frames)}".encode("utf-8")
    ).hexdigest()[:12]
    return Path(cache_root) / "playback" / f"{key}.json"


def load_playback_anim_meta(anim: SpriteAnimation, cache_root: Path) -> dict | None:
    try:
        meta = json.loads(
            playback_anim_meta_path(anim, cache_root).read_text(encoding="utf-8")
        )
        crop = meta.get("crop")
        if int(meta.get("count", 0)) == len(anim.frames) and isinstance(crop, list) and len(crop) == 4:
            return meta
    except Exception:
        pass
    return None


def playback_crop_for(anim: SpriteAnimation, cache_root: Path) -> tuple[int, int, int, int] | None:
    """读取播放缓存 meta 里的 crop（画布坐标）；没有就返回 None。"""
    meta = load_playback_anim_meta(anim, cache_root)
    if meta is None:
        # 兼容旧版按 420px 目录存放的 meta
        meta_path = playback_cache_dir(anim, cache_root) / "meta.json"
        try:
            meta = json.loads(meta_path.read_text(encoding="utf-8"))
        except Exception:
            meta = None
    if not isinstance(meta, dict):
        return None
    crop = meta.get("crop")
    if isinstance(crop, list) and len(crop) == 4:
        bx, by, bw, bh = (int(v) for v in crop)
        if bw > 0 and bh > 0:
            return bx, by, bw, bh
    return None


@dataclass
class SwfJob:
    path: Path
    cache_dir: Path
    svg_dir: Path
    animations: list[SpriteAnimation] = field(default_factory=list)
    status: str = "待解包"
    progress: str = ""
    frame_rate: float = 24.0
    # Old OLE/binary FLA files are exported through Animate so edits in the
    # FLA itself (not an older SWF) are reflected in the frames.
    binary_fla: bool = False

    @property
    def meta_path(self) -> Path:
        return self.cache_dir / "meta.json"

    @property
    def frame_count(self) -> int:
        return sum(len(a.frames) for a in self.animations)

    def is_cached(self) -> bool:
        if not self.meta_path.is_file() or not self.svg_dir.is_dir():
            return False
        try:
            meta = json.loads(self.meta_path.read_text(encoding="utf-8"))
            try:
                if meta.get("frame_rate"):
                    self.frame_rate = float(meta["frame_rate"])
            except Exception:
                pass
            stat = self.path.stat()
            return (
                int(meta.get("size", -1)) == stat.st_size
                and int(meta.get("mtime_ns", -1)) == stat.st_mtime_ns
                and int(meta.get("animations", 0)) > 0
            )
        except Exception:
            return False

    def scan(self) -> list[SpriteAnimation]:
        try:
            ensure_svg_dir_filter_padding(self.svg_dir)
        except Exception:
            pass
        meta = load_swf_animation_meta(self.path, self.cache_dir)
        self.animations = SpriteAnimation.scan(
            self.svg_dir,
            aliases=meta.get("aliases") or {},
            skip_ids=set(meta.get("containers") or []),
        )
        return self.animations

    def save_meta(self) -> None:
        try:
            stat = self.path.stat()
            self.cache_dir.mkdir(parents=True, exist_ok=True)
            self.meta_path.write_text(
                json.dumps({
                    "source": str(self.path),
                    "size": stat.st_size,
                    "mtime_ns": stat.st_mtime_ns,
                    "animations": len(self.animations),
                    "frames": self.frame_count,
                    "frame_rate": self.frame_rate,
                    "exported_at": time.strftime("%Y-%m-%d %H:%M:%S"),
                }, ensure_ascii=False, indent=2),
                encoding="utf-8",
            )
        except Exception:
            pass


def is_binary_fla(path: Path) -> bool:
    try:
        with open(path, "rb") as handle:
            return handle.read(8).startswith(bytes.fromhex("d0cf11e0a1b11ae1"))
    except OSError:
        return False


def is_fla_path(path: Path) -> bool:
    path = Path(path)
    if path.is_dir():
        return (path / "DOMDocument.xml").is_file()
    return path.suffix.lower() == ".fla"


def make_job(swf: Path, cache_root: Path) -> SwfJob:
    cdir = cache_dir_for(swf, cache_root)
    source = Path(swf)
    binary_fla = False
    if is_fla_path(source):
        if source.is_file() and is_binary_fla(source):
            binary_fla = True
            frame_rate = 24.0
        else:
            frame_rate, _width, _height = read_fla_meta(source)
    else:
        frame_rate = read_swf_frame_rate(source)
    return SwfJob(
        path=source,
        cache_dir=cdir,
        svg_dir=cdir / "svg",
        frame_rate=frame_rate,
        binary_fla=binary_fla,
    )


# ---------------------------------------------------------------------------
# 预览线程
# ---------------------------------------------------------------------------

class PreviewManager:
    """单线程预览渲染，自动丢弃排队中的旧请求，只保留最新一帧。"""

    def __init__(self, app, tool: Toolchain, cache_root: Path):
        self.app = app
        self.tool = tool
        self.dir = Path(cache_root) / "preview"
        self.dir.mkdir(parents=True, exist_ok=True)
        self.q: queue.Queue = queue.Queue(maxsize=1)
        self._native_cache: dict = {}
        self.thread = threading.Thread(target=self._loop, daemon=True)
        self.thread.start()

    def request(self, svg: Path, token: str, max_px: int = 480,
                use_filters: bool = False,
                crop: tuple[int, int, int, int] | None = None) -> None:
        while True:
            try:
                self.q.get_nowait()
            except queue.Empty:
                break
        try:
            self.q.put_nowait((
                Path(svg), token, max_px, bool(use_filters), crop
            ))
        except queue.Full:
            pass

    def _loop(self) -> None:
        while True:
            try:
                item = self.q.get()
            except Exception:
                return
            if item is None:
                return
            svg, token, max_px, use_filters, crop = item
            try:
                stat = svg.stat()
                render_svg = svg
                if not use_filters:
                    render_svg = make_stripped_svg(svg, self.dir / "stripped")
                stat = render_svg.stat()
                crop_key = (
                    ",".join(str(v) for v in crop) if crop else "full"
                )
                key = hashlib.md5(
                    f"v3|{render_svg}|{stat.st_mtime_ns}|{stat.st_size}|"
                    f"{max_px}|{use_filters}|{crop_key}".encode("utf-8")
                ).hexdigest()
                out = self.dir / f"{key}.png"
                if not out.exists() or out.stat().st_mtime_ns < stat.st_mtime_ns:
                    if crop:
                        bx, by, bw, bh = crop
                        scale = max_px / max(1, max(bw, bh))
                        out_w = max(1, int(round(bw * scale)))
                        out_h = max(1, int(round(bh * scale)))
                        crop_x = max(0, int(round(bx * scale)))
                        crop_y = max(0, int(round(by * scale)))
                        ok, msg = self.tool.render_playback_frame(
                            render_svg, out, scale * 100.0,
                            out_w, out_h, crop_x, crop_y,
                        )
                        native = (bw, bh)
                    else:
                        ok, msg = self.tool.render_preview(
                            render_svg, out, max_px
                        )
                        try:
                            native = self.tool.native_size(render_svg, trim=True)
                        except Exception:
                            native = (0, 0)
                    if not ok:
                        raise RuntimeError(msg)
                else:
                    if crop:
                        native = (crop[2], crop[3])
                    else:
                        try:
                            native = self.tool.native_size(render_svg, trim=True)
                        except Exception:
                            native = (0, 0)
                content_native = self._content_native(render_svg)
                self.app.post(("preview", token, str(out), native, "", content_native))
            except Exception as exc:
                self.app.post(("preview", token, "", (0, 0), str(exc), (0, 0)))

    def _content_native(self, render_svg: Path) -> tuple[int, int]:
        """内容包围盒的原生尺寸（与裁剪基准无关，供预计尺寸使用）。"""
        try:
            st = render_svg.stat()
        except Exception:
            return (0, 0)
        key = (str(render_svg), st.st_mtime_ns, st.st_size)
        cached = self._native_cache.get(key)
        if cached is not None:
            return cached
        try:
            size = self.tool.native_size(render_svg, trim=True)
        except Exception:
            size = (0, 0)
        if len(self._native_cache) > 64:
            self._native_cache.clear()
        self._native_cache[key] = size
        return size


# ---------------------------------------------------------------------------
# 工作线程
# ---------------------------------------------------------------------------

def animate_pref_file() -> Path | None:
    appdata = Path(os.environ.get("APPDATA") or (Path.home() / "AppData" / "Roaming"))
    root = appdata / "Adobe" / "Animate"
    if not root.is_dir():
        return None
    try:
        candidates = [
            p / "Application.xml" for p in root.iterdir()
            if (p / "Application.xml").is_file()
        ]
    except OSError:
        return None
    if not candidates:
        return None
    return sorted(candidates, key=lambda p: p.parent.name.lower())[-1]


def animate_running() -> bool:
    try:
        cmd = (
            "Get-CimInstance Win32_Process -Filter "
            "\"Name='Animate.exe'\" | ForEach-Object { "
            "$_.ProcessId.ToString() + '|' + $_.CommandLine }"
        )
        proc = subprocess.run(
            ["powershell", "-NoProfile", "-Command", cmd],
            capture_output=True, text=True, encoding="utf-8", errors="replace",
            timeout=15, creationflags=CREATE_NO_WINDOW,
        )
        lines = [x.strip() for x in (proc.stdout or "").splitlines() if x.strip()]
        for line in lines:
            # Our own leftovers are launched with an auto-run JSFL command
            # from roco_fla_tmp and have no user document open.
            if "roco_fla_tmp" in line and "run.jsfl" in line:
                pid = line.split("|", 1)[0]
                subprocess.run(
                    ["powershell", "-NoProfile", "-Command",
                     f"Stop-Process -Id {pid} -Force -ErrorAction SilentlyContinue"],
                    capture_output=True, text=True, timeout=15,
                    creationflags=CREATE_NO_WINDOW,
                )
                time.sleep(0.3)
                continue
        return any("roco_fla_tmp" not in line for line in lines)
    except Exception:
        # If the process check fails, assume Animate may be running; never
        # risk closing the user's unsaved documents.
        return True


def export_binary_fla_frames(fla: Path, svg_dir: Path, animate_exe: str,
                             stop_event: threading.Event | None = None,
                             on_state=None) -> tuple[bool, str, float]:
    """Use Adobe Animate to export the real (possibly edited) FLA timeline.

    Binary/OLE FLA has no public parser.  Animate itself can open it, so we
    drive a tiny JSFL script that exports all main-timeline frames as PNG.
    The frames are wrapped in SVG so the rest of the pipeline stays unchanged.
    """
    fla = Path(fla)
    svg_dir = Path(svg_dir)
    if not animate_exe or not Path(animate_exe).is_file():
        return False, "未找到 Adobe Animate（Animate.exe），请先在「设置」里指定。", 0.0
    if animate_running():
        return False, (
            "Adobe Animate 正在运行。为避免误关未保存的文档，"
            "请先保存并关闭 Animate，再解析这个二进制 FLA。\n"
            "如果这是工具上次导出留下的后台 Animate（标题为 Adobe Animate 2024、"
            "没有文档），可以在任务管理器结束它，或点「工具 → 结束后台 Animate」。"
        ), 0.0
    pref = animate_pref_file()
    if pref is None:
        return False, "找不到 Animate 的 Application.xml，无法启用 JSFL 自动运行。", 0.0
    original = pref.read_bytes()
    text = original.decode("utf-8", "ignore")
    if "DontPromptForJSFLOpen" not in text:
        return False, "Animate 偏好设置里缺少 DontPromptForJSFLOpen。", 0.0

    anchor = Path(svg_dir.anchor or tempfile.gettempdir())
    work_base = anchor / "roco_fla_tmp"
    work_base.mkdir(parents=True, exist_ok=True)
    work = Path(tempfile.mkdtemp(prefix="fla_", dir=str(work_base)))
    frames_dir = work / "frames"
    frames_dir.mkdir()
    input_fla = work / "input.fla"
    shutil.copy2(fla, input_fla)
    log_path = work / "log.txt"
    script_path = work / "run.jsfl"
    proc = None
    try:
        text = re.sub(
            r"(<key>DontPromptForJSFLOpen</key>\s*)(<\s*(?:true|false)\s*/>)",
            r"\g<1><true/>", text, count=1,
        )
        pref.write_text(text, encoding="utf-8")

        def uri(path: Path) -> str:
            return "file:///" + Path(path).as_posix()

        script = "\n".join([
            "fl.suppressAlerts = true;",
            "fl.closeAll();",
            f'var log = "{uri(log_path)}";',
            'FLfile.write(log, "start");',
            "function note(s) { FLfile.write(log, s + String.fromCharCode(10), true); }",
            "try {",
            f'  var doc = fl.openDocument("{uri(input_fla)}");',
            '  note("opened " + doc.name + " fps=" + doc.frameRate);',
            f'  var ok = doc.exportPNG("{uri(frames_dir / "frame.png")}", true, false);',
            '  note("export " + ok + " fps=" + doc.frameRate);',
            "} catch (e) {",
            '  note("ERR " + e);',
            "}",
            "fl.quit();",
            "",
        ])
        script_path.write_text(script, encoding="utf-8")
        if on_state:
            on_state("启动 Animate，打开 FLA 并导出实际帧…")
        proc = subprocess.Popen([str(animate_exe), str(script_path)], cwd=str(work))

        deadline = time.time() + 300
        result_line = ""
        while time.time() < deadline:
            if stop_event is not None and stop_event.is_set():
                return False, "已取消", 0.0
            try:
                log_text = log_path.read_text(encoding="utf-8", errors="replace")
            except OSError:
                log_text = ""
            for line in log_text.splitlines():
                if line.startswith("export ") or line.startswith("ERR "):
                    result_line = line
                    break
            if result_line:
                break
            if proc.poll() is not None and log_text:
                time.sleep(1.0)
                try:
                    log_text = log_path.read_text(encoding="utf-8", errors="replace")
                except OSError:
                    pass
                for line in log_text.splitlines():
                    if line.startswith("export ") or line.startswith("ERR "):
                        result_line = line
                        break
                if result_line or proc.poll() is not None:
                    break
            time.sleep(0.5)

        if not result_line:
            try:
                tail = log_path.read_text(encoding="utf-8", errors="replace")[-800:]
            except OSError:
                tail = "Animate 没有返回结果"
            return False, "Animate 导出超时或失败：\n" + tail, 0.0
        if result_line.startswith("ERR "):
            return False, "Animate 导出失败：" + result_line[4:], 0.0
        if "export false" in result_line.lower():
            return False, "Animate 未能导出 PNG（可能文档为空或导出设置不可用）。", 0.0

        fps_match = re.search(r"fps=([0-9.]+)", result_line)
        fps = float(fps_match.group(1)) if fps_match else 24.0
        pngs = sorted(
            frames_dir.glob("frame*.png"),
            key=lambda p: int(re.search(r"(\d+)", p.stem).group(1))
            if re.search(r"(\d+)", p.stem) else 0,
        )
        if not pngs:
            return False, "Animate 没有生成任何 PNG 帧。", 0.0

        if svg_dir.is_dir():
            for child in svg_dir.iterdir():
                try:
                    if child.is_dir():
                        shutil.rmtree(child)
                    else:
                        child.unlink()
                except OSError:
                    pass
        target = svg_dir / f"DefineSprite_0_{safe_name(fla.stem + ' FLA', 40) or 'fla'}"
        target.mkdir(parents=True, exist_ok=True)
        for old in target.iterdir():
            try:
                old.unlink()
            except OSError:
                pass
        width, height = _png_dimensions(pngs[0])
        if width < 2 or height < 2:
            width, height = 960, 560
        for i, png in enumerate(pngs, 1):
            name = f"frame_{i:04d}.png"
            shutil.copy2(png, target / name)
            svg = (
                '<?xml version="1.0" encoding="UTF-8" standalone="no"?>\n'
                '<svg xmlns="http://www.w3.org/2000/svg" '
                'xmlns:xlink="http://www.w3.org/1999/xlink" '
                f'width="{width}px" height="{height}px" '
                f'viewBox="0 0 {width} {height}">\n'
                f'<image x="0" y="0" width="{width}" height="{height}" '
                f'xlink:href="{name}"/>\n</svg>\n'
            )
            (target / f"{i}.svg").write_text(svg, encoding="utf-8")
        if on_state:
            on_state(f"Animate 已导出 {len(pngs)} 帧")
        return True, f"Animate 导出 {len(pngs)} 帧", fps
    finally:
        try:
            pref.write_bytes(original)
        except Exception:
            pass
        if proc is not None and proc.poll() is None:
            try:
                proc.terminate()
                proc.wait(timeout=5)
            except Exception:
                try:
                    proc.kill()
                except Exception:
                    pass
        shutil.rmtree(work, ignore_errors=True)


class ExtractWorker(threading.Thread):
    def __init__(self, app, tool: Toolchain, jobs: list[SwfJob], stop_event: threading.Event,
                 reuse_cache: bool = True, load_after: SwfJob | None = None):
        super().__init__(daemon=True)
        self.app = app
        self.tool = tool
        self.jobs = jobs
        self.stop_event = stop_event
        self.reuse_cache = reuse_cache
        self.load_after = load_after

    def _line(self, job: SwfJob, line: str) -> None:
        match = FRAME_RE.search(line)
        if match:
            self.app.post(("job_state", job, "解包中", f"{match.group(1)}/{match.group(2)}"))
        else:
            self.app.post(("log", line))

    def run(self) -> None:
        total = len(self.jobs)
        done = 0
        canceled = False
        for index, job in enumerate(self.jobs, 1):
            if self.stop_event.is_set():
                canceled = True
                break

            self.app.post(("job_state", job, "解包中", ""))
            self.app.post(("batch_progress", index - 1, total, job.path.name))

            if self.reuse_cache and job.is_cached():
                job.scan()
                job.status = f"已缓存 {len(job.animations)}"
                job.progress = ""
                self.app.post(("job_done", job, True, f"已缓存 · {len(job.animations)} 动画 / {job.frame_count} 帧"))
                done += 1
                continue

            try:
                job.meta_path.unlink(missing_ok=True)
                if job.binary_fla:
                    self.app.post(("log", "二进制 FLA：用 Animate 导出你修改后的实际时间轴…"))

                    def _fla_state(text, j=job):
                        self.app.post(("job_state", j, "Animate导出中", text))

                    ok, msg, fps = export_binary_fla_frames(
                        job.path, job.svg_dir,
                        self.app.cfg.get("animate", ""),
                        stop_event=self.stop_event,
                        on_state=_fla_state,
                    )
                    if ok:
                        job.frame_rate = fps or job.frame_rate
                elif is_fla_path(job.path):
                    last_pct = [-1]

                    def _fla_progress(done, total, label, j=job):
                        pct = int(done * 100 / max(1, total))
                        if pct != last_pct[0]:
                            last_pct[0] = pct
                            self.app.post(("job_state", j, "解包中", f"{done}/{total}"))

                    ok, msg = export_fla_to_svg(
                        job.path, job.svg_dir, job.cache_dir / "fla_assets",
                        on_progress=_fla_progress,
                        stop_event=self.stop_event,
                    )
                else:
                    ok, msg = self.tool.export_svg(
                        job.path, job.svg_dir,
                        on_line=lambda line, j=job: self._line(j, line),
                        cancel=self.stop_event,
                    )
            except Exception as exc:
                ok, msg = False, str(exc)

            if self.stop_event.is_set():
                job.status = "已停止"
                job.progress = ""
                self.app.post(("job_done", job, False, "已停止"))
                canceled = True
                break

            if ok:
                job.scan()
                if not job.animations:
                    job.status = "失败 · 无动画"
                    self.app.post(("job_done", job, False, "没有解析到动画"))
                else:
                    job.save_meta()
                    job.status = f"完成 {len(job.animations)}/{job.frame_count}"
                    job.progress = ""
                    self.app.post(("job_done", job, True,
                                   f"完成 · {len(job.animations)} 动画 / {job.frame_count} 帧"))
                    done += 1
            else:
                job.status = "失败"
                job.progress = ""
                self.app.post(("job_done", job, False, msg))

        self.app.post(("batch_done", self.load_after, canceled, done, total))


class ExportWorker(threading.Thread):
    def __init__(self, app, tool: Toolchain, tasks: list[tuple[Path, Path]],
                 target: int, trim: bool, stop_event: threading.Event,
                 use_filters: bool = True, strip_dir: Path | None = None,
                 crops: list[tuple[int, int, int, int] | None] | None = None):
        super().__init__(daemon=True)
        self.app = app
        self.tool = tool
        self.tasks = tasks
        self.target = target
        self.trim = trim
        self.stop_event = stop_event
        self.use_filters = use_filters
        self.strip_dir = strip_dir
        self.crops = crops or [None] * len(tasks)
        if len(self.crops) < len(tasks):
            self.crops += [None] * (len(tasks) - len(self.crops))

    def _prepare(self, svg: Path) -> Path:
        if self.use_filters or self.strip_dir is None:
            return svg
        return make_stripped_svg(svg, self.strip_dir)

    def _render(self, svg: Path, out_png: Path,
                crop: tuple[int, int, int, int] | None = None):
        svg = self._prepare(svg)
        if crop:
            bx, by, bw, bh = crop
            scale = self.target / max(1, max(bw, bh))
            out_w = max(1, int(round(bw * scale)))
            out_h = max(1, int(round(bh * scale)))
            crop_x = max(0, int(round(bx * scale)))
            crop_y = max(0, int(round(by * scale)))
            ok, msg = self.tool.render_playback_frame(
                svg, out_png, scale * 100.0, out_w, out_h, crop_x, crop_y
            )
            return ok, (out_w, out_h), msg
        return self.tool.render_export(svg, out_png, self.target, self.trim)

    def run(self) -> None:
        total = len(self.tasks)
        success = 0

        if total <= 1:
            for index, (svg, out_png) in enumerate(self.tasks, 1):
                if self.stop_event.is_set():
                    break
                self.app.post(("export_progress", index - 1, total, Path(out_png).name))
                crop = self.crops[index - 1]
                ok, dims, msg = self._render(svg, out_png, crop)
                if ok:
                    success += 1
                    self.app.post(("log", f"已导出 {Path(out_png).name}  {dims[0]}×{dims[1]}"))
                else:
                    self.app.post(("log", f"导出失败 {Path(out_png).name}: {msg}"))
            self.app.post(("export_done", success, total, self.stop_event.is_set()))
            return

        # 多帧导出时并行跑 ImageMagick；高分辨率限制并发，避免内存爆掉。
        cpu = os.cpu_count() or 2
        if self.target <= 4096:
            workers = min(4, cpu)
        elif self.target <= 6000:
            workers = min(2, cpu)
        else:
            workers = 1

        done = 0
        with ThreadPoolExecutor(max_workers=workers) as pool:
            futures = {
                pool.submit(self._render, svg, out_png, self.crops[i]):
                (svg, out_png)
                for i, (svg, out_png) in enumerate(self.tasks)
            }
            for future in as_completed(futures):
                if self.stop_event.is_set():
                    for pending in futures:
                        pending.cancel()
                done += 1
                svg, out_png = futures[future]
                try:
                    ok, dims, msg = future.result()
                except Exception as exc:
                    ok, dims, msg = False, (0, 0), str(exc)
                if ok:
                    success += 1
                    self.app.post(("log", f"已导出 {Path(out_png).name}  {dims[0]}×{dims[1]}"))
                else:
                    self.app.post(("log", f"导出失败 {Path(out_png).name}: {msg}"))
                self.app.post(("export_progress", done, total, Path(out_png).name))

        self.app.post(("export_done", success, total, self.stop_event.is_set()))


class ContactSheetWorker(threading.Thread):
    def __init__(self, app, tool: Toolchain, frames: list[Path],
                 labels: list[str], out_png: Path, columns: int, cell: int,
                 background: str, stop_event: threading.Event,
                 crop: tuple[int, int, int, int] | None = None,
                 strip_dir: Path | None = None):
        super().__init__(daemon=True)
        self.app = app
        self.tool = tool
        self.frames = frames
        self.labels = labels
        self.out_png = Path(out_png)
        self.columns = columns
        self.cell = cell
        self.background = background
        self.stop_event = stop_event
        self.crop = crop
        self.strip_dir = strip_dir

    def run(self) -> None:
        if not self.frames:
            self.app.post(("contact_done", False, self.out_png, "没有可用帧"))
            return
        self.out_png.parent.mkdir(parents=True, exist_ok=True)
        tmp_dir = self.out_png.parent / f".contact_{self.out_png.stem}"
        shutil.rmtree(tmp_dir, ignore_errors=True)
        tmp_dir.mkdir(parents=True, exist_ok=True)
        try:
            def render_one(item):
                index, svg = item
                if self.stop_event.is_set():
                    return index, None
                src = svg
                if self.strip_dir is not None:
                    src = make_stripped_svg(svg, self.strip_dir)
                out = tmp_dir / f"cell_{index:04d}.png"
                if self.crop:
                    bx, by, bw, bh = self.crop
                    scale = self.cell / max(1, max(bw, bh))
                    out_w = max(1, int(round(bw * scale)))
                    out_h = max(1, int(round(bh * scale)))
                    crop_x = max(0, int(round(bx * scale)))
                    crop_y = max(0, int(round(by * scale)))
                    ok, msg = self.tool.render_playback_frame(
                        src, out, scale * 100.0, out_w, out_h, crop_x, crop_y
                    )
                else:
                    ok, _, msg = self.tool.render_export(
                        src, out, self.cell, False
                    )
                return index, (out if ok else None)

            cells: list[Path | None] = [None] * len(self.frames)
            with ThreadPoolExecutor(max_workers=4) as pool:
                futures = {
                    pool.submit(render_one, item): item[0]
                    for item in enumerate(self.frames)
                }
                for future in as_completed(futures):
                    if self.stop_event.is_set():
                        for pending in futures:
                            pending.cancel()
                        self.app.post(("contact_done", False, self.out_png, "已取消"))
                        return
                    try:
                        index, path = future.result()
                    except Exception:
                        index, path = futures[future], None
                    if path is not None:
                        cells[index] = path
            if self.stop_event.is_set():
                self.app.post(("contact_done", False, self.out_png, "已取消"))
                return
            if any(p is None for p in cells):
                self.app.post(("contact_done", False, self.out_png, "有帧渲染失败"))
                return

            bg = self.background
            fill = "#444444" if bg in ("white", "none") else "#dddddd"
            cmd = [self.tool.magick, "montage"]
            if bg == "none":
                cmd += ["-background", "none"]
            else:
                cmd += ["-background", bg]
            cmd += ["-fill", fill, "-pointsize", "16"]
            for label, cell_path in zip(self.labels, cells):
                if label:
                    cmd += ["-label", label]
                cmd.append(str(cell_path))
            cmd += [
                "-tile", f"{self.columns}x",
                "-geometry", f"{self.cell}x{self.cell}+6+6",
                "-depth", "8", str(self.out_png),
            ]
            code, out, err = self.tool.run_capture(cmd, timeout=600)
            if self.stop_event.is_set():
                self.app.post(("contact_done", False, self.out_png, "已取消"))
            elif code != 0 or not self.out_png.is_file():
                self.app.post((
                    "contact_done", False, self.out_png,
                    (err or out or "接触表生成失败").splitlines()[0][:300],
                ))
            else:
                self.app.post(("contact_done", True, self.out_png, "OK"))
        finally:
            shutil.rmtree(tmp_dir, ignore_errors=True)


class MovieWorker(threading.Thread):
    """把选中动画渲染成带 alpha 的 MOV（ProRes 4444 / QuickTime RLE）。"""

    def __init__(self, app, tool: Toolchain, anim: SpriteAnimation, out_mov: Path,
                 target: int, fps: float, codec: str, trim: bool,
                 use_filters: bool, strip_dir: Path, stop_event: threading.Event,
                 crop: tuple[int, int, int, int] | None = None,
                 bits_per_mb: int = 4000,
                 start_index: int = 0, end_index: int | None = None):
        super().__init__(daemon=True)
        self.app = app
        self.tool = tool
        self.anim = anim
        self.out_mov = Path(out_mov)
        self.target = target
        self.fps = fps
        self.codec = codec
        self.trim = trim
        self.use_filters = use_filters
        self.strip_dir = strip_dir
        self.stop_event = stop_event
        self.crop = crop
        self.bits_per_mb = bits_per_mb
        self.start_index = max(0, int(start_index))
        self.end_index = end_index

    def run(self) -> None:
        frames_all = self.anim.frames
        if not frames_all:
            self.app.post(("movie_done", False, self.out_mov, "没有可用帧"))
            return
        end = len(frames_all) if self.end_index is None else int(self.end_index)
        end = max(self.start_index + 1, min(len(frames_all), end + 1))
        frames = frames_all[self.start_index:end]
        total = len(frames)
        if total == 0:
            self.app.post(("movie_done", False, self.out_mov, "没有可用帧"))
            return

        staging = self.out_mov.parent / f".mov_{self.out_mov.stem}"
        shutil.rmtree(staging, ignore_errors=True)
        staging.mkdir(parents=True, exist_ok=True)
        rendered: list[Path] = []
        size = None

        try:
            self.app.post(("log", f"开始导出 MOV：{self.anim.display_name}，{total} 帧 @ {self.fps:.0f}fps"))
            prepared: list[Path] = []
            for frame in frames:
                if self.stop_event.is_set():
                    self.app.post(("movie_done", False, self.out_mov, "已取消"))
                    return
                prepared.append(
                    make_stripped_svg(frame, self.strip_dir) if not self.use_filters else frame
                )

            workers = 2 if self.use_filters else 4
            dims_by_index: dict[int, tuple[int, int]] = {}
            done = 0

            if self.crop:
                bx, by, bw, bh = self.crop
                scale = self.target / max(bw, bh)
                percent = scale * 100.0
                out_w = max(1, int(round(bw * scale)))
                out_h = max(1, int(round(bh * scale)))
                crop_x = max(0, int(round(bx * scale)))
                crop_y = max(0, int(round(by * scale)))
                size = (out_w, out_h)
                self.app.post(("log", f"使用播放裁剪框 {bw}×{bh}，输出 {out_w}×{out_h}"))

                def render_one(svg: Path, out_png: Path):
                    ok, msg = self.tool.render_playback_frame(
                        svg, out_png, percent, out_w, out_h, crop_x, crop_y
                    )
                    return ok, (out_w, out_h), msg
            else:
                self.app.post(("log", "使用完整画布（未找到播放裁剪缓存）"))

                def render_one(svg: Path, out_png: Path):
                    return self.tool.render_export(svg, out_png, self.target, self.trim)

            with ThreadPoolExecutor(max_workers=workers) as pool:
                futures = {
                    pool.submit(render_one, svg, staging / f"f{index:05d}.png"): index
                    for index, svg in enumerate(prepared)
                }
                for future in as_completed(futures):
                    if self.stop_event.is_set():
                        for pending in futures:
                            pending.cancel()
                        self.app.post(("movie_done", False, self.out_mov, "已取消"))
                        return
                    index = futures[future]
                    try:
                        ok, dims, msg = future.result()
                    except Exception as exc:
                        ok, dims, msg = False, (0, 0), str(exc)
                    if not ok:
                        for pending in futures:
                            pending.cancel()
                        self.app.post(("log", f"视频帧渲染失败（{index + 1}/{total}）：{msg}"))
                        self.app.post(("movie_done", False, self.out_mov, msg))
                        return
                    dims_by_index[index] = dims
                    done += 1
                    self.app.post(("movie_progress", done, total,
                                   Path(frames[index]).name))

            rendered = [staging / f"f{index:05d}.png" for index in range(total)]
            if not all(p.is_file() for p in rendered):
                self.app.post(("movie_done", False, self.out_mov, "视频帧不完整"))
                return
            size = dims_by_index.get(0) or next(iter(dims_by_index.values()), None)

            if not rendered:
                self.app.post(("movie_done", False, self.out_mov, "没有成功渲染任何帧"))
                return

            self.app.post(("log", f"渲染完成，开始 ffmpeg 编码（{self.codec}）…"))
            ok, msg = self.tool.encode_mov(
                rendered, self.out_mov, self.fps, codec=self.codec, size=size,
                cancel=self.stop_event,
                on_line=lambda line: self.app.post(("log", line)),
                bits_per_mb=self.bits_per_mb,
            )
            self.app.post(("movie_done", ok, self.out_mov, msg))
        except Exception as exc:
            self.app.post(("movie_done", False, self.out_mov, str(exc)))
        finally:
            shutil.rmtree(staging, ignore_errors=True)


class PsdWorker(threading.Thread):
    """把当前帧拆成部件，再调用 Photoshop 合成多图层 PSD。"""

    def __init__(self, app, tool: Toolchain, anim: SpriteAnimation,
                 frame_svg: Path, out_psd: Path, target: int, use_filters: bool,
                 strip_dir: Path, label_map: dict[int, str],
                 stop_event: threading.Event,
                 crop: tuple[int, int, int, int] | None = None,
                 fix_seams: bool = True, classify_layers: bool = True,
                 main_only: bool = False):
        super().__init__(daemon=True)
        self.app = app
        self.tool = tool
        self.anim = anim
        self.frame_svg = Path(frame_svg)
        self.out_psd = Path(out_psd)
        self.target = target
        self.use_filters = use_filters
        self.strip_dir = strip_dir
        self.label_map = label_map
        self.stop_event = stop_event
        self.crop = crop
        self.fix_seams = fix_seams
        self.classify_layers = classify_layers
        self.main_only = main_only

    def _render_full_reference(self, staging: Path,
                               dims: tuple[int, int]) -> tuple[bool, str]:
        full_png = staging / "full_reference.png"
        try:
            strip_svg = (
                self.frame_svg if self.use_filters
                else make_stripped_svg(self.frame_svg, self.strip_dir)
            )
            if self.crop:
                bx, by, bw, bh = self.crop
                scale = self.target / max(bw, bh)
                percent = scale * 100.0
                crop_x = max(0, int(round(bx * scale)))
                crop_y = max(0, int(round(by * scale)))
                ok, msg = self.tool.render_playback_frame(
                    strip_svg, full_png, percent, dims[0], dims[1],
                    crop_x, crop_y,
                )
            else:
                ok, _, msg = self.tool.render_export(
                    strip_svg, full_png, self.target, False
                )
            if not ok:
                return False, msg
            code, out, err = self.tool.run_capture(
                [self.tool.magick, "identify", "-format", "%w %h",
                 str(full_png)], timeout=60
            )
            try:
                fw, fh = (int(v) for v in out.split()[:2])
            except Exception:
                fw, fh = 0, 0
            if (fw, fh) != (dims[0], dims[1]):
                return False, (
                    f"整帧参照尺寸 {fw}×{fh} 与图层 "
                    f"{dims[0]}×{dims[1]} 不一致"
                )
            return True, ""
        except Exception as exc:
            return False, str(exc)

    def run(self) -> None:
        # Photoshop/Windows PowerShell 对 UTF-8 中文路径解析不稳，先在
        # 输出盘上的纯英文临时目录合成 PSD，完成后再移动回中文输出目录。
        anchor = Path(self.out_psd.anchor or self.out_psd.parent)
        tmp_base = anchor / "roco_psd_tmp"
        tmp_base.mkdir(parents=True, exist_ok=True)
        staging = Path(tempfile.mkdtemp(prefix="psd_", dir=str(tmp_base)))
        try:
            layers = analyze_frame_layers(self.frame_svg, self.label_map)
            if not layers:
                self.app.post(("psd_done", False, self.out_psd, 0, "没有拆出任何图层"))
                return
            self.app.post(("log", f"PSD 图层：{len(layers)} 个，开始渲染…"))

            def progress(i, n, name):
                self.app.post(("psd_progress", i, n, name))

            ok, rendered, dims, msg = render_frame_layers(
                self.frame_svg, layers, self.tool, staging, self.target,
                self.use_filters, self.strip_dir, self.stop_event,
                on_progress=progress, crop=self.crop,
            )
            if not ok or not rendered or dims is None:
                self.app.post(("psd_done", False, self.out_psd, len(layers),
                               msg or "图层渲染失败"))
                return
            if self.stop_event.is_set():
                self.app.post(("psd_done", False, self.out_psd, len(layers), "已取消"))
                return

            # 整帧直出图作为覆盖参照，修复相邻图层抗锯齿造成的透明接缝。
            if self.fix_seams:
                self.app.post(("log", "渲染整帧参照，用于修复图层接缝…"))
                full_ok, full_msg = self._render_full_reference(staging, dims)
                if full_ok and not self.stop_event.is_set():
                    self.app.post(("psd_heartbeat", "修复图层接缝中…"))
                    fix_ok, fixed, fix_msg = fix_layer_seams(
                        rendered, staging / "full_reference.png", staging,
                        self.tool, self.target, self.stop_event,
                        on_progress=lambda i, n, name: self.app.post(
                            ("psd_progress", i, n, f"接缝 {name}")
                        ),
                    )
                    if fix_ok and fix_msg == "无需修复":
                        self.app.post(("log", "图层接缝检查完成：无需修复"))
                    elif fix_ok and fixed:
                        rendered = fixed
                        self.app.post(("log", f"图层接缝已修复：{len(fixed)} 层"))
                    else:
                        self.app.post(("log", f"图层接缝修复失败，保留原图层：{fix_msg}"))
                elif full_msg:
                    self.app.post(("log", f"跳过接缝修复：{full_msg}"))

            if self.stop_event.is_set():
                self.app.post(("psd_done", False, self.out_psd, len(layers), "已取消"))
                return

            layer_colors: list[str] | None = None
            if self.classify_layers and rendered:
                self.app.post(("log", "分析图层主体/细节并着色…"))

                def coverage_one(item):
                    png, name = item
                    try:
                        code, out, err = self.tool.run_capture([
                            self.tool.magick, str(png),
                            "-alpha", "extract", "-format", "%[fx:mean]", "info:",
                        ], timeout=30)
                        if code == 0 and out.strip():
                            return float(out.strip())
                    except Exception:
                        pass
                    return 0.0

                try:
                    with ThreadPoolExecutor(max_workers=4) as pool:
                        coverages = list(pool.map(coverage_one, rendered))
                except Exception:
                    coverages = [0.0] * len(rendered)
                if any(v > 0 for v in coverages):
                    new_rendered = []
                    layer_colors = []
                    main_count = 0
                    for (png, name), cover in zip(rendered, coverages):
                        if cover >= 0.004:
                            new_rendered.append((png, f"[主体] {name}"))
                            layer_colors.append("red")
                            main_count += 1
                        else:
                            new_rendered.append((png, f"[细节] {name}"))
                            layer_colors.append("gray")
                    if self.main_only and main_count > 0:
                        kept = []
                        for item, color in zip(new_rendered, layer_colors):
                            if color == "red":
                                kept.append(item)
                        rendered = kept
                        layer_colors = ["red"] * len(rendered)
                        self.app.post((
                            "log",
                            f"图层整理：仅保留主体 {len(rendered)} 层"
                            f"（过滤 {len(new_rendered) - len(rendered)} 层）",
                        ))
                    else:
                        rendered = new_rendered
                        self.app.post((
                            "log",
                            f"图层整理：主体 {main_count} 层，"
                            f"细节 {len(rendered) - main_count} 层",
                        ))
            self.app.post(("log", f"图层渲染完成，调用 Photoshop 逐层导入 {len(rendered)} 层（通常 1–5 分钟）…"))
            psd_tmp = staging / "layers.psd"

            beat_stop = threading.Event()
            started = time.time()

            def heartbeat():
                while not beat_stop.is_set():
                    elapsed = int(time.time() - started)
                    m, s2 = divmod(elapsed, 60)
                    self.app.post((
                        "psd_heartbeat",
                        f"Photoshop 合成中 · 已用 {m} 分 {s2:02d} 秒 · {len(rendered)} 层",
                    ))
                    if beat_stop.wait(1.0):
                        return

            beat = threading.Thread(target=heartbeat, daemon=True)
            beat.start()
            try:
                ok2, msg2 = assemble_layered_psd(
                    rendered, psd_tmp, dims[0], dims[1], staging,
                    colors=layer_colors,
                )
            finally:
                beat_stop.set()
                beat.join(timeout=2.0)
            if ok2:
                try:
                    self.out_psd.parent.mkdir(parents=True, exist_ok=True)
                    if self.out_psd.exists():
                        self.out_psd.unlink()
                    shutil.move(str(psd_tmp), str(self.out_psd))
                except Exception as exc:
                    self.app.post(("psd_done", False, self.out_psd, len(layers),
                                   f"PSD 已生成但移动到输出目录失败：{exc}"))
                    return
                shutil.rmtree(staging, ignore_errors=True)
                try:
                    tmp_base.rmdir()
                except OSError:
                    pass
                self.app.post(("psd_done", True, self.out_psd, len(layers),
                               f"{dims[0]}×{dims[1]} / {len(layers)} 层"))
            else:
                self.app.post(("log", f"PSD 合成失败，图层 PNG 保留在：{staging}"))
                self.app.post(("psd_done", False, self.out_psd, len(layers), msg2))
        except Exception as exc:
            self.app.post(("psd_done", False, self.out_psd, 0, str(exc)))


class FlaWorker(threading.Thread):
    def __init__(self, app, tool: Toolchain, swf: Path, out_dir: Path,
                 stop_event: threading.Event,
                 animation: SpriteAnimation | None = None,
                 selected_mode: bool = False):
        super().__init__(daemon=True)
        self.app = app
        self.tool = tool
        self.swf = swf
        self.out_dir = out_dir
        self.stop_event = stop_event
        self.animation = animation
        self.selected_mode = selected_mode

    def _heartbeat(self, started: float, phase: str) -> None:
        """FFDec 导出期间不输出任何进度，用计时心跳让界面看起来没死。"""
        while not self.stop_event.is_set():
            elapsed = int(time.time() - started)
            if elapsed >= FLA_TIMEOUT_SECONDS:
                self.app.post(("log", f"FLA 导出超过 {FLA_TIMEOUT_SECONDS // 60} 分钟，自动终止"))
                self.tool.terminate_current()
                return
            mins, secs = divmod(elapsed, 60)
            self.app.post(("fla_heartbeat", f"{phase} · 已用时 {mins} 分 {secs:02d} 秒"))
            if self.stop_event.wait(1.0):
                return

    def run(self) -> None:
        self.app.post(("log", f"开始导出 FLA：{self.swf.name}（FFDec 导出期间不显示进度，请等待）"))
        started = time.time()
        beat = threading.Thread(
            target=self._heartbeat, args=(started, "FLA 处理中"), daemon=True
        )
        beat.start()

        cache_root = Path(self.app.cfg.get("cache_dir"))
        work_key = hashlib.md5(
            f"{self.swf}|{self.animation.sprite_id if self.animation else 0}|{time.time()}".encode("utf-8")
        ).hexdigest()[:10]
        work_dir = cache_root / "fla_work" / work_key
        export_swf = self.swf
        trimmed = False
        promote = self.selected_mode and self.animation is not None

        try:
            if promote:
                ok_trim, trimmed_swf, closure_size, trim_msg = self.tool.trim_swf_for_sprite(
                    self.swf, self.animation.sprite_id, work_dir,
                    on_line=lambda line: self.app.post(("log", line)),
                    cancel=self.stop_event,
                )
                if ok_trim and trimmed_swf is not None:
                    export_swf = trimmed_swf
                    trimmed = True
                    self.app.post(("log", f"已裁剪依赖：保留 {closure_size} 个相关 Sprite，FLA 会包含完整符号树"))
                elif trim_msg == "没有可裁剪的无关 Sprite":
                    self.app.post(("log", "该动画依赖几乎覆盖全部符号，直接导出整包"))
                else:
                    self.app.post(("log", f"依赖裁剪失败（{trim_msg}），改为整包导出"))
                    promote = False

            ok, msg = self.tool.export_fla(
                export_swf, self.out_dir,
                on_line=lambda line: self.app.post(("log", line)),
                cancel=self.stop_event,
            )
        except Exception as exc:
            ok, msg = False, str(exc)
        finally:
            self.stop_event.set()
            beat.join(timeout=2.0)
            shutil.rmtree(work_dir, ignore_errors=True)

        elapsed = int(time.time() - started)
        self.app.post(("log", f"FFDec 导出结束，用时 {elapsed // 60} 分 {elapsed % 60:02d} 秒"))

        if ok and promote and self.animation is not None:
            whole = Path(msg)
            selected = whole.parent / f"{self.animation.file_label}_{self.animation.sprite_id}.fla"
            self.app.post(("log", f"把选中动画提升为主时间轴：{self.animation.display_name}"))
            ok2, msg2 = promote_fla_selected(
                whole, self.animation.sprite_id, self.animation.label, selected
            )
            if ok2:
                try:
                    whole.unlink(missing_ok=True)
                except Exception:
                    pass
                msg = msg2
                self.app.post(("log", f"已生成选中动画 FLA：{selected}"))
            else:
                self.app.post(("log", f"选中动画提升失败，保留整包 FLA：{msg2}"))
        self.app.post(("fla_done", ok, self.out_dir, msg))


# ---------------------------------------------------------------------------
# 主界面
# ---------------------------------------------------------------------------

class PlaybackFitWorker(threading.Thread):
    """把播放缓存帧批量重采样（Lanczos）到当前显示尺寸，供播放时平滑显示。

    目标可以比源帧小（视口较小时）也可以比源帧大（放大播放且受内存上限约束时），
    这样 Tk 侧永远不需要做最近邻缩放。
    """

    def __init__(self, app, tool: Toolchain, anim: SpriteAnimation,
                 paths: list[Path], target_w: int, target_h: int,
                 cache_root: Path, stop_event: threading.Event):
        super().__init__(daemon=True)
        self.app = app
        self.tool = tool
        self.anim = anim
        self.paths = paths
        self.target_w = target_w
        self.target_h = target_h
        self.cache_root = Path(cache_root)
        self.stop_event = stop_event

    def _shard(self, out_dir: Path, paths: list[Path]) -> tuple[bool, str]:
        code, out, err = self.tool.run_capture([
            self.tool.magick, "mogrify", "-path", str(out_dir),
            "-filter", "Lanczos",
            "-resize", f"{self.target_w}x{self.target_h}!",
            *PLAYBACK_ALPHA_FLOOR,
            *[str(p) for p in paths],
        ], timeout=900)
        return code == 0, (err or out or "")

    def run(self) -> None:
        if not self.paths or self.target_w <= 0 or self.target_h <= 0:
            return
        stat = self.anim.path.stat()
        first = self.paths[0]
        try:
            src_w, src_h = _png_dimensions(first)
        except Exception:
            src_w, src_h = 0, 0
        key = hashlib.md5(
            f"v4|{self.anim.path}|{stat.st_mtime_ns}|{len(self.paths)}|"
            f"{src_w}x{src_h}|{self.target_w}x{self.target_h}".encode("utf-8")
        ).hexdigest()[:12]
        out_dir = self.cache_root / "playback_fit" / key
        outputs = [out_dir / p.name for p in self.paths]
        total = len(outputs)
        try:
            missing = [p for p in self.paths if not (out_dir / p.name).is_file()]
            if missing:
                out_dir.mkdir(parents=True, exist_ok=True)
                if self.stop_event.is_set():
                    return
                # 单个 mogrify 是串行的，按 CPU 数分片并行，长动画也能尽快就绪
                shards = max(1, min(4, os.cpu_count() or 2, len(missing)))
                step = math.ceil(len(missing) / shards)
                groups = [missing[i:i + step] for i in range(0, len(missing), step)]
                with ThreadPoolExecutor(max_workers=len(groups)) as pool:
                    pending = {pool.submit(self._shard, out_dir, g) for g in groups}
                    while pending:
                        finished, pending = wait(pending, timeout=0.5)
                        if self.stop_event.is_set():
                            return
                        count = sum(1 for p in outputs if p.is_file())
                        self.app.post(("playback_fit_progress", self.anim, min(count, total), total))
                        for future in finished:
                            ok, message = future.result()
                            if not ok:
                                raise RuntimeError(
                                    (message or "播放帧适配缩放失败").splitlines()[0][:300]
                                )
                if not all(p.is_file() and p.stat().st_size > 0 for p in outputs):
                    raise RuntimeError("播放帧适配缩放不完整")
            if self.stop_event.is_set():
                return
            self.app.post((
                "playback_fit_ready", self.anim, [str(p) for p in outputs],
                (self.target_w, self.target_h),
            ))
        except Exception as exc:
            self.app.post((
                "playback_fit_failed", self.anim, (self.target_w, self.target_h), str(exc),
            ))


class PlaybackWorker(threading.Thread):
    """把选中动画渲染成一组等尺寸、位置对齐的帧，供 Tk 连续播放。

    传入 viewport 时按「当前预览区域刚好放下」的尺寸 1:1 渲染（而不是固定 420px），
    这样播放时不需要任何最近邻放大；受总像素预算约束，长动画会自动降低分辨率。
    """

    def __init__(self, app, tool: Toolchain, anim: SpriteAnimation, cache_root: Path,
                 stop_event: threading.Event, long_edge: int | None = None,
                 viewport: tuple[int, int] | None = None, zoom: float = 1.0):
        super().__init__(daemon=True)
        self.app = app
        self.tool = tool
        self.anim = anim
        self.cache_root = Path(cache_root)
        self.stop_event = stop_event
        self.long_edge = long_edge
        self.viewport = viewport
        self.zoom = max(1.0, float(zoom or 1.0))
        self.requested_edge: float | None = None

    def _derive_long_edge(self, bw: float, bh: float, count: int) -> int:
        if not self.viewport:
            return int(self.long_edge or 420)
        bw = max(1.0, float(bw))
        bh = max(1.0, float(bh))
        scale = min(self.viewport[0] / bw, self.viewport[1] / bh) * self.zoom
        edge = max(bw, bh) * max(scale, 0.0001)
        self.requested_edge = edge
        # 总像素预算：帧数越多，单帧分辨率上限越低
        per_frame = PLAYBACK_PIXEL_BUDGET / max(1, count)
        area = edge * edge * (bw * bh) / (max(bw, bh) ** 2)
        if area > per_frame and area > 0:
            edge *= math.sqrt(per_frame / area)
        return int(max(PLAYBACK_MIN_EDGE, min(PLAYBACK_MAX_EDGE, round(edge))))

    def _cache_dir(self) -> Path:
        return playback_cache_dir(self.anim, self.cache_root, self.long_edge)

    def _frame_paths(self, out_dir: Path) -> list[Path]:
        return [out_dir / f"{i + 1:04d}.png" for i in range(len(self.anim.frames))]

    def _use_cache(self) -> list[Path] | None:
        if self.long_edge is None:
            return None
        out_dir = self._cache_dir()
        paths = self._frame_paths(out_dir)
        try:
            meta = json.loads((out_dir / "meta.json").read_text(encoding="utf-8"))
            if (int(meta.get("count", 0)) == len(self.anim.frames)
                    and int(meta.get("long_edge", 0)) == self.long_edge
                    and all(p.is_file() and p.stat().st_size > 0 for p in paths)):
                return paths
        except Exception:
            pass
        return None

    def _post_ready(self, paths: list[Path]) -> None:
        self.app.post((
            "playback_ready", self.anim, [str(p) for p in paths],
            self.requested_edge,
        ))

    @staticmethod
    def _raster_workers(n: int) -> int:
        """栅格帧并行度：默认不超过 4（与矢量路径一致），可用环境变量覆盖便于测试。"""
        env = os.environ.get("ROCO_PLAYBACK_WORKERS", "").strip()
        default = min(4, os.cpu_count() or 2)
        try:
            workers = int(env) if env else default
        except ValueError:
            workers = default
        return max(1, min(workers, 8, max(1, n)))

    @staticmethod
    def _work_dir(out_dir: Path) -> Path:
        """每个线程先渲染到自己的临时目录，完成后再整体换入，避免并发/取消时互相覆盖。"""
        return out_dir.parent / f"{out_dir.name}.tmp-{threading.get_ident() & 0xFFFF}"

    def _commit(self, work_dir: Path, out_dir: Path) -> None:
        # 旧目录先整体改名挪开再换入新目录，尽量缩短「目录不存在」的窗口；
        # 正在被 Tk 读取的文件会让改名失败，此时退回到逐个删除。
        old_dir = out_dir.with_name(f"{out_dir.name}.old-{threading.get_ident() & 0xFFFF}")
        shutil.rmtree(old_dir, ignore_errors=True)
        if out_dir.exists():
            try:
                os.replace(out_dir, old_dir)
            except OSError:
                shutil.rmtree(out_dir, ignore_errors=True)
        try:
            os.replace(work_dir, out_dir)
        except OSError:
            out_dir.mkdir(parents=True, exist_ok=True)
            for item in work_dir.iterdir():
                shutil.move(str(item), str(out_dir / item.name))
            shutil.rmtree(work_dir, ignore_errors=True)
        shutil.rmtree(old_dir, ignore_errors=True)

    def _cleanup_stale_temp(self) -> None:
        try:
            root = Path(self.cache_root) / "playback"
            now = time.time()
            for pattern in ("*.tmp-*", "*.old-*"):
                for item in root.glob(pattern):
                    try:
                        if item.is_dir() and now - item.stat().st_mtime > 3600:
                            shutil.rmtree(item, ignore_errors=True)
                    except OSError:
                        continue
        except Exception:
            pass

    def _write_meta(self, out_dir: Path, canvas_w: int, canvas_h: int,
                    crop: tuple[int, int, int, int], mode: str) -> None:
        meta = {
            "source": str(self.anim.path),
            "count": len(self.anim.frames),
            "long_edge": self.long_edge,
            "requested_edge": self.requested_edge,
            "canvas": [canvas_w, canvas_h],
            "crop": list(crop),
            "mode": mode,
            "created": time.strftime("%Y-%m-%d %H:%M:%S"),
        }
        try:
            (out_dir / "meta.json").write_text(
                json.dumps(meta, ensure_ascii=False, indent=2), encoding="utf-8",
            )
            anim_meta_path = playback_anim_meta_path(self.anim, self.cache_root)
            anim_meta_path.parent.mkdir(parents=True, exist_ok=True)
            anim_meta_path.write_text(
                json.dumps(meta, ensure_ascii=False, indent=2), encoding="utf-8",
            )
        except Exception:
            pass

    def run(self) -> None:
        n = len(self.anim.frames)
        if n == 0 or self.stop_event.is_set():
            return
        self._cleanup_stale_temp()

        # 已知裁剪框时可以先算出目标分辨率，直接命中缓存
        if self.long_edge is None:
            cached_meta = load_playback_anim_meta(self.anim, self.cache_root)
            if cached_meta is not None:
                crop = cached_meta["crop"]
                self.long_edge = self._derive_long_edge(crop[2], crop[3], n)
        paths = self._use_cache()
        if paths is not None:
            self._post_ready(paths)
            return

        try:
            stripped_dir = self.cache_root / "preview" / "stripped"

            raster_sources = [self.tool._svg_image_source(f) for f in self.anim.frames]
            raster_mode = bool(raster_sources) and all(p is not None for p in raster_sources)
            if raster_mode:
                canvas_w, canvas_h = _png_dimensions(raster_sources[0])
                if canvas_w < 2 or canvas_h < 2:
                    canvas_w, canvas_h = 960, 560
                bx, by, bw, bh = 0, 0, canvas_w, canvas_h
                if self.long_edge is None:
                    self.long_edge = self._derive_long_edge(bw, bh, n)
                paths = self._use_cache()
                if paths is not None:
                    self._post_ready(paths)
                    return
                out_dir = self._cache_dir()
                work_dir = self._work_dir(out_dir)
                shutil.rmtree(work_dir, ignore_errors=True)
                work_dir.mkdir(parents=True, exist_ok=True)
                work_paths = self._frame_paths(work_dir)
                self.app.post(("playback_progress", self.anim, n, n * 2))
                # 栅格帧互不依赖：用线程池并行调用 magick，结果写各自独立的帧文件。
                # 任何一帧失败都会置位 failed，其余任务尽快短路，随后回退到矢量路径。
                workers = self._raster_workers(n)
                failed = threading.Event()

                def resize_one(index: int) -> bool:
                    if self.stop_event.is_set() or failed.is_set():
                        return False
                    ok = self.tool._raster_resize(
                        raster_sources[index], work_paths[index], self.long_edge,
                        alpha_floor=True,
                    )
                    if not ok:
                        failed.set()
                    return ok

                completed = 0
                cancelled = False
                with ThreadPoolExecutor(max_workers=workers) as pool:
                    futures = [pool.submit(resize_one, i) for i in range(n)]
                    for future in as_completed(futures):
                        if self.stop_event.is_set():
                            cancelled = True
                            for pending in futures:
                                pending.cancel()
                            break
                        completed += 1
                        try:
                            ok = future.result()
                        except Exception:
                            ok = False
                        if not ok:
                            failed.set()
                        elif completed % 8 == 0 or completed == n:
                            self.app.post((
                                "playback_progress", self.anim, n + completed, n * 2,
                            ))
                if cancelled:
                    shutil.rmtree(work_dir, ignore_errors=True)
                    return
                if failed.is_set():
                    raster_mode = False
                if raster_mode:
                    self._write_meta(work_dir, canvas_w, canvas_h, (bx, by, bw, bh), "raster")
                    self._commit(work_dir, out_dir)
                    self._post_ready(self._frame_paths(out_dir))
                    return
                shutil.rmtree(work_dir, ignore_errors=True)

            total_steps = n * 2
            stripped: list[Path] = []
            for index, frame in enumerate(self.anim.frames):
                if self.stop_event.is_set():
                    return
                stripped.append(make_stripped_svg(frame, stripped_dir))
                if index % 8 == 0 or index == n - 1:
                    self.app.post(("playback_progress", self.anim, index + 1, total_steps))

            canvas_w, canvas_h = self.tool._svg_canvas_size(self.anim.frames[0])
            if canvas_w < 2 or canvas_h < 2:
                canvas_w, canvas_h = 960, 560

            # 先低清渲染一遍，求所有帧的联合内容包围盒；所有帧共享同一画布/变换。
            bboxes: list[tuple[int, int, int, int]] = []
            workers = min(4, os.cpu_count() or 2)
            with ThreadPoolExecutor(max_workers=workers) as pool:
                futures = {
                    pool.submit(self.tool.trim_bbox, svg, 200): svg
                    for svg in stripped
                }
                done = 0
                for future in as_completed(futures):
                    if self.stop_event.is_set():
                        for pending in futures:
                            pending.cancel()
                        return
                    done += 1
                    try:
                        bbox = future.result()
                    except Exception:
                        bbox = None
                    if bbox and bbox[0] > 2 and bbox[1] > 2:
                        bboxes.append(bbox)
                    self.app.post(("playback_progress", self.anim, n + done, total_steps))

            if bboxes:
                if canvas_w >= canvas_h:
                    render_w = 200
                    render_h = max(1, int(round(200 * canvas_h / canvas_w)))
                else:
                    render_h = 200
                    render_w = max(1, int(round(200 * canvas_w / canvas_h)))
                scale_x = canvas_w / render_w
                scale_y = canvas_h / render_h
                boxes = [
                    (b[2] * scale_x, b[3] * scale_y,
                     (b[2] + b[0]) * scale_x, (b[3] + b[1]) * scale_y)
                    for b in bboxes
                ]
                # 使用中位数包围盒而不是并集：避免极少数大特效把镜头拉远，
                # 让角色/主要特效在播放窗口里占更大比例。
                cx1 = median(b[0] for b in boxes)
                cy1 = median(b[1] for b in boxes)
                cx2 = median(b[2] for b in boxes)
                cy2 = median(b[3] for b in boxes)
                mw = max(1.0, cx2 - cx1)
                mh = max(1.0, cy2 - cy1)
                margin = max(12.0, 0.15 * max(mw, mh))
                bx = max(0.0, cx1 - margin)
                by = max(0.0, cy1 - margin)
                bx2 = min(float(canvas_w), cx2 + margin)
                by2 = min(float(canvas_h), cy2 + margin)
                bw = max(1, int(round(bx2 - bx)))
                bh = max(1, int(round(by2 - by)))
                bx = max(0, min(canvas_w - bw, int(round(bx))))
                by = max(0, min(canvas_h - bh, int(round(by))))
            else:
                bx, by, bw, bh = 0, 0, canvas_w, canvas_h

            # 裁剪框确定后才知道画面比例，此时再决定渲染分辨率
            if self.long_edge is None:
                self.long_edge = self._derive_long_edge(bw, bh, n)
            out_dir = self._cache_dir()
            cached = self._use_cache()
            if cached is not None:
                self._post_ready(cached)
                return
            work_dir = self._work_dir(out_dir)
            shutil.rmtree(work_dir, ignore_errors=True)
            work_dir.mkdir(parents=True, exist_ok=True)
            work_paths = self._frame_paths(work_dir)

            percent = self.long_edge / max(bw, bh) * 100.0
            out_w = max(1, int(round(bw * percent / 100.0)))
            out_h = max(1, int(round(bh * percent / 100.0)))
            crop_x = max(0, int(round(bx * percent / 100.0)))
            crop_y = max(0, int(round(by * percent / 100.0)))
            scaled_canvas_w = int(round(canvas_w * percent / 100.0))
            scaled_canvas_h = int(round(canvas_h * percent / 100.0))
            crop_x = max(0, min(max(0, scaled_canvas_w - out_w), crop_x))
            crop_y = max(0, min(max(0, scaled_canvas_h - out_h), crop_y))

            rendered = 0
            with ThreadPoolExecutor(max_workers=workers) as pool:
                futures = {}
                for index, svg in enumerate(stripped):
                    out_png = work_paths[index]
                    futures[pool.submit(
                        self.tool.render_playback_frame,
                        svg, out_png, percent, out_w, out_h, crop_x, crop_y,
                        alpha_floor=True,
                    )] = out_png
                done = 0
                for future in as_completed(futures):
                    if self.stop_event.is_set():
                        for pending in futures:
                            pending.cancel()
                        shutil.rmtree(work_dir, ignore_errors=True)
                        return
                    done += 1
                    ok, msg = future.result()
                    if ok:
                        rendered += 1
                    else:
                        self.app.post(("log", f"播放帧渲染失败：{msg}"))
                    self.app.post(("playback_progress", self.anim, n + done, total_steps))

            if rendered == 0:
                shutil.rmtree(work_dir, ignore_errors=True)
                self.app.post(("playback_error", self.anim, "没有成功渲染任何播放帧"))
                return
            if self.stop_event.is_set():
                shutil.rmtree(work_dir, ignore_errors=True)
                return
            if not all(p.is_file() and p.stat().st_size > 0 for p in work_paths):
                shutil.rmtree(work_dir, ignore_errors=True)
                self.app.post(("playback_error", self.anim, "播放帧不完整，请重试"))
                return

            self._write_meta(work_dir, canvas_w, canvas_h, (bx, by, bw, bh), "vector")
            self._commit(work_dir, out_dir)
            self._post_ready(self._frame_paths(out_dir))
        except Exception as exc:
            self.app.post(("playback_error", self.anim, str(exc)))


class PreviewView(tk.Canvas):
    """预览画布：棋盘格透明背景、滚轮缩放、拖拽平移、洋葱皮叠层。"""

    CHECKER_LIGHT = "#1c2434"
    CHECKER_DARK = "#141a26"
    CHECKER_SIZE = 18
    # 棋盘格贴图缓存（按画布尺寸）。整块贴图代替数千个矩形：Tk 每次重绘
    # 都要逐个画矩形，播放/平移时每帧多花上百毫秒，是播放卡顿的主因。
    _checker_cache: dict[tuple[int, int], tk.PhotoImage] = {}
    _CHECKER_CACHE_MAX = 3

    def __init__(self, master, on_zoom=None, on_zoom_start=None):
        super().__init__(master, bg=UI_PREVIEW_BG, highlightthickness=0)
        self.photo: tk.PhotoImage | None = None
        self.onion_photo: tk.PhotoImage | None = None
        self.photo_path: Path | None = None
        self.onion_path: Path | None = None
        self.native_w = 0
        self.native_h = 0
        self._display_photo: tk.PhotoImage | None = None
        self._display_onion: tk.PhotoImage | None = None
        self._display_scale = 0.0
        self._fast_render = False
        self.zoom = 1.0
        self.pan_x = 0.0
        self.pan_y = 0.0
        self.show_checker = True
        self.on_zoom = on_zoom
        self.on_zoom_start = on_zoom_start
        self._checker_key = None
        self._checker_item = None
        self._checker_after_id = None
        self._drag_start = None
        self._pointer = None
        self._pending_anchor: tuple[float, float, float, float] | None = None
        self._display_cache: dict[tuple[int, int, int, int, int], tk.PhotoImage] = {}
        self._last_viewport_key: tuple[int, ...] | None = None
        self._image_item = self.create_image(
            0, 0, anchor="nw", state="hidden"
        )
        self._onion_item = self.create_image(
            0, 0, anchor="nw", state="hidden"
        )
        self._text_item = self.create_text(
            0, 0, anchor="center", fill="#9a9a9a",
            font=("Microsoft YaHei UI", 10), justify="center", width=420,
        )
        self.bind("<Configure>", self._on_configure)
        self.bind("<ButtonPress-1>", self._start_pan)
        self.bind("<B1-Motion>", self._drag_pan)
        self.bind("<ButtonRelease-1>", self._end_pan)
        self.bind("<ButtonPress-2>", self._start_pan)
        self.bind("<B2-Motion>", self._drag_pan)
        self.bind("<ButtonRelease-2>", self._end_pan)
        self.bind("<Motion>", self._track_pointer)
        self.bind("<Enter>", self._track_pointer)
        self.bind("<MouseWheel>", self._on_wheel)
        self.bind("<Double-Button-1>", lambda _e: self.reset_view())

    def set_message(self, text: str) -> None:
        old_photo = self.photo
        old_onion = self.onion_photo
        old_display = self._display_photo
        old_display_onion = self._display_onion
        self.photo = None
        self.onion_photo = None
        self.photo_path = None
        self.onion_path = None
        self.native_w = 0
        self.native_h = 0
        self._display_scale = 0.0
        self._display_photo = None
        self._display_onion = None
        self._display_cache.clear()
        self._last_viewport_key = None
        self._pending_anchor = None
        self.itemconfigure(self._image_item, image="", state="hidden")
        self.itemconfigure(self._onion_item, image="", state="hidden")
        self.itemconfigure(
            self._text_item, text=text, state="normal"
        )
        self._redraw()
        self._notify_zoom()
        del old_photo, old_onion, old_display, old_display_onion

    def set_photo(self, photo: tk.PhotoImage, reset: bool = False,
                  source_path: Path | None = None,
                  fast: bool = False,
                  keep_native: bool = False,
                  native: tuple[int, int] | None = None) -> None:
        old_photo = self.photo
        old_display = self._display_photo
        fast_changed = (
            fast and old_photo is not None
            and old_photo.width() == photo.width()
            and old_photo.height() == photo.height()
            and abs(self.zoom - 1.0) < 0.01
            and abs(self.pan_x) < 0.5 and abs(self.pan_y) < 0.5
        )
        old_size = (
            (old_photo.width(), old_photo.height())
            if old_photo is not None else None
        )
        new_size = (photo.width(), photo.height())
        self.photo = photo
        self.photo_path = Path(source_path) if source_path else None
        if native is not None and native[0] > 0 and native[1] > 0:
            new_native = (int(native[0]), int(native[1]))
        elif keep_native and self.native_w > 0 and self.native_h > 0:
            new_native = (self.native_w, self.native_h)
        else:
            new_native = new_size
        native_changed = new_native != (self.native_w, self.native_h)
        self.native_w, self.native_h = new_native
        keep_anchor = keep_native or native is not None
        if not keep_anchor:
            self._pending_anchor = None
        if reset:
            self.zoom = 1.0
            self.pan_x = 0.0
            self.pan_y = 0.0
            self._pending_anchor = None
        self.itemconfigure(self._text_item, text="", state="hidden")
        if fast_changed:
            # 同尺寸位图（如播放适配帧）替换：按真实显示比例居中 1:1 显示
            self._display_scale = photo.width() / max(1, self.native_w)
            dx = (self.winfo_width() - photo.width()) / 2
            dy = (self.winfo_height() - photo.height()) / 2
            self.itemconfigure(
                self._image_item, image=photo, state="normal"
            )
            self.coords(self._image_item, dx, dy)
            self.tag_raise(self._image_item)
            self._display_photo = None
            self._display_cache.clear()
        else:
            if not fast:
                # 缓存按 photo 的 id 索引，换图后 id 可能被复用，整图替换时清掉
                self._display_cache.clear()
            self._fast_render = bool(fast)
            try:
                self._redraw()
            finally:
                self._fast_render = False
            if keep_native and self._pending_anchor is not None:
                # 高清位图到达：此时真实显示比例才变成请求的比例，用它重新对齐锚点
                self._apply_pending_anchor()
        if reset or old_size != new_size or native_changed:
            self._notify_zoom()
        del old_photo, old_display

    def set_photo_keep_view(self, photo: tk.PhotoImage,
                            source_path: Path | None = None,
                            native: tuple[int, int] | None = None) -> None:
        """替换成高清源，但保持当前显示尺寸、缩放和位置不变。"""
        self.set_photo(
            photo, reset=False, source_path=source_path,
            fast=False, keep_native=True, native=native,
        )

    def set_photo_fast(self, photo: tk.PhotoImage,
                       source_path: Path | None = None) -> None:
        """播放时直接显示当前帧；缩放/平移状态沿用上次结果。"""
        self.photo = photo
        self.photo_path = Path(source_path) if source_path else None
        self._pending_anchor = None
        self.native_w = photo.width()
        self.native_h = photo.height()
        self.itemconfigure(self._text_item, state="hidden")
        width = max(1, self.winfo_width())
        height = max(1, self.winfo_height())
        fit = max(0.0001, self._fit_scale())
        scale = fit * self.zoom
        iw = max(1, int(round(photo.width() * scale)))
        ih = max(1, int(round(photo.height() * scale)))
        # 只有当这帧本身就是按当前显示尺寸预渲染的（适配帧）时才能原样贴出；
        # 否则走播放专用的快速路径，画面才会和视口对齐。
        native_matches = (
            abs(iw - photo.width()) <= 1 and abs(ih - photo.height()) <= 1
        )
        if (native_matches
                and abs(self.pan_x) < 0.5 and abs(self.pan_y) < 0.5):
            self.itemconfigure(self._image_item, image=photo, state="normal")
            self.coords(self._image_item, (width - iw) / 2, (height - ih) / 2)
            self._display_scale = scale
            self._display_photo = None
        else:
            self.set_photo(photo, source_path=source_path, fast=True)
        self.tag_raise(self._image_item)

    def set_onion(self, photo: tk.PhotoImage | None,
                  source_path: Path | None = None,
                  fast: bool = False) -> None:
        old_onion = self.onion_photo
        old_display = self._display_onion
        self.onion_photo = photo
        self.onion_path = Path(source_path) if source_path else None
        if photo is None:
            self._display_onion = None
            self.itemconfigure(self._onion_item, image="", state="hidden")
        self._redraw()
        del old_onion, old_display

    def set_checker(self, enabled: bool) -> None:
        self.show_checker = bool(enabled)
        self._redraw()

    def reset_view(self) -> None:
        self.fit_to_window()

    def fit_to_window(self) -> None:
        self.zoom = 1.0
        self.pan_x = 0.0
        self.pan_y = 0.0
        self._pending_anchor = None
        self._redraw()
        self._notify_zoom()

    def actual_size(self) -> None:
        if self.photo is None:
            return
        self._notify_zoom_start()
        fit = self._fit_scale()
        if fit <= 0:
            return
        self.zoom = max(0.2, min(8.0, 1.0 / fit))
        self.pan_x = 0.0
        self.pan_y = 0.0
        self._pending_anchor = None
        self._redraw()
        self._notify_zoom()

    def zoom_in(self) -> None:
        x, y = self._zoom_anchor()
        self.zoom_at(1.25, x, y)

    def zoom_out(self) -> None:
        x, y = self._zoom_anchor()
        self.zoom_at(1 / 1.25, x, y)

    def _track_pointer(self, event) -> None:
        self._pointer = (event.x, event.y)

    def _zoom_anchor(self) -> tuple[float, float]:
        width = max(1, self.winfo_width())
        height = max(1, self.winfo_height())
        if self._pointer is not None:
            x, y = self._pointer
            if 0 <= x <= width and 0 <= y <= height:
                return float(x), float(y)
        return width / 2, height / 2

    def zoom_at(self, factor: float,
                anchor_x: float | None = None,
                anchor_y: float | None = None) -> None:
        if self.photo is None:
            return
        self._notify_zoom_start()
        fit = self._fit_scale()
        old_scale = self._display_scale or fit * self.zoom
        width = max(1, self.winfo_width())
        height = max(1, self.winfo_height())
        image_x = image_y = 0.0
        anchored = (
            old_scale > 0 and anchor_x is not None and anchor_y is not None
        )
        if anchored:
            image_x = (anchor_x - width / 2 - self.pan_x) / old_scale
            image_y = (anchor_y - height / 2 - self.pan_y) / old_scale
        self.zoom = max(0.2, min(8.0, self.zoom * factor))
        # 位图始终按 1:1 显示，缩放后的高清位图异步渲染好再替换进来；
        # 真实显示比例要等新位图到达才变化，先把缩放锚点记下来。
        self._pending_anchor = (
            (float(anchor_x), float(anchor_y), image_x, image_y)
            if anchored else None
        )
        self._redraw()
        self._notify_zoom()

    def zoom_percent(self) -> int | None:
        if self.photo is None:
            return None
        if self._display_scale > 0:
            return max(1, int(round(self._display_scale * 100)))
        return max(1, int(round(self._fit_scale() * self.zoom * 100)))

    def _notify_zoom(self) -> None:
        if self.on_zoom is not None:
            self.on_zoom(self.zoom_percent())

    def _notify_zoom_start(self) -> None:
        if self.on_zoom_start is not None:
            self.on_zoom_start()

    def _apply_pending_anchor(self) -> None:
        pending = self._pending_anchor
        self._pending_anchor = None
        if pending is None or self.photo is None or self._display_scale <= 0:
            return
        ax, ay, image_x, image_y = pending
        width = max(1, self.winfo_width())
        height = max(1, self.winfo_height())
        new_scale = self._display_scale
        self.pan_x = ax - width / 2 - image_x * new_scale
        self.pan_y = ay - height / 2 - image_y * new_scale
        self._redraw()

    def _on_configure(self, _event=None) -> None:
        self._pending_anchor = None
        self._redraw()
        self._notify_zoom()

    def _fit_scale(self) -> float:
        if self.photo is None:
            return 1.0
        available_w = max(40, self.winfo_width() - 8)
        available_h = max(40, self.winfo_height() - 8)
        iw = max(1, self.native_w or self.photo.width())
        ih = max(1, self.native_h or self.photo.height())
        return min(1.0, available_w / iw, available_h / ih)

    def _render_viewport(self, photo: tk.PhotoImage,
                         native_w: int, native_h: int,
                         scale: float, width: int, height: int,
                         pan_x: float, pan_y: float
                         ) -> tuple[tk.PhotoImage | None, float, float, float]:
        """只裁剪并 1:1 显示当前画布可见区域。

        Tk 的 photo copy 只有最近邻的整数 zoom / subsample；两者组合是先把源像素
        抽样、再放大，任意非整数比例都会出现大块马赛克。这里始终按位图原始像素
        1:1 贴出，缩放所需的高质量位图由上层按目标显示尺寸（矢量重渲染或
        Lanczos 适配帧）异步替换进来。
        """
        nw = max(1, native_w)
        nh = max(1, native_h)
        if scale <= 0 or photo.width() <= 0 or photo.height() <= 0:
            return None, 0, 0, scale
        fx = photo.width() / nw
        fy = photo.height() / nh
        actual_scale = fx
        ox = width / 2 + pan_x - nw * actual_scale / 2
        oy = height / 2 + pan_y - nh * fy / 2
        lx1 = max(0.0, -ox / actual_scale)
        ly1 = max(0.0, -oy / max(0.0001, fy))
        lx2 = min(float(nw), (width - ox) / actual_scale)
        ly2 = min(float(nh), (height - oy) / max(0.0001, fy))
        if lx2 <= lx1 or ly2 <= ly1:
            return None, 0, 0, actual_scale
        sx1 = max(0, int(math.floor(lx1 * fx)))
        sy1 = max(0, int(math.floor(ly1 * fy)))
        sx2 = min(photo.width(), int(math.ceil(lx2 * fx)))
        sy2 = min(photo.height(), int(math.ceil(ly2 * fy)))
        cw = sx2 - sx1
        ch = sy2 - sy1
        if cw <= 0 or ch <= 0:
            return None, 0, 0, actual_scale
        if sx1 == 0 and sy1 == 0 and cw == photo.width() and ch == photo.height():
            return photo, ox, oy, actual_scale
        dx = ox + sx1
        dy = oy + sy1
        cache_key = (id(photo), sx1, sy1, sx2, sy2)
        dest = self._display_cache.get(cache_key)
        if dest is not None:
            return dest, dx, dy, actual_scale
        dest = tk.PhotoImage(width=cw, height=ch)
        try:
            self.tk.call(
                str(dest), "copy", str(photo),
                "-from", sx1, sy1, sx2, sy2,
                "-to", 0, 0,
            )
        except tk.TclError:
            return None, 0, 0, actual_scale
        if len(self._display_cache) > 8:
            self._display_cache.clear()
        self._display_cache[cache_key] = dest
        return dest, dx, dy, actual_scale

    def display_target_size(self) -> tuple[int, int]:
        if self.photo is None:
            return 0, 0
        # 逻辑目标比例：位图始终 1:1 显示，实际显示比例由送达的位图决定，
        # 不能反过来用 _display_scale 算目标，否则请求尺寸会跟着旧位图漂移。
        scale = self._fit_scale() * self.zoom
        return (
            max(1, int(round((self.native_w or self.photo.width()) * scale))),
            max(1, int(round((self.native_h or self.photo.height()) * scale))),
        )

    def _draw_checker(self, enabled: bool) -> None:
        width = max(1, self.winfo_width())
        height = max(1, self.winfo_height())
        show = bool(enabled and self.photo is not None)
        key = (show, width, height)
        if key == self._checker_key:
            return
        if not show:
            self._checker_key = key
            self._clear_checker()
            self.configure(bg="#242424")
            return
        photo = self._checker_cache.get((width, height))
        if photo is None:
            if self._checker_item is not None:
                # 画布尺寸变化：旧贴图先留着，等尺寸稳定后再重建，避免拖动
                # 窗口时每个 Configure 都重建整张贴图。
                self._schedule_checker_rebuild()
                return
            photo = self._build_checker_photo(width, height)
        self._apply_checker(photo, key)

    def _clear_checker(self) -> None:
        if self._checker_item is not None:
            self.delete("checker")
            self._checker_item = None

    def _build_checker_photo(self, width: int, height: int) -> tk.PhotoImage:
        cache = PreviewView._checker_cache
        cached = cache.get((width, height))
        if cached is not None:
            return cached
        size = self.CHECKER_SIZE
        tw = 2 * size
        tile = tk.PhotoImage(width=tw, height=tw)
        tile.put(self.CHECKER_LIGHT, to=(0, 0, size, size))
        tile.put(self.CHECKER_DARK, to=(size, 0, tw, size))
        tile.put(self.CHECKER_DARK, to=(0, size, size, tw))
        tile.put(self.CHECKER_LIGHT, to=(size, size, tw, tw))
        photo = tk.PhotoImage(width=width, height=height)
        y = 0
        while y < height:
            h = min(tw, height - y)
            photo.tk.call(
                str(photo), "copy", str(tile),
                "-from", 0, 0, tw, h, "-to", 0, y,
            )
            x = tw
            while x < width:
                w = min(x, width - x)
                photo.tk.call(
                    str(photo), "copy", str(photo),
                    "-from", 0, y, w, y + h, "-to", x, y,
                )
                x += w
            y += h
        if len(cache) >= self._CHECKER_CACHE_MAX:
            cache.pop(next(iter(cache)), None)
        cache[(width, height)] = photo
        return photo

    def _apply_checker(self, photo: tk.PhotoImage,
                       key: tuple[bool, int, int]) -> None:
        self._checker_key = key
        self.configure(bg=self.CHECKER_DARK)
        if self._checker_item is None:
            self._checker_item = self.create_image(
                0, 0, anchor="nw", image=photo, tags=("checker",),
            )
        else:
            self.itemconfigure(self._checker_item, image=photo, state="normal")
        self.tag_lower("checker")

    def _schedule_checker_rebuild(self) -> None:
        # 每次尺寸变化都重新计时：拖动窗口期间沿用旧贴图，停稳后再重建一次。
        if self._checker_after_id is not None:
            try:
                self.after_cancel(self._checker_after_id)
            except Exception:
                pass
        self._checker_after_id = self.after(140, self._rebuild_checker)

    def _rebuild_checker(self) -> None:
        self._checker_after_id = None
        if not self.show_checker or self.photo is None:
            return
        width = max(1, self.winfo_width())
        height = max(1, self.winfo_height())
        key = (True, width, height)
        if key == self._checker_key:
            return
        photo = self._build_checker_photo(width, height)
        self._apply_checker(photo, key)

    def _redraw(self) -> None:
        width = max(1, self.winfo_width())
        height = max(1, self.winfo_height())
        if self.photo is None:
            old_display = self._display_photo
            old_display_onion = self._display_onion
            self._display_photo = None
            self._display_onion = None
            self._display_scale = 0.0
            self._draw_checker(False)
            self.itemconfigure(self._image_item, image="", state="hidden")
            self.itemconfigure(self._onion_item, image="", state="hidden")
            self.coords(self._text_item, width / 2, height / 2)
            self.itemconfigure(self._text_item, state="normal")
            del old_display, old_display_onion
            return

        self._draw_checker(self.show_checker)
        fit = self._fit_scale()
        scale = fit * self.zoom
        iw = max(1, self.native_w or self.photo.width())
        ih = max(1, self.native_h or self.photo.height())
        old_display = self._display_photo
        display, dx, dy, actual_scale = self._render_viewport(
            self.photo, iw, ih, scale, width, height,
            self.pan_x, self.pan_y,
        )
        self._display_scale = actual_scale
        if display is not None:
            self._display_photo = display
            self.coords(self._image_item, dx, dy)
            self.itemconfigure(self._image_item, image=display, state="normal")
        else:
            self._display_photo = None
            self.itemconfigure(self._image_item, image="", state="hidden")

        old_display_onion = self._display_onion
        onion_display = None
        onion_dx = onion_dy = 0
        if self.onion_photo is not None:
            onion_display, onion_dx, onion_dy, _ = self._render_viewport(
                self.onion_photo, iw, ih, scale, width, height,
                self.pan_x, self.pan_y,
            )
        if onion_display is not None:
            self._display_onion = onion_display
            self.coords(self._onion_item, onion_dx, onion_dy)
            self.itemconfigure(
                self._onion_item, image=onion_display, state="normal"
            )
        else:
            self._display_onion = None
            self.itemconfigure(self._onion_item, image="", state="hidden")
        self.itemconfigure(self._text_item, state="hidden")
        self.tag_raise(self._onion_item)
        self.tag_raise(self._image_item)
        del old_display, old_display_onion

    def _start_pan(self, event) -> None:
        if self.photo is not None:
            self._pending_anchor = None
            self._drag_start = (event.x, event.y, self.pan_x, self.pan_y)
            self.configure(cursor="fleur")

    def _drag_pan(self, event) -> None:
        if self.photo is None or self._drag_start is None:
            return
        x0, y0, px, py = self._drag_start
        self.pan_x = px + event.x - x0
        self.pan_y = py + event.y - y0
        self._redraw()

    def _end_pan(self, _event=None) -> None:
        self._drag_start = None
        self.configure(cursor="")

    def _on_wheel(self, event) -> str:
        if self.photo is None or not event.delta:
            return "break"
        # 用根坐标换算画布内坐标，避免不同 Tk/Windows 版本下
        # MouseWheel 事件的 x/y 参照不一致。
        x = self.winfo_pointerx() - self.winfo_rootx()
        y = self.winfo_pointery() - self.winfo_rooty()
        self._pointer = (x, y)
        factor = 1.2 if event.delta > 0 else 1 / 1.2
        self.zoom_at(factor, x, y)
        return "break"


class App(tk.Tk):
    def __init__(self):
        super().__init__()
        set_dpi_awareness()
        self.title(f"{APP_TITLE} v{APP_VERSION}")
        apply_window_icon(self)
        screen_w = self.winfo_screenwidth()
        screen_h = self.winfo_screenheight()
        win_w = min(1420, max(1024, screen_w - 80))
        win_h = min(900, max(650, screen_h - 100))
        self.geometry(f"{win_w}x{win_h}")
        self.minsize(
            min(1120, max(960, screen_w - 140)),
            min(720, max(620, screen_h - 140)),
        )

        self.cfg = Config()
        self._apply_saved_geometry(screen_w, screen_h)
        self.tool = Toolchain(self.cfg)
        self.events: queue.Queue = queue.Queue()

        self.jobs: dict[str, SwfJob] = {}
        self.job_order: list[SwfJob] = []
        self.current_job: SwfJob | None = None
        self.current_anim: SpriteAnimation | None = None
        self.current_frame_index = 0
        self.current_native = (0, 0)
        self.frame_overview = None
        self.favorites_path = BASE_DIR / "favorites.json"
        self.favorites: list[dict] = self._load_favorites()
        self.presets: dict[str, dict] = self._load_presets()

        self.filter_var = tk.StringVar()
        self.show_unnamed_var = tk.BooleanVar(value=False)
        self.reuse_cache_var = tk.BooleanVar(value=True)
        self.out_dir_var = tk.StringVar(value=str(self.cfg.get("output_dir")))
        self.source_mode_var = tk.BooleanVar(
            value=str(self.cfg.get("output_mode", "source")) == "source"
        )
        self.source_subdir_var = tk.StringVar(
            value=str(self.cfg.get("source_subdir", "导出") or "导出")
        )
        self.output_hint_var = tk.StringVar(value="输出位置：资源所在目录/导出")
        self.size_var = tk.StringVar(value=str(self.cfg.get("target_size")))
        self.custom_size_var = tk.StringVar(value=str(self.cfg.get("target_size")))
        if str(self.cfg.get("target_size")) not in ("2048", "4096", "6000", "8192"):
            self.size_var.set("自定义")
        crop_mode = str(self.cfg.get("crop_mode", "raw"))
        if crop_mode not in CROP_MODE_LABELS:
            crop_mode = "raw"
        self.crop_mode_var = tk.StringVar(value=CROP_MODE_LABELS[crop_mode])
        self.export_filters_var = tk.BooleanVar(value=True)
        self.frame_var = tk.IntVar(value=1)
        self.frame_scale_var = tk.DoubleVar(value=1)
        self.status_var = tk.StringVar(value="就绪")
        self.topmost_var = tk.BooleanVar(
            value=bool(self.cfg.get("window_topmost", False))
        )
        self.compact_var = tk.BooleanVar(
            value=bool(self.cfg.get("compact_mode", False))
        )
        self.export_after_var = tk.StringVar(
            value=EXPORT_AFTER_LABELS.get(
                str(self.cfg.get("export_after", "none")), "不处理"
            )
        )

        self.preview_token = 0
        self.preview_exact_seq = -1
        self.preview_uses_playback = False
        # 当前显示的位图身份 (动画路径字符串, 帧序号, 是否精确预览)，用于判断是否要重新高清渲染
        self.preview_shown: tuple[str, int, bool] | None = None
        self.hd_seq = 0
        self.hd_after = None
        self.hd_key = None
        self._preview_after = None
        # 当前动画的裁剪框记忆：(动画路径, 帧数, 裁剪框)；播放帧重建期间
        # 裁剪元数据会短暂缺失，用记忆值保持预览基准稳定。
        self._crop_cache: tuple[tuple[str, int], tuple[int, int, int, int]] | None = None
        self.play_frames: list[tk.PhotoImage] = []
        self.play_fit_frames: list[tk.PhotoImage] = []
        self.play_fit_paths: list[str] = []
        self.play_fit_anim: Path | None = None
        self.play_fit_size: tuple[int, int] | None = None
        self.play_fit_busy_size: tuple[int, int] | None = None
        self.play_fit_failed_size: tuple[int, int] | None = None
        self.play_fit_stop = threading.Event()
        self.play_ready = False
        self.play_anim_path: Path | None = None
        self.playing = False
        self.play_requested = False
        self._play_after = None
        self.play_interval = 41
        # 播放按绝对时间排程：每帧的开始时刻 = 基准 + n × 间隔，
        # 不把上一帧的耗时逐帧累积成漂移。
        self._play_deadline: float | None = None
        self.play_request_edge: float | None = None
        self._play_fit_after: str | None = None
        self._play_recheck_after: str | None = None
        self.playback_stop = threading.Event()
        self.playback_worker: PlaybackWorker | None = None
        self.play_paths: list[str] = []
        self.onion_token = 0
        self.onion_after = None
        self.onion_photo = None
        self._onion_prefetch_q: queue.Queue = queue.Queue(maxsize=32)
        self._onion_prefetch_seen: set[str] = set()
        self._onion_prefetch_thread: threading.Thread | None = None
        self.loop_var = tk.BooleanVar(value=True)
        self.checker_var = tk.BooleanVar(value=True)
        self.onion_var = tk.BooleanVar(value=False)
        self.keep_zoom_play_var = tk.BooleanVar(value=False)
        self.range_enabled_var = tk.BooleanVar(value=False)
        self.range_start_var = tk.IntVar(value=1)
        self.range_end_var = tk.IntVar(value=1)
        self._syncing_range = False
        self._syncing_frame = False
        self.busy = False
        self.stop_event = threading.Event()
        self.worker: threading.Thread | None = None
        self.pending_manifests: list[tuple[Path, dict]] | None = None
        self.pending_quick_action: tuple[str, Path] | None = None
        self.material_dialog: MaterialDownloadDialog | None = None
        self._cover_pipeline: dict | None = None
        self._pending_auto_extract: list[SwfJob] | None = None
        self._auto_locate_after_extract: SwfJob | None = None
        self._last_export_outputs: list[Path] = []
        self._pane_left = None
        self._pane_middle = None

        self._build_style()
        self._build_menu()
        self._build_ui()
        self._on_size_changed()
        self.preview_manager = PreviewManager(self, self.tool, Path(self.cfg.get("cache_dir")))
        self.exact_manager = PreviewManager(self, self.tool, Path(self.cfg.get("cache_dir")))
        self.hd_manager = PreviewManager(self, self.tool, Path(self.cfg.get("cache_dir")))
        self.hd_seq = 0
        self.hd_after = None
        self.hd_key = None

        self.filter_var.trace_add("write", lambda *_: self.refresh_animations())
        self.size_var.trace_add("write", lambda *_: self._on_size_changed())
        self.protocol("WM_DELETE_WINDOW", self.on_close)
        self.after(100, self.poll_events)
        self._probe_tools_async()
        self.refresh_queue_summary()
        self._update_favorites_button()
        self._update_favorite_button()
        self._dropped_paths: list[list[str]] = []
        self._drop_lock = threading.Lock()
        self._setup_drag_drop()
        self.after(150, self._poll_dropped_paths)
        self.after(800, self._offer_restore_queue)
        self.cache_dialog: CacheDialog | None = None
        self.after(1200, self._startup_cache_cleanup)
        if self.topmost_var.get():
            self.after(250, self._on_topmost_toggle)

    # -- 缓存自动清理 ---------------------------------------------------

    def _cache_policy(self) -> tuple[int, int]:
        try:
            max_mb = max(0, int(self.cfg.get("cache_max_mb", CACHE_AUTO_MAX_MB)))
        except Exception:
            max_mb = CACHE_AUTO_MAX_MB
        try:
            max_days = max(0, int(self.cfg.get("cache_max_age_days", CACHE_AUTO_MAX_AGE_DAYS)))
        except Exception:
            max_days = CACHE_AUTO_MAX_AGE_DAYS
        return max_mb, max_days

    def _startup_cache_cleanup(self) -> None:
        """启动后在后台线程按上限回收可再生缓存，不阻塞界面。"""
        max_mb, max_days = self._cache_policy()
        if max_mb <= 0 and max_days <= 0:
            return
        root = Path(self.cfg.get("cache_dir"))

        def worker():
            try:
                stats = cleanup_cache(root, max_mb, max_days)
            except Exception:
                return
            if stats["removed_files"]:
                self.post(("cache_cleaned", stats, True))

        threading.Thread(target=worker, daemon=True, name="cache-cleanup").start()

    def _on_cache_cleaned(self, stats: dict, auto: bool) -> None:
        if stats.get("removed_files"):
            prefix = "已自动清理缓存" if auto else "缓存清理完成"
            self.log(
                f"{prefix}：删除 {stats['removed_files']} 个文件，释放 "
                f"{human_size(stats['removed_bytes'])}，剩余 "
                f"{human_size(stats['remaining_bytes'])}"
            )
        elif not auto:
            self.log("缓存清理完成：没有可回收的文件")
        dialog = getattr(self, "cache_dialog", None)
        if dialog is not None:
            try:
                if dialog.winfo_exists():
                    dialog.refresh()
            except tk.TclError:
                pass
        self.status_var.set(
            f"已自动释放缓存 {human_size(stats['removed_bytes'])}" if auto else "缓存清理完成"
        )

    def _apply_saved_geometry(self, screen_w: int, screen_h: int) -> None:
        saved = str(self.cfg.get("window_geometry") or "").strip()
        if not saved:
            return
        m = re.match(r"^(\d+)x(\d+)([+-]\d+)([+-]\d+)$", saved)
        if not m:
            return
        try:
            w, h, x, y = (int(v) for v in m.groups())
        except Exception:
            return
        min_w = min(1120, max(960, screen_w - 140))
        min_h = min(720, max(620, screen_h - 140))
        w = max(min_w, min(w, screen_w))
        h = max(min_h, min(h, screen_h))
        if x > screen_w - 120 or x < -w + 120:
            x = max(0, (screen_w - w) // 2)
        if y > screen_h - 80 or y < 0:
            y = max(0, (screen_h - h) // 2)
        self.geometry(f"{w}x{h}+{x}+{y}")

    # -- 拖拽导入 -----------------------------------------------------

    def _setup_drag_drop(self) -> None:
        if sys.platform != "win32":
            return
        try:
            self.update_idletasks()
            user32 = ctypes.windll.user32
            shell32 = ctypes.windll.shell32
            hwnd = None
            try:
                frame = self.wm_frame()
                if frame:
                    hwnd = int(frame, 16)
            except Exception:
                hwnd = None
            if not hwnd:
                hwnd = user32.GetParent(self.winfo_id()) or self.winfo_id()
            if not hwnd:
                return
            shell32.DragAcceptFiles(ctypes.c_void_p(hwnd), True)
            # 以管理员身份运行时允许拖放消息通过 UIPI
            for msg_id in (0x0233, 0x0049):
                try:
                    user32.ChangeWindowMessageFilterEx(
                        ctypes.c_void_p(hwnd), msg_id, 1, None
                    )
                except Exception:
                    pass
            WNDPROC = ctypes.WINFUNCTYPE(
                ctypes.c_ssize_t, ctypes.c_void_p, ctypes.c_uint,
                ctypes.c_size_t, ctypes.c_ssize_t,
            )
            user32.CallWindowProcW.argtypes = [
                ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint,
                ctypes.c_size_t, ctypes.c_ssize_t,
            ]
            user32.CallWindowProcW.restype = ctypes.c_ssize_t
            if ctypes.sizeof(ctypes.c_void_p) >= 8:
                getter = user32.GetWindowLongPtrW
                setter = user32.SetWindowLongPtrW
            else:
                getter = user32.GetWindowLongW
                setter = user32.SetWindowLongW
            getter.argtypes = [ctypes.c_void_p, ctypes.c_int]
            getter.restype = ctypes.c_void_p
            setter.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_void_p]
            setter.restype = ctypes.c_void_p
            old_proc = getter(ctypes.c_void_p(hwnd), -4)
            if not old_proc:
                return

            def _wndproc(h, msg, wparam, lparam):
                if msg == 0x0233:  # WM_DROPFILES
                    try:
                        self._handle_drop_files(wparam)
                    except Exception:
                        pass
                    return 0
                return user32.CallWindowProcW(
                    ctypes.c_void_p(old_proc), ctypes.c_void_p(h),
                    msg, wparam, lparam,
                )

            self._drag_wndproc = WNDPROC(_wndproc)
            self._drag_old_proc = old_proc
            self._drag_hwnd = hwnd
            setter(ctypes.c_void_p(hwnd), -4,
                   ctypes.cast(self._drag_wndproc, ctypes.c_void_p))
        except Exception:
            pass

    def _handle_drop_files(self, hdrop) -> None:
        if not hdrop:
            return
        shell32 = ctypes.windll.shell32
        shell32.DragQueryFileW.argtypes = [
            ctypes.c_void_p, ctypes.c_uint, ctypes.c_wchar_p, ctypes.c_uint,
        ]
        shell32.DragQueryFileW.restype = ctypes.c_uint
        shell32.DragFinish.argtypes = [ctypes.c_void_p]
        paths: list[str] = []
        try:
            count = shell32.DragQueryFileW(
                ctypes.c_void_p(hdrop), 0xFFFFFFFF, None, 0
            )
            for index in range(min(int(count), 2000)):
                length = shell32.DragQueryFileW(
                    ctypes.c_void_p(hdrop), index, None, 0
                )
                if length <= 0:
                    continue
                buf = ctypes.create_unicode_buffer(length + 1)
                shell32.DragQueryFileW(
                    ctypes.c_void_p(hdrop), index, buf, length + 1
                )
                if buf.value:
                    paths.append(buf.value)
        finally:
            shell32.DragFinish(ctypes.c_void_p(hdrop))
        if paths:
            with self._drop_lock:
                self._dropped_paths.append(paths)

    def _poll_dropped_paths(self) -> None:
        try:
            if not self.winfo_exists():
                return
        except Exception:
            return
        pending: list[list[str]] = []
        with self._drop_lock:
            if self._dropped_paths:
                pending = self._dropped_paths[:]
                self._dropped_paths.clear()
        for paths in pending:
            try:
                self.import_dropped_paths(paths)
            except Exception:
                pass
        try:
            self.after(150, self._poll_dropped_paths)
        except Exception:
            pass

    def import_dropped_paths(self, paths: list[str]) -> None:
        if self.busy:
            self.log("正在处理任务，拖入的文件暂未导入，请完成后再拖一次")
            self.status_var.set("正在处理任务，暂时无法导入拖入的文件")
            return
        files: list[Path] = []
        for raw in paths:
            p = Path(raw)
            try:
                if p.is_dir():
                    if p.suffix.lower() == ".xfl" and (p / "DOMDocument.xml").is_file():
                        files.append(p.resolve())
                        continue
                    for q in p.rglob("*"):
                        try:
                            if q.is_file() and q.suffix.lower() in (".swf", ".fla"):
                                files.append(q.resolve())
                            elif (q.is_dir() and q.suffix.lower() == ".xfl"
                                  and (q / "DOMDocument.xml").is_file()):
                                files.append(q.resolve())
                        except OSError:
                            continue
                elif p.is_file() and p.suffix.lower() in (".swf", ".fla"):
                    files.append(p.resolve())
            except OSError:
                continue
        unique: list[Path] = []
        seen: set[str] = set()
        for f in files:
            key = str(f)
            if key not in seen:
                seen.add(key)
                unique.append(f)
        if not unique:
            self.log("拖入的内容里没有 SWF / FLA / XFL")
            self.status_var.set("拖入的内容里没有 SWF / FLA / XFL")
            return
        added: list[Path] = []
        for f in unique:
            if str(f) in self.jobs:
                continue
            self.add_job(f)
            added.append(f)
        if added:
            self.log(f"拖拽导入 {len(added)} 个 SWF / FLA / XFL")
            self.refresh_queue_summary()
            try:
                first = str(added[0])
                self.queue_tree.selection_set(first)
                self.queue_tree.focus(first)
                self.queue_tree.see(first)
            except Exception:
                pass
        else:
            self.log("拖入的文件已经在队列中")
            self.status_var.set("拖入的文件已经在队列中")

    # -- 基础 ---------------------------------------------------------

    def post(self, event) -> None:
        self.events.put(event)

    def _build_style(self) -> None:
        style = ttk.Style(self)
        try:
            style.theme_use("clam")
        except Exception:
            pass
        default_font = ("Microsoft YaHei UI", 9)
        bold_font = ("Microsoft YaHei UI", 9, "bold")
        self.option_add("*Font", default_font)
        try:
            self.configure(bg=UI_BG)
        except Exception:
            pass
        style.configure(
            ".", font=default_font, background=UI_BG, foreground=UI_TEXT,
            bordercolor=UI_BORDER, focuscolor=UI_ACCENT,
            troughcolor="#e3e9f3", selectbackground=UI_ACCENT_SOFT,
            selectforeground=UI_TEXT,
        )
        style.configure("TFrame", background=UI_BG)
        style.configure("Card.TFrame", background=UI_SURFACE)
        style.configure("Header.TFrame", background=UI_SURFACE)
        style.configure(
            "TLabel", background=UI_BG, foreground=UI_TEXT,
        )
        style.configure(
            "Muted.TLabel", background=UI_BG, foreground=UI_MUTED,
        )
        style.configure(
            "Faint.TLabel", background=UI_BG, foreground=UI_FAINT,
        )
        style.configure(
            "Section.TLabel", background=UI_BG, foreground=UI_TEXT,
            font=("Microsoft YaHei UI", 10, "bold"),
        )
        style.configure(
            "CardTitle.TLabel", background=UI_SURFACE, foreground=UI_TEXT,
            font=("Microsoft YaHei UI", 10, "bold"),
        )
        style.configure(
            "HeaderTitle.TLabel", background=UI_SURFACE, foreground=UI_TEXT,
            font=("Microsoft YaHei UI", 14, "bold"),
        )
        style.configure(
            "HeaderSub.TLabel", background=UI_SURFACE, foreground=UI_MUTED,
        )
        style.configure(
            "Status.TLabel", background=UI_BG, foreground=UI_MUTED,
        )
        style.configure(
            "TLabelframe", background=UI_BG, bordercolor=UI_BORDER,
            lightcolor=UI_BORDER, darkcolor=UI_BORDER, relief="solid",
            borderwidth=1, padding=8,
        )
        style.configure(
            "TLabelframe.Label", background=UI_BG, foreground=UI_MUTED,
            font=bold_font,
        )
        style.configure(
            "Card.TLabelframe", background=UI_SURFACE, bordercolor=UI_BORDER,
            lightcolor=UI_BORDER, darkcolor=UI_BORDER, relief="solid",
            borderwidth=1, padding=8,
        )
        style.configure(
            "Card.TLabelframe.Label", background=UI_SURFACE,
            foreground=UI_MUTED, font=bold_font,
        )

        style.configure(
            "TButton", background=UI_SURFACE, foreground=UI_TEXT,
            bordercolor=UI_BORDER, lightcolor=UI_SURFACE,
            darkcolor=UI_BORDER, relief="flat", padding=(11, 5),
            font=default_font, focusthickness=0,
        )
        style.map(
            "TButton",
            background=[
                ("disabled", "#f1f3f7"),
                ("pressed", "#e2e8f3"),
                ("active", UI_SURFACE_ALT),
            ],
            foreground=[("disabled", UI_FAINT)],
            bordercolor=[
                ("disabled", "#e6ebf2"),
                ("active", "#b9c6da"),
            ],
        )
        style.configure(
            "Accent.TButton", background=UI_ACCENT, foreground=UI_ACCENT_INK,
            bordercolor=UI_ACCENT, lightcolor=UI_ACCENT,
            darkcolor=UI_ACCENT_PRESSED, relief="flat", padding=(14, 6),
            font=bold_font, focusthickness=0,
        )
        style.map(
            "Accent.TButton",
            background=[
                ("disabled", "#b9e8fb"),
                ("pressed", UI_ACCENT_PRESSED),
                ("active", UI_ACCENT_HOVER),
            ],
            foreground=[("disabled", "#5b7a8a")],
            bordercolor=[
                ("disabled", "#b9e8fb"),
                ("active", UI_ACCENT_HOVER),
            ],
        )
        style.configure(
            "Soft.TButton", background=UI_ACCENT_SOFT, foreground=UI_ACCENT_TEXT,
            bordercolor=UI_ACCENT_BORDER, lightcolor=UI_ACCENT_SOFT,
            darkcolor=UI_ACCENT_BORDER, relief="flat", padding=(12, 5),
            font=bold_font, focusthickness=0,
        )
        style.map(
            "Soft.TButton",
            background=[
                ("disabled", "#f1f7fa"),
                ("pressed", "#c9edff"),
                ("active", "#d7f2ff"),
            ],
            foreground=[("disabled", UI_FAINT)],
            bordercolor=[("active", UI_ACCENT)],
        )
        style.configure(
            "Danger.TButton", background=UI_DANGER_SOFT,
            foreground=UI_DANGER, bordercolor=UI_DANGER_BORDER,
            lightcolor=UI_DANGER_SOFT, darkcolor=UI_DANGER_BORDER,
            relief="flat", padding=(11, 5), focusthickness=0,
        )
        style.map(
            "Danger.TButton",
            background=[
                ("disabled", "#f7f5f5"),
                ("pressed", "#ffe1e1"),
                ("active", "#ffe8e8"),
            ],
            foreground=[("disabled", "#d7b4b4")],
        )
        style.configure(
            "Link.TButton", background=UI_BG, foreground=UI_MUTED,
            bordercolor=UI_BG, lightcolor=UI_BG, darkcolor=UI_BG,
            relief="flat", padding=(6, 2), focusthickness=0,
        )
        style.map(
            "Link.TButton",
            background=[("active", "#e8edf6"), ("pressed", "#dfe6f1")],
            foreground=[("active", UI_TEXT)],
            bordercolor=[("active", UI_BG)],
        )
        style.configure(
            "TCheckbutton", background=UI_BG, foreground=UI_TEXT,
            padding=(2, 2), focusthickness=0,
            indicatorbackground=UI_SURFACE, indicatorforeground=UI_ACCENT_TEXT,
            upperbordercolor=UI_BORDER, lowerbordercolor=UI_BORDER,
            indicatorsize=13, indicatormargin=(0, 0, 4, 0),
        )
        style.map(
            "TCheckbutton",
            background=[("active", UI_BG)],
            foreground=[("disabled", UI_FAINT)],
            indicatorbackground=[
                ("selected", UI_ACCENT_SOFT), ("disabled", "#f1f3f7"),
            ],
            indicatorforeground=[
                ("selected", UI_ACCENT_TEXT), ("disabled", UI_FAINT),
            ],
            upperbordercolor=[("selected", UI_ACCENT_BORDER)],
            lowerbordercolor=[("selected", UI_ACCENT_BORDER)],
        )
        try:
            self._check_imgs = {
                "off": make_check_indicator(self, False, False),
                "on": make_check_indicator(self, True, False),
                "off_disabled": make_check_indicator(self, False, True),
                "on_disabled": make_check_indicator(self, True, True),
            }
            style.element_create(
                "Roco.Checkbutton.indicator", "image",
                self._check_imgs["off"],
                ("selected", self._check_imgs["on"]),
                ("disabled", self._check_imgs["off_disabled"]),
                border=0, sticky="w",
            )
            style.layout("TCheckbutton", [
                ("Checkbutton.padding", {
                    "sticky": "nswe",
                    "children": [
                        ("Roco.Checkbutton.indicator", {"side": "left", "sticky": ""}),
                        ("Checkbutton.focus", {
                            "side": "left", "sticky": "w",
                            "children": [
                                ("Checkbutton.label", {"sticky": "nswe"}),
                            ],
                        }),
                    ],
                }),
            ])
        except Exception:
            pass
        style.configure(
            "TRadiobutton", background=UI_BG, foreground=UI_TEXT,
            padding=(2, 2), focusthickness=0,
        )
        style.configure(
            "TEntry", fieldbackground=UI_SURFACE, foreground=UI_TEXT,
            bordercolor=UI_BORDER, lightcolor=UI_BORDER,
            darkcolor=UI_BORDER, insertcolor=UI_TEXT, padding=(8, 5),
        )
        style.map(
            "TEntry",
            bordercolor=[("focus", UI_ACCENT)],
            lightcolor=[("focus", UI_ACCENT)],
            darkcolor=[("focus", UI_ACCENT)],
            fieldbackground=[("disabled", "#f4f6fa")],
            foreground=[("disabled", UI_FAINT)],
        )
        style.configure(
            "TCombobox", fieldbackground=UI_SURFACE, background=UI_SURFACE,
            foreground=UI_TEXT, bordercolor=UI_BORDER, lightcolor=UI_BORDER,
            darkcolor=UI_BORDER, arrowcolor=UI_MUTED, padding=(6, 4),
        )
        style.map(
            "TCombobox",
            fieldbackground=[("readonly", UI_SURFACE), ("disabled", "#f4f6fa")],
            selectbackground=[("readonly", UI_SURFACE)],
            selectforeground=[("readonly", UI_TEXT)],
            foreground=[("disabled", UI_FAINT)],
            bordercolor=[("focus", UI_ACCENT), ("active", "#b9c6da")],
            arrowcolor=[("active", UI_ACCENT_TEXT)],
        )
        style.configure(
            "TSpinbox", fieldbackground=UI_SURFACE, background=UI_SURFACE,
            foreground=UI_TEXT, bordercolor=UI_BORDER, lightcolor=UI_BORDER,
            darkcolor=UI_BORDER, arrowcolor=UI_MUTED, padding=(6, 4),
        )
        style.map(
            "TSpinbox",
            bordercolor=[("focus", UI_ACCENT)],
            arrowcolor=[("active", UI_ACCENT_TEXT)],
        )
        style.configure(
            "Treeview", background=UI_SURFACE, fieldbackground=UI_SURFACE,
            foreground=UI_TEXT, rowheight=29, relief="flat",
            bordercolor=UI_BORDER, lightcolor=UI_BORDER,
            darkcolor=UI_BORDER, borderwidth=1,
        )
        style.map(
            "Treeview",
            background=[("selected", UI_ACCENT_SOFT)],
            foreground=[("selected", UI_TEXT)],
        )
        style.configure(
            "Treeview.Heading", background="#f5f7fb",
            foreground=UI_MUTED, font=bold_font, relief="flat",
            padding=(6, 7), bordercolor=UI_BORDER,
            lightcolor="#f5f7fb", darkcolor=UI_BORDER,
        )
        style.map(
            "Treeview.Heading",
            background=[("active", "#edf1f8")],
            foreground=[("active", UI_TEXT)],
        )
        style.configure(
            "Vertical.TScrollbar", background="#cdd6e4",
            troughcolor=UI_BG, bordercolor=UI_BG, arrowcolor=UI_MUTED,
            lightcolor="#dde4ef", darkcolor="#c3cddd", gripcount=0,
            relief="flat",
        )
        style.map(
            "Vertical.TScrollbar",
            background=[("active", "#b4c0d4"), ("pressed", "#9cabc4")],
        )
        style.configure(
            "Horizontal.TScrollbar", background="#cdd6e4",
            troughcolor=UI_BG, bordercolor=UI_BG, arrowcolor=UI_MUTED,
            relief="flat",
        )
        style.configure(
            "TProgressbar", thickness=8, troughcolor="#e0e7f1",
            background=UI_ACCENT, bordercolor="#e0e7f1",
            lightcolor=UI_ACCENT, darkcolor=UI_ACCENT,
        )
        style.configure(
            "Horizontal.TScale", background=UI_ACCENT,
            troughcolor="#dce4ef", bordercolor=UI_BORDER,
            lightcolor=UI_ACCENT, darkcolor=UI_ACCENT,
        )
        style.map(
            "Horizontal.TScale", background=[("active", UI_ACCENT_HOVER)],
        )
        style.configure(
            "TNotebook", background=UI_BG, borderwidth=0,
            tabmargins=(0, 0, 0, 0),
        )
        style.configure(
            "TNotebook.Tab", background="#e7edf6", foreground=UI_MUTED,
            padding=(16, 8), borderwidth=0, font=default_font,
            lightcolor="#e7edf6", bordercolor="#e7edf6",
        )
        style.map(
            "TNotebook.Tab",
            background=[
                ("selected", UI_SURFACE),
                ("active", "#f1f5fb"),
            ],
            foreground=[("selected", UI_ACCENT_TEXT)],
            lightcolor=[("selected", UI_SURFACE)],
            bordercolor=[("selected", UI_SURFACE)],
        )
        style.configure(
            "Sidebar.TNotebook", background=UI_BG, borderwidth=0,
            tabmargins=(0, 0, 0, 0),
        )
        style.layout("Sidebar.TNotebook.Tab", [])
        style.configure(
            "TPanedwindow", background=UI_BG,
        )
        style.configure("TSeparator", background=UI_BORDER)
        style.configure(
            "TPanedwindow.Sash", sashthickness=8, background=UI_BG,
            lightcolor=UI_BG, darkcolor=UI_BG,
        )

    def _probe_tools_async(self) -> None:
        def work():
            if self.tool.ffdec_ok:
                text = self.tool.probe_ffdec()
                self.post(("log", "FFDec: " + text))
                version = self.tool.ffdec_version()
                if version and version < (26, 4):
                    bundled = BASE_DIR / "tools" / "ffdec-26.6.0" / "ffdec-cli.exe"
                    if bundled.is_file() and Path(self.tool.ffdec) != bundled:
                        self.tool.ffdec = str(bundled)
                        self.cfg.set("ffdec", str(bundled))
                        self.cfg.save()
                        self.post(("log",
                                   "当前 FFDec 低于 26.4，导出 FLA 在复杂宠物上会卡住；"
                                   "已自动切换到自带的 FFDec 26.6。"))
                    else:
                        self.post((
                            "log",
                            "警告：FFDec 低于 26.4，导出 FLA 在复杂宠物上可能长时间卡住。"
                            "建议升级到 26.6 或更高。",
                        ))
            else:
                self.post(("log", "未找到 FFDec，请点「设置」指定 ffdec-cli.exe"))
            if self.tool.magick_ok:
                self.post(("log", "ImageMagick: " + self.tool.probe_magick()))
            else:
                self.post(("log", "未找到 ImageMagick，请点「设置」指定 magick.exe"))
            if self.tool.ffmpeg_ok:
                self.post(("log", "FFmpeg: " + self.tool.probe_ffmpeg()))
            else:
                self.post(("log", "未找到 FFmpeg，MOV 导出不可用；可在「设置」指定 ffmpeg.exe"))
        threading.Thread(target=work, daemon=True).start()

    # -- 布局 ---------------------------------------------------------

    def _build_ui(self) -> None:
        self.grid_columnconfigure(0, weight=1)
        self.grid_rowconfigure(1, weight=1)
        self._build_toolbar()

        paned = ttk.Panedwindow(self, orient="horizontal")
        paned.grid(row=1, column=0, sticky="nsew", padx=12, pady=2)
        self.paned = paned

        left = ttk.Frame(paned)
        middle = ttk.Frame(paned)
        right = ttk.Frame(paned)
        self._pane_left = left
        self._pane_middle = middle
        paned.add(left, weight=2)
        paned.add(middle, weight=2)
        paned.add(right, weight=4)

        self._build_queue_pane(left)
        self._build_animation_pane(middle)
        self._build_preview_pane(right)
        self._build_log_pane()

        self.after(500, lambda: self._set_sashes(paned))
        if self.compact_var.get():
            self._apply_compact_mode(True)

        self.bind("<Control-o>", lambda _e: self.add_swfs())
        self.bind("<Control-f>", lambda _e: self.add_folder())
        self.bind("<Left>", lambda _e: self._step_frame(-1))
        self.bind("<Right>", lambda _e: self._step_frame(1))
        self.bind("<space>", self._on_space_key)
        self.bind("<Escape>", self._clear_anim_filter)
        self.bind("<Control-plus>", lambda _e: self.preview_view.zoom_in())
        self.bind("<Control-equal>", lambda _e: self.preview_view.zoom_in())
        self.bind("<Control-minus>", lambda _e: self.preview_view.zoom_out())
        self.bind("<Control-Key-0>", lambda _e: self.preview_view.fit_to_window())
        self.bind("<Control-Key-1>", lambda _e: self.preview_view.actual_size())
        self.bind("<Control-Shift-C>", lambda _e: self.copy_current_frame())
        self.bind("<Control-Shift-P>", lambda _e: self.open_current_in_photoshop())
        self.bind("<Control-Shift-T>", lambda _e: self.export_contact_sheet())
        self.bind("<Control-Shift-L>", lambda _e: self.export_layered_vector())
        self.bind("<Control-Shift-F>", lambda _e: self.open_global_search())
        self.bind("<Control-bracketleft>", lambda _e: self._set_range_boundary("start"))
        self.bind("<Control-bracketright>", lambda _e: self._set_range_boundary("end"))
        self.bind("<Control-e>", lambda _e: self.export_current())
        self.bind("<Control-E>", lambda _e: self.export_current())
        self.bind("<Key-f>", self._on_f_key)
        self.bind("<Key-F>", self._on_f_key)
        self.bind("<Up>", lambda _e: self._on_anim_arrow(-1))
        self.bind("<Down>", lambda _e: self._on_anim_arrow(1))

    def _typing_widget_has_focus(self) -> bool:
        try:
            widget = self.focus_get()
        except Exception:
            return True
        return isinstance(widget, (
            tk.Entry, ttk.Entry, tk.Text, tk.Spinbox, ttk.Spinbox, ttk.Combobox,
        ))

    def _on_f_key(self, _event=None):
        if self._typing_widget_has_focus() or self.busy:
            return None
        if self.current_anim is None:
            self.status_var.set("先选择一个动画，再按 F 收藏")
            return "break"
        self.toggle_favorite()
        return "break"

    def _step_animation(self, delta: int):
        children = self.anim_tree.get_children()
        if not children or self.busy:
            return None
        selected = self.anim_tree.selection()
        current = children.index(selected[0]) if selected and selected[0] in children else -1
        if current < 0:
            index = 0 if delta > 0 else len(children) - 1
        else:
            index = max(0, min(len(children) - 1, current + delta))
        iid = children[index]
        self.anim_tree.selection_set(iid)
        self.anim_tree.focus(iid)
        self.anim_tree.see(iid)
        return "break"

    def _on_anim_arrow(self, delta: int, _event=None):
        try:
            widget = self.focus_get()
        except Exception:
            widget = None
        if widget is self.anim_tree:
            return None
        if self._typing_widget_has_focus():
            return None
        return self._step_animation(delta)

    # -- 窗口置顶 / 紧凑模式 ------------------------------------------

    def _on_topmost_toggle(self) -> None:
        topmost = bool(self.topmost_var.get())
        try:
            self.attributes("-topmost", topmost)
        except Exception:
            pass
        self.cfg.set("window_topmost", topmost)

    def _on_compact_toggle(self) -> None:
        compact = bool(self.compact_var.get())
        self._apply_compact_mode(compact)
        self.cfg.set("compact_mode", compact)
        self.status_var.set(
            "已切换到紧凑模式（视图菜单可恢复）" if compact else "已退出紧凑模式"
        )

    def _apply_compact_mode(self, compact: bool) -> None:
        paned = getattr(self, "paned", None)
        left = getattr(self, "_pane_left", None)
        middle = getattr(self, "_pane_middle", None)
        if paned is None or left is None or middle is None:
            return
        try:
            names = [str(name) for name in paned.panes()]
            if compact:
                if str(left) in names:
                    paned.forget(left)
                if str(middle) in names:
                    paned.forget(middle)
            else:
                if str(left) not in names:
                    paned.insert(0, left, weight=2)
                if str(middle) not in names:
                    paned.insert(1, middle, weight=2)
                self.after(60, lambda: self._set_sashes(paned))
        except Exception as exc:
            self.log(f"切换紧凑模式失败：{exc}")

    # -- 会话恢复 -----------------------------------------------------

    def _offer_restore_queue(self) -> None:
        try:
            if not self.winfo_exists():
                return
        except Exception:
            return
        saved = self.cfg.get("last_queue") or []
        paths: list[Path] = []
        if isinstance(saved, list):
            for item in saved:
                try:
                    candidate = Path(str(item))
                    if candidate.is_file():
                        paths.append(candidate)
                except Exception:
                    continue
        if not paths:
            if saved:
                self.cfg.set("last_queue", [])
            return
        if not messagebox.askyesno(
            APP_TITLE,
            f"上次关闭时队列里有 {len(paths)} 个文件，是否恢复？",
            parent=self,
        ):
            self.cfg.set("last_queue", [])
            self.cfg.save()
            return
        for candidate in paths:
            self.add_job(candidate)
        self.refresh_queue_summary()
        self.log(f"已恢复上次队列：{len(paths)} 个文件")
        self.status_var.set(f"已恢复上次队列：{len(paths)} 个文件")

    def _on_space_key(self, _event=None):
        try:
            widget = self.focus_get()
        except Exception:
            widget = None
        if isinstance(widget, (
            tk.Entry, ttk.Entry, tk.Text, tk.Spinbox, ttk.Spinbox,
            ttk.Combobox, ttk.Button, tk.Button, ttk.Checkbutton,
        )):
            return None
        if self.playing or self.play_ready:
            self.toggle_play()
            return "break"
        return None

    def _clear_anim_filter(self, _event=None):
        if self.filter_var.get():
            self.filter_var.set("")
            self.status_var.set("已清空筛选")
            return "break"
        return None

    def _set_sashes(self, paned) -> None:
        try:
            width = paned.winfo_width()
            if width <= 100:
                self.after(300, lambda: self._set_sashes(paned))
                return
            saved = self.cfg.get("paned_sashes")
            if isinstance(saved, (list, tuple)) and len(saved) == 2:
                try:
                    a, b = float(saved[0]), float(saved[1])
                    if 0.08 < a < b - 0.08 and b < 0.94:
                        left = max(240, int(width * a))
                        mid_end = max(left + 250, min(width - 380, int(width * b)))
                        paned.sashpos(0, left)
                        paned.sashpos(1, mid_end)
                        return
                except Exception:
                    pass
            left = min(340, max(285, int(width * 0.23)))
            mid_end = min(
                width - 500,
                max(left + 300, int(width * 0.45)),
            )
            paned.sashpos(0, left)
            paned.sashpos(1, mid_end)
        except Exception:
            pass

    def _source_subdir(self) -> str:
        return safe_name(self.source_subdir_var.get().strip() or "导出", 40)

    def _crop_mode(self) -> str:
        return CROP_MODE_VALUES.get(self.crop_mode_var.get(), "raw")

    def _layout_suffix(self) -> Path:
        mode = self._crop_mode()
        if mode == "raw":
            return Path("原始画布")
        if mode == "uniform":
            return Path("统一裁剪")
        return Path()

    def _on_crop_mode_change(self) -> None:
        self._update_output_hint()
        self._update_estimate()
        self.status_var.set(f"裁剪方式：{self.crop_mode_var.get()}")

    def _on_output_mode_change(self) -> None:
        source = bool(self.source_mode_var.get())
        try:
            self.out_dir_entry.configure(state="disabled" if source else "normal")
            self.btn_choose_out.configure(state="disabled" if source else "normal")
        except Exception:
            pass
        self._update_output_hint()

    def _update_output_hint(self) -> None:
        extra = self._layout_suffix()
        if self.source_mode_var.get():
            sub = self._source_subdir()
            if self.current_job is not None:
                self.output_hint_var.set(
                    f"输出位置：{self.current_job.path.parent / sub / extra}"
                )
            else:
                suffix = f"/{extra}" if extra.parts else ""
                self.output_hint_var.set(
                    f"输出位置：资源所在目录/{sub}{suffix}（选择 SWF 后确定）"
                )
        else:
            path = Path(self.out_dir_var.get() or EXPORT_DIR)
            if self.current_job is not None:
                path = path / self._pet_folder_name()
            if extra.parts:
                path = path / extra
            self.output_hint_var.set(f"输出位置：{path}")

    def _build_menu(self) -> None:
        menubar = tk.Menu(self)
        file_menu = tk.Menu(menubar, tearoff=0)
        file_menu.add_command(label="添加 SWF / FLA…", command=self.add_swfs)
        file_menu.add_command(label="添加文件夹…", command=self.add_folder)
        file_menu.add_command(
            label="在线素材下载…", command=self.open_material_download
        )
        file_menu.add_separator()
        file_menu.add_command(label="选择输出目录…", command=self.choose_output_dir)
        file_menu.add_command(label="打开输出目录", command=self.open_output_dir)
        file_menu.add_separator()
        file_menu.add_command(
            label="复制当前帧到剪贴板", command=self.copy_current_frame
        )
        file_menu.add_command(
            label="在 Photoshop 中打开当前帧",
            command=self.open_current_in_photoshop,
        )
        file_menu.add_command(
            label="导出帧接触表…", command=self.export_contact_sheet,
            accelerator="Ctrl+Shift+T",
        )
        file_menu.add_command(
            label="导出分层矢量（SVG / FLA）…",
            command=self.export_layered_vector,
            accelerator="Ctrl+Shift+L",
        )
        file_menu.add_command(
            label="导出地图循环视频（MOV）…",
            command=self.export_map,
        )
        file_menu.add_command(label="收藏夹…", command=self.show_favorites)
        file_menu.add_separator()
        file_menu.add_command(label="退出", command=self.on_close)
        menubar.add_cascade(label="文件", menu=file_menu)

        tool_menu = tk.Menu(menubar, tearoff=0)
        tool_menu.add_command(
            label="全局动画搜索…", command=self.open_global_search,
            accelerator="Ctrl+Shift+F",
        )
        tool_menu.add_command(label="导出预设…", command=self.open_presets)
        tool_menu.add_command(
            label="保存当前为导出预设…", command=self.save_current_preset,
        )
        tool_menu.add_command(
            label="结束后台 Photoshop…", command=self.cleanup_photoshop,
        )
        tool_menu.add_command(label="设置…", command=self.open_settings)
        tool_menu.add_command(label="打开缓存目录", command=self.open_cache_dir)
        tool_menu.add_command(label="缓存管理…", command=self.open_cache_dialog)
        tool_menu.add_command(label="清空缓存", command=self.clear_cache)
        menubar.add_cascade(label="工具", menu=tool_menu)

        view_menu = tk.Menu(menubar, tearoff=0)
        view_menu.add_checkbutton(
            label="窗口置顶", variable=self.topmost_var,
            command=self._on_topmost_toggle,
        )
        view_menu.add_checkbutton(
            label="紧凑模式（仅保留预览与导出）", variable=self.compact_var,
            command=self._on_compact_toggle,
        )
        view_menu.add_separator()
        view_menu.add_command(
            label="展开 / 收起运行日志", command=self._toggle_log,
        )
        menubar.add_cascade(label="视图", menu=view_menu)

        help_menu = tk.Menu(menubar, tearoff=0)
        help_menu.add_command(label="使用说明", command=self.show_help)
        help_menu.add_command(label="快捷键一览…", command=self.show_shortcuts)
        help_menu.add_command(label="关于", command=self.show_about)
        menubar.add_cascade(label="帮助", menu=help_menu)

        self.configure(menu=menubar)

    def _build_toolbar(self) -> None:
        bar = ttk.Frame(self, padding=(12, 10, 12, 4))
        bar.grid(row=0, column=0, sticky="ew")
        bar.columnconfigure(5, weight=1)

        self.btn_add_swf = ttk.Button(
            bar, text="＋ 添加 SWF / FLA", style="Accent.TButton",
            command=self.add_swfs,
        )
        self.btn_add_swf.grid(row=0, column=0, padx=(0, 6))
        self.btn_add_folder = ttk.Button(
            bar, text="添加文件夹", command=self.add_folder,
        )
        self.btn_add_folder.grid(row=0, column=1, padx=(0, 10))

        ttk.Separator(bar, orient="vertical").grid(
            row=0, column=2, sticky="ns", padx=(0, 10), pady=2
        )

        self.btn_material = ttk.Button(
            bar, text="⬇ 在线素材下载", style="Soft.TButton",
            command=self.open_material_download,
        )
        self.btn_material.grid(row=0, column=3, padx=(0, 6))
        self.btn_map = ttk.Button(
            bar, text="地图循环视频", command=self.export_map,
        )
        self.btn_map.grid(row=0, column=4, padx=(0, 6))

        self.btn_settings = ttk.Button(
            bar, text="设置", command=self.open_settings,
        )
        self.btn_settings.grid(row=0, column=6, sticky="e")

        ToolTip(self.btn_add_swf, "添加 SWF / FLA 文件（Ctrl+O），也可以直接把文件拖进窗口")
        ToolTip(self.btn_add_folder, "递归扫描文件夹里的 SWF / FLA / XFL（Ctrl+F）")
        ToolTip(self.btn_material, "从官方 CDN 下载宠物、皮肤、技能特效、地图、NPC 等素材")
        ToolTip(self.btn_map, "把地图 SWF 导出为可无缝循环的 MOV 视频")
        ToolTip(self.btn_settings, "设置 FFDec、ImageMagick、FFmpeg 等工具路径")

        out_box = ttk.Frame(bar)
        out_box.grid(row=1, column=0, columnspan=7, sticky="ew", pady=(6, 0))
        out_box.columnconfigure(5, weight=1)
        ttk.Label(out_box, text="输出：", style="Muted.TLabel").grid(
            row=0, column=0, sticky="w"
        )
        self.chk_source_output = ttk.Checkbutton(
            out_box, text="保存到源文件目录", variable=self.source_mode_var,
            command=self._on_output_mode_change,
        )
        self.chk_source_output.grid(row=0, column=1, sticky="w", padx=(0, 8))
        ToolTip(self.chk_source_output, "勾选：导出结果写到每个资源文件夹旁的子目录；取消勾选：统一写到自定义目录")
        ttk.Label(out_box, text="子目录：").grid(row=0, column=2, sticky="w")
        ttk.Entry(out_box, textvariable=self.source_subdir_var, width=9).grid(
            row=0, column=3, sticky="w", padx=(4, 10)
        )
        ttk.Label(out_box, text="自定义目录：").grid(row=0, column=4, sticky="w")
        self.out_dir_entry = ttk.Entry(out_box, textvariable=self.out_dir_var)
        self.out_dir_entry.grid(row=0, column=5, sticky="ew", padx=(4, 6))
        self.btn_choose_out = ttk.Button(
            out_box, text="选择", command=self.choose_output_dir,
        )
        self.btn_choose_out.grid(row=0, column=6, padx=(0, 4))
        ttk.Button(out_box, text="打开", command=self.open_output_dir).grid(
            row=0, column=7
        )

        ttk.Label(
            bar, textvariable=self.output_hint_var, style="Muted.TLabel",
        ).grid(row=2, column=0, columnspan=7, sticky="w", padx=4, pady=(4, 0))
        self.source_subdir_var.trace_add("write", lambda *_: self._update_output_hint())
        self.out_dir_var.trace_add("write", lambda *_: self._update_output_hint())
        self._on_output_mode_change()

    def _build_queue_pane(self, parent) -> None:
        frame = ttk.Frame(parent, padding=10)
        frame.pack(fill="both", expand=True)
        frame.rowconfigure(1, weight=1)
        frame.columnconfigure(0, weight=1)

        header = ttk.Frame(frame)
        header.grid(row=0, column=0, sticky="ew", pady=(0, 6))
        ttk.Label(header, text="素材队列", style="Section.TLabel").pack(side="left")
        ttk.Label(
            header, text="拖拽 SWF / FLA 到此", style="Muted.TLabel",
        ).pack(side="left", padx=(8, 0))

        list_box = ttk.Frame(frame)
        list_box.grid(row=1, column=0, sticky="nsew")
        list_box.rowconfigure(0, weight=1)
        list_box.columnconfigure(0, weight=1)
        self.queue_tree = ttk.Treeview(
            list_box,
            columns=("file", "anims", "frames", "status"),
            show="headings",
            selectmode="browse",
            height=10,
        )
        for key, text, width, anchor in (
            ("file", "文件", 82, "w"),
            ("anims", "动画", 44, "center"),
            ("frames", "帧数", 44, "center"),
            ("status", "状态", 98, "w"),
        ):
            self.queue_tree.heading(key, text=text)
            self.queue_tree.column(
                key, width=width, anchor=anchor,
                stretch=(key == "file"),
            )
        self.queue_tree.grid(row=0, column=0, sticky="nsew")
        ysb = ttk.Scrollbar(list_box, orient="vertical", command=self.queue_tree.yview)
        ysb.grid(row=0, column=1, sticky="ns")
        self.queue_tree.configure(yscrollcommand=ysb.set)
        self.queue_tree.bind("<Double-1>", self._on_queue_double_click)
        self.queue_tree.bind("<<TreeviewSelect>>", self._on_queue_select)
        self.queue_tree.bind("<Button-3>", self._show_queue_menu)
        self.queue_tree.bind("<Delete>", self._on_queue_delete_key)

        self.queue_empty = tk.Label(
            list_box,
            text="将 SWF / FLA 拖到这里\n或点击「添加」按钮选择文件\n\n支持 .swf / .fla / .xfl",
            bg=UI_SURFACE, fg=UI_FAINT,
            font=("Microsoft YaHei UI", 10), justify="center",
            cursor="hand2",
        )
        self.queue_empty.bind("<Button-1>", lambda _e: self.add_swfs())
        self.queue_empty.place(relx=0.5, rely=0.44, anchor="center")

        summary = ttk.Frame(frame)
        summary.grid(row=2, column=0, sticky="ew", pady=(6, 0))
        self.queue_summary_var = tk.StringVar(value="共 0 个文件，已解包 0 个")
        ttk.Label(
            summary, textvariable=self.queue_summary_var, style="Muted.TLabel",
        ).pack(side="left")
        ttk.Checkbutton(
            summary, text="跳过已解包", variable=self.reuse_cache_var,
        ).pack(side="right")

        buttons = ttk.Frame(frame)
        buttons.grid(row=3, column=0, sticky="ew", pady=(8, 0))
        buttons.columnconfigure(0, weight=1, uniform="queue")
        buttons.columnconfigure(1, weight=1, uniform="queue")
        self.btn_batch = ttk.Button(
            buttons, text="批量解包", style="Accent.TButton",
            command=self.start_batch_extract,
        )
        self.btn_batch.grid(row=0, column=0, sticky="ew", padx=(0, 3))
        self.btn_stop = ttk.Button(
            buttons, text="停止", style="Danger.TButton",
            command=self.on_stop, state="disabled",
        )
        self.btn_stop.grid(row=0, column=1, sticky="ew", padx=(3, 0))
        self.btn_clear = ttk.Button(
            buttons, text="清空队列", command=self.clear_queue,
        )
        self.btn_clear.grid(row=1, column=0, sticky="ew", padx=(0, 3), pady=(5, 0))
        self.btn_asset_pack = ttk.Button(
            buttons, text="批量素材包", command=self.asset_pack,
        )
        self.btn_asset_pack.grid(row=1, column=1, sticky="ew", padx=(3, 0), pady=(5, 0))
        ToolTip(self.btn_batch, "解析队列中所有文件；已有缓存且勾选「跳过已解包」时会直接跳过")
        ToolTip(self.btn_clear, "清空当前队列（不会删除磁盘上的缓存文件）")
        ToolTip(self.btn_asset_pack, "为当前 SWF 或所有已解包 SWF 批量导出动画首帧，并生成 manifest.json")

        self.queue_progress = ttk.Progressbar(
            frame, mode="determinate", maximum=1, value=0,
        )
        self.queue_progress.grid(row=4, column=0, sticky="ew", pady=(8, 0))

    def _show_queue_menu(self, event):
        iid = self.queue_tree.identify_row(event.y)
        if iid:
            self.queue_tree.selection_set(iid)
            self.queue_tree.focus(iid)
        selection = self.queue_tree.selection()
        job = self.jobs.get(selection[0]) if selection else None
        menu = tk.Menu(self, tearoff=0)
        if job is not None:
            menu.add_command(
                label="解析 / 预览", command=lambda j=job: self.load_job(j)
            )
            menu.add_command(
                label="打开所在文件夹",
                command=lambda j=job: self._open_path(j.path.parent),
            )
            menu.add_command(
                label="从队列移除（Delete）", command=self.remove_selected_jobs,
            )
            menu.add_separator()
        menu.add_command(label="批量解包", command=self.start_batch_extract)
        menu.add_command(label="清空队列", command=self.clear_queue)
        try:
            menu.tk_popup(event.x_root, event.y_root)
        finally:
            menu.grab_release()

    def _build_animation_pane(self, parent) -> None:
        frame = ttk.Frame(parent, padding=10)
        frame.pack(fill="both", expand=True)
        frame.rowconfigure(2, weight=1)
        frame.columnconfigure(0, weight=1)

        header = ttk.Frame(frame)
        header.grid(row=0, column=0, sticky="ew", pady=(0, 6))
        ttk.Label(header, text="动画列表", style="Section.TLabel").pack(side="left")
        ttk.Checkbutton(
            header, text="显示未命名", variable=self.show_unnamed_var,
            command=self.refresh_animations,
        ).pack(side="right")

        top = ttk.Frame(frame)
        top.grid(row=1, column=0, sticky="ew", pady=(0, 6))
        ttk.Label(top, text="筛选", style="Muted.TLabel").pack(side="left", padx=(0, 6))
        ttk.Entry(top, textvariable=self.filter_var, width=18).pack(
            side="left", fill="x", expand=True
        )
        filter_clear_btn = ttk.Button(
            top, text="×", width=2, style="Link.TButton",
            command=self._clear_anim_filter,
        )
        filter_clear_btn.pack(side="left", padx=(2, 0))
        ToolTip(filter_clear_btn, "清空筛选（Esc）")

        list_box = ttk.Frame(frame)
        list_box.grid(row=2, column=0, sticky="nsew")
        list_box.rowconfigure(0, weight=1)
        list_box.columnconfigure(0, weight=1)
        self.anim_tree = ttk.Treeview(
            list_box,
            columns=("label", "id", "frames"),
            show="headings",
            selectmode="extended",
            height=10,
        )
        for key, text, width, anchor in (
            ("label", "动画（中文）", 160, "w"),
            ("id", "Sprite ID", 72, "center"),
            ("frames", "帧数", 48, "center"),
        ):
            self.anim_tree.heading(key, text=text)
            self.anim_tree.column(key, width=width, anchor=anchor, stretch=(key == "label"))
        self.anim_tree.grid(row=0, column=0, sticky="nsew")
        ysb = ttk.Scrollbar(list_box, orient="vertical", command=self.anim_tree.yview)
        ysb.grid(row=0, column=1, sticky="ns")
        self.anim_tree.configure(yscrollcommand=ysb.set)
        self.anim_tree.bind("<<TreeviewSelect>>", self._on_anim_select)

        self.anim_empty = tk.Label(
            list_box,
            text="解析后在这里选择动画\n\n待机 / 攻击 / 受击 / 出场等会自动命名",
            bg=UI_SURFACE, fg=UI_FAINT,
            font=("Microsoft YaHei UI", 10), justify="center",
        )
        self.anim_empty.place(relx=0.5, rely=0.45, anchor="center")

        self.anim_count_var = tk.StringVar(value="未加载 SWF")
        ttk.Label(
            frame, textvariable=self.anim_count_var, style="Muted.TLabel",
        ).grid(row=3, column=0, sticky="w", pady=(6, 0))

    def _build_preview_pane(self, parent) -> None:
        frame = ttk.Frame(parent, padding=10)
        frame.pack(fill="both", expand=True)
        frame.rowconfigure(1, weight=1)
        frame.columnconfigure(0, weight=1)

        header = ttk.Frame(frame)
        header.grid(row=0, column=0, sticky="ew", pady=(0, 6))
        ttk.Label(header, text="选帧与导出", style="Section.TLabel").pack(side="left")
        topmost_chk = ttk.Checkbutton(
            header, text="置顶", variable=self.topmost_var,
            command=self._on_topmost_toggle,
        )
        topmost_chk.pack(side="right")
        ToolTip(topmost_chk, "窗口始终显示在最前，方便与 Photoshop / 浏览器对照（也可在「视图」菜单切换）")
        ttk.Label(
            header, text="← / → 切帧 · 滚轮缩放", style="Faint.TLabel",
        ).pack(side="right", padx=(0, 10))

        preview_box = tk.Frame(
            frame, bg=UI_PREVIEW_BG, height=300,
            highlightthickness=1, highlightbackground="#2a3345",
        )
        preview_box.grid(row=1, column=0, sticky="nsew")
        preview_box.grid_propagate(False)
        self.zoom_text_var = tk.StringVar(value="—")
        self.preview_view = PreviewView(
            preview_box, on_zoom=self._on_preview_zoom,
            on_zoom_start=self._on_preview_zoom_start,
        )
        self.preview_view.pack(fill="both", expand=True)
        # 预览区域变大后，按新尺寸重新准备 1:1 播放帧
        self.preview_view.bind(
            "<Configure>",
            lambda _e: self._schedule_playback_recheck(700), add="+",
        )

        zoom_bar = tk.Frame(preview_box, bg=UI_PREVIEW_BAR, bd=0)
        self.zoom_bar = zoom_bar

        def zoom_button(text: str, command, width: int = 2) -> tk.Button:
            button = tk.Button(
                zoom_bar, text=text, command=command, width=width,
                bg=UI_PREVIEW_BUTTON, fg="#e8edf7", activebackground=UI_PREVIEW_HOVER,
                activeforeground="#ffffff", relief="flat", bd=0,
                font=("Microsoft YaHei UI", 9), padx=4, pady=1,
                cursor="hand2", takefocus=0,
            )
            button.pack(side="left", padx=(0, 1))
            return button

        zoom_button("−", self.preview_view.zoom_out)
        tk.Label(
            zoom_bar, textvariable=self.zoom_text_var, width=6,
            bg=UI_PREVIEW_BAR, fg="#d6deec",
            font=("Microsoft YaHei UI", 9),
        ).pack(side="left", padx=2)
        zoom_button("＋", self.preview_view.zoom_in)
        zoom_button("适应", self.preview_view.fit_to_window, 4)
        zoom_button("1:1", self.preview_view.actual_size, 3)

        quick_bar = tk.Frame(preview_box, bg=UI_PREVIEW_BAR, bd=0)
        self.quick_bar = quick_bar

        def quick_button(text: str, command, width: int = 4) -> tk.Button:
            button = tk.Button(
                quick_bar, text=text, command=command, width=width,
                bg=UI_PREVIEW_BUTTON, fg="#e8edf7", activebackground=UI_PREVIEW_HOVER,
                activeforeground="#ffffff", relief="flat", bd=0,
                font=("Microsoft YaHei UI", 9), padx=5, pady=1,
                cursor="hand2", takefocus=0,
            )
            button.pack(side="left", padx=(0, 2))
            return button

        quick_button("复制帧", self.copy_current_frame)
        quick_button("PS 打开", self.open_current_in_photoshop, 6)

        self.preview_view.set_message("单击已解包行预览，未解包时双击解析")

        frame_info = ttk.Frame(frame)
        frame_info.grid(row=2, column=0, sticky="ew", pady=(5, 0))
        self.frame_info_var = tk.StringVar(value="—")
        ttk.Label(
            frame_info, textvariable=self.frame_info_var, style="Muted.TLabel",
        ).pack(side="left")

        # 播放与选帧：扁平两行（不使用带标题的分组框，把高度留给预览）
        nav_box = ttk.Frame(frame)
        nav_box.grid(row=3, column=0, sticky="ew", pady=(4, 0))
        nav = ttk.Frame(nav_box)
        nav.pack(fill="x")
        nav.columnconfigure(1, weight=1)
        ttk.Button(nav, text="◀", width=3, command=lambda: self._step_frame(-1)).grid(row=0, column=0)
        self.frame_scale = ttk.Scale(
            nav, from_=1, to=1, orient="horizontal",
            variable=self.frame_scale_var, command=self._on_scale,
        )
        self.frame_scale.grid(row=0, column=1, sticky="ew", padx=6)
        ttk.Button(nav, text="▶", width=3, command=lambda: self._step_frame(1)).grid(row=0, column=2)
        self.frame_spin = ttk.Spinbox(
            nav, from_=1, to=1, width=6, textvariable=self.frame_var,
            command=self._on_spin,
        )
        self.frame_spin.grid(row=0, column=3, padx=(6, 0))
        self.frame_spin.bind("<Return>", lambda _e: self._on_spin())
        self.frame_spin.bind("<FocusOut>", lambda _e: self._on_spin())
        self.btn_play = ttk.Button(
            nav, text="▶ 播放", width=8, command=self.toggle_play,
            style="Accent.TButton", state="disabled",
        )
        self.btn_play.grid(row=0, column=4, padx=(8, 0))
        ttk.Checkbutton(nav, text="循环", variable=self.loop_var).grid(
            row=0, column=5, padx=(4, 0)
        )
        self.btn_fav_add = ttk.Button(
            nav, text="☆ 收藏", width=7, command=self.toggle_favorite,
            state="disabled",
        )
        self.btn_fav_add.grid(row=0, column=6, padx=(4, 0))

        range_row = ttk.Frame(nav_box)
        range_row.pack(fill="x", pady=(3, 0))
        ttk.Checkbutton(
            range_row, text="仅区段", variable=self.range_enabled_var,
            command=self._on_range_toggle,
        ).pack(side="left")
        ttk.Label(range_row, text="起").pack(side="left", padx=(6, 2))
        self.range_start_spin = ttk.Spinbox(
            range_row, from_=1, to=1, width=5,
            textvariable=self.range_start_var,
            command=self._on_range_change,
        )
        self.range_start_spin.pack(side="left")
        self.range_start_spin.bind("<Return>", lambda _e: self._on_range_change())
        self.range_start_spin.bind("<FocusOut>", lambda _e: self._on_range_change())
        ttk.Label(range_row, text="止").pack(side="left", padx=(6, 2))
        self.range_end_spin = ttk.Spinbox(
            range_row, from_=1, to=1, width=5,
            textvariable=self.range_end_var,
            command=self._on_range_change,
        )
        self.range_end_spin.pack(side="left")
        self.range_end_spin.bind("<Return>", lambda _e: self._on_range_change())
        self.range_end_spin.bind("<FocusOut>", lambda _e: self._on_range_change())
        ttk.Button(
            range_row, text="全段", command=self._reset_range,
        ).pack(side="left", padx=(6, 0))
        ToolTip(self.frame_scale, "拖动滑块快速切换预览帧；左右方向键逐帧移动")

        # 预览辅助：单行
        tools = ttk.Frame(frame)
        tools.grid(row=4, column=0, sticky="ew", pady=(4, 0))
        ttk.Button(
            tools, text="精确预览（慢）", style="Link.TButton",
            command=self.exact_preview,
        ).pack(side="left")
        self.btn_overview = ttk.Button(
            tools, text="帧总览", style="Link.TButton",
            command=self.show_frame_overview, state="disabled",
        )
        self.btn_overview.pack(side="left", padx=(4, 0))
        ttk.Checkbutton(
            tools, text="棋盘格", variable=self.checker_var,
            command=self._on_checker,
        ).pack(side="left", padx=(10, 0))
        ttk.Checkbutton(
            tools, text="洋葱皮", variable=self.onion_var,
            command=self._on_onion,
        ).pack(side="left", padx=(4, 0))
        ttk.Checkbutton(
            tools, text="保持缩放", variable=self.keep_zoom_play_var,
        ).pack(side="right")
        ToolTip(tools, "「保持缩放」：播放时不重置缩放，放大状态下也能按原尺寸清晰播放")

        # 导出设置：两行
        export_box = ttk.Frame(frame)
        export_box.grid(row=5, column=0, sticky="ew", pady=(4, 0))
        export_box.columnconfigure(4, weight=1)
        ttk.Label(export_box, text="最长边：").grid(row=0, column=0, sticky="w")
        self.size_combo = ttk.Combobox(
            export_box, textvariable=self.size_var, width=8, state="readonly",
            values=("2048", "4096", "6000", "8192", "自定义"),
        )
        self.size_combo.grid(row=0, column=1, sticky="w", padx=(0, 4))
        ttk.Label(export_box, text="px").grid(row=0, column=2, sticky="w")
        self.custom_spin = ttk.Spinbox(
            export_box, from_=MIN_TARGET, to=MAX_TARGET, increment=128,
            width=8, textvariable=self.custom_size_var,
        )
        self.custom_spin.grid(row=0, column=3, padx=(5, 0))
        self.custom_spin.configure(state="disabled")
        self.estimate_var = tk.StringVar(value="预计尺寸：—")
        ttk.Label(
            export_box, textvariable=self.estimate_var, style="Muted.TLabel",
        ).grid(row=0, column=4, sticky="e", padx=(8, 0))
        ttk.Label(export_box, text="裁剪：").grid(row=1, column=0, sticky="w", pady=(3, 0))
        self.crop_combo = ttk.Combobox(
            export_box, textvariable=self.crop_mode_var, width=15,
            state="readonly", values=tuple(CROP_MODE_LABELS.values()),
        )
        self.crop_combo.grid(row=1, column=1, columnspan=2, sticky="w", pady=(3, 0))
        self.crop_combo.bind(
            "<<ComboboxSelected>>", lambda _e: self._on_crop_mode_change()
        )
        ttk.Checkbutton(
            export_box, text="导出保留滤镜（慢）", variable=self.export_filters_var,
        ).grid(row=1, column=3, sticky="w", padx=(8, 0), pady=(3, 0))
        after_box = ttk.Frame(export_box)
        after_box.grid(row=1, column=4, sticky="w", padx=(10, 0), pady=(3, 0))
        ttk.Label(after_box, text="导出后：").pack(side="left")
        export_after_combo = ttk.Combobox(
            after_box, textvariable=self.export_after_var, width=14,
            state="readonly", values=[label for label, _ in EXPORT_AFTER_OPTIONS],
        )
        export_after_combo.pack(side="left")
        export_after_combo.bind(
            "<<ComboboxSelected>>",
            lambda _e: self.cfg.set(
                "export_after",
                EXPORT_AFTER_VALUES.get(self.export_after_var.get(), "none"),
            ),
        )
        ToolTip(export_after_combo, "导出成功后自动复制结果到剪贴板，或打开导出目录")

        actions = ttk.Frame(frame)
        actions.grid(row=6, column=0, sticky="ew", pady=(6, 0))
        for col in range(4):
            actions.columnconfigure(col, weight=1, uniform="actions")
        self.btn_export = ttk.Button(
            actions, text="导出当前帧", style="Accent.TButton", command=self.export_current
        )
        self.btn_export.grid(row=0, column=0, sticky="ew", padx=(0, 3))
        self.btn_export_all = ttk.Button(
            actions, text="导出全部帧", command=self.export_all
        )
        self.btn_export_all.grid(row=0, column=1, sticky="ew", padx=3)
        self.btn_export_selected = ttk.Button(
            actions, text="导出所选首帧", command=self.export_selected_animations
        )
        self.btn_export_selected.grid(row=0, column=2, sticky="ew", padx=3)
        ttk.Button(
            actions, text="打开导出目录", command=self.open_output_dir
        ).grid(row=0, column=3, sticky="ew", padx=(3, 0))
        self.btn_mov = ttk.Button(actions, text="导出 MOV", command=self.export_mov)
        self.btn_mov.grid(row=1, column=0, sticky="ew", padx=(0, 3), pady=(5, 0))
        self.btn_psd = ttk.Button(actions, text="导出 PSD", command=self.export_psd)
        self.btn_psd.grid(row=1, column=1, sticky="ew", padx=3, pady=(5, 0))
        self.btn_fla = ttk.Button(actions, text="导出 FLA", command=self.export_fla)
        self.btn_fla.grid(row=1, column=2, sticky="ew", padx=3, pady=(5, 0))
        self.btn_favorites = ttk.Button(
            actions, text="收藏夹 (0)", command=self.show_favorites
        )
        self.btn_favorites.grid(row=1, column=3, sticky="ew", padx=(3, 0), pady=(5, 0))
        ToolTip(self.btn_export, "按当前尺寸与裁剪设置导出当前预览帧（PNG）")
        ToolTip(self.btn_export_all, "导出当前动画的全部帧，或仅导出区段帧")
        ToolTip(self.btn_export_selected, "为动画列表里选中的每个动画导出首帧")
        ToolTip(self.btn_mov, "导出当前动画为 MOV 视频，支持透明通道与滤镜")
        ToolTip(self.btn_psd, "把当前帧导出为分层 PSD")
        ToolTip(self.btn_fla, "用 FFDec 重新导出包含所选动画的 FLA")

        self.export_progress = ttk.Progressbar(
            frame, mode="determinate", maximum=1, value=0,
        )
        self.export_progress.grid(row=7, column=0, sticky="ew", pady=(6, 0))

    def _build_log_pane(self) -> None:
        self._log_collapsed = bool(self.cfg.get("log_collapsed", False))
        frame = ttk.Frame(self, padding=(12, 0, 12, 4))
        frame.grid(row=2, column=0, sticky="ew")
        frame.columnconfigure(0, weight=1)

        head = ttk.Frame(frame)
        head.grid(row=0, column=0, sticky="ew")
        head.columnconfigure(0, weight=1)
        ttk.Label(head, text="运行日志", style="Section.TLabel").grid(
            row=0, column=0, sticky="w"
        )
        ttk.Button(
            head, text="清空", style="Link.TButton", command=self.clear_log,
        ).grid(row=0, column=1, sticky="e", padx=(0, 2))
        ttk.Button(
            head, text="复制", style="Link.TButton", command=self.copy_log,
        ).grid(row=0, column=2, sticky="e", padx=(0, 2))
        self.log_toggle_btn = ttk.Button(
            head, text="展开" if self._log_collapsed else "收起",
            style="Link.TButton", command=self._toggle_log,
        )
        self.log_toggle_btn.grid(row=0, column=3, sticky="e")

        self.log_text = ScrolledText(
            frame, height=3, wrap="word", state="disabled",
            font=("Consolas", 9), bg=UI_SURFACE, fg="#334155",
            relief="flat", bd=0, highlightthickness=1,
            highlightbackground=UI_BORDER, padx=8, pady=4,
        )
        self.log_text.grid(row=1, column=0, sticky="ew", pady=(1, 0))
        if self._log_collapsed:
            self.log_text.grid_remove()

        status = ttk.Frame(self, padding=(12, 4, 12, 6))
        status.grid(row=3, column=0, sticky="ew")
        status.columnconfigure(1, weight=1)
        ttk.Label(
            status, text="●", foreground=UI_SUCCESS,
        ).grid(row=0, column=0, sticky="w", padx=(0, 6))
        ttk.Label(
            status, textvariable=self.status_var, style="Status.TLabel",
        ).grid(row=0, column=1, sticky="w")
        ttk.Label(
            status, text=f"v{APP_VERSION}", style="Faint.TLabel",
        ).grid(row=0, column=2, sticky="e")

    def _toggle_log(self) -> None:
        self._log_collapsed = not getattr(self, "_log_collapsed", False)
        if self._log_collapsed:
            self.log_text.grid_remove()
            self.log_toggle_btn.configure(text="展开")
        else:
            self.log_text.grid()
            self.log_toggle_btn.configure(text="收起")

    def copy_log(self) -> None:
        try:
            text = self.log_text.get("1.0", "end-1c").strip()
        except Exception:
            return
        if not text:
            self.status_var.set("运行日志为空")
            return
        try:
            self.clipboard_clear()
            self.clipboard_append(text)
            self.status_var.set("已复制运行日志")
        except Exception:
            pass

    def clear_log(self) -> None:
        try:
            self.log_text.configure(state="normal")
            self.log_text.delete("1.0", "end")
            self.log_text.configure(state="disabled")
            self.status_var.set("已清空运行日志")
        except Exception:
            pass

    # -- 队列 ---------------------------------------------------------

    def add_swfs(self) -> None:
        if self.busy:
            return
        paths = filedialog.askopenfilenames(
            title="选择 SWF / FLA",
            initialdir=self.cfg.get("last_dir"),
            filetypes=(("Flash 动画", "*.swf *.fla"), ("所有文件", "*.*")),
        )
        if not paths:
            return
        self.cfg.set("last_dir", str(Path(paths[0]).parent))
        for path in paths:
            self.add_job(Path(path))
        self.log(f"已加入 {len(paths)} 个 SWF / FLA")
        self.refresh_queue_summary()

    def add_folder(self) -> None:
        if self.busy:
            return
        folder = filedialog.askdirectory(title="选择包含 SWF / FLA 的文件夹", initialdir=self.cfg.get("last_dir"))
        if not folder:
            return
        self.cfg.set("last_dir", folder)
        base = Path(folder)
        try:
            found = set()
            if base.suffix.lower() == ".xfl" and (base / "DOMDocument.xml").is_file():
                found.add(base.resolve())
            for p in base.rglob("*"):
                try:
                    if p.is_file() and p.suffix.lower() in (".swf", ".fla"):
                        found.add(p.resolve())
                    elif p.is_dir() and p.suffix.lower() == ".xfl" and (p / "DOMDocument.xml").is_file():
                        found.add(p.resolve())
                except OSError:
                    continue
            paths = sorted(found, key=lambda p: str(p).lower())
        except OSError as exc:
            messagebox.showerror(APP_TITLE, f"扫描失败：{exc}")
            return
        if not paths:
            messagebox.showinfo(APP_TITLE, "这个文件夹里没有找到 SWF / FLA / XFL。")
            return
        if len(paths) > 30 and not messagebox.askyesno(
            APP_TITLE, f"找到 {len(paths)} 个 SWF / FLA / XFL，全部加入队列？"
        ):
            return
        for path in paths:
            self.add_job(path)
        self.log(f"扫描到 {len(paths)} 个 SWF / FLA / XFL")
        self.refresh_queue_summary()

    def add_job(self, path: Path) -> None:
        path = Path(path).resolve()
        key = str(path)
        if key in self.jobs:
            return
        job = make_job(path, Path(self.cfg.get("cache_dir")))
        if job.is_cached():
            job.scan()
            job.status = f"已缓存 {len(job.animations)}"
        elif job.binary_fla:
            job.status = "二进制FLA · Animate导出"
        self.jobs[key] = job
        self.job_order.append(job)
        try:
            self.queue_tree.insert(
                "", "end", iid=key,
                values=(path.name, len(job.animations) or "", job.frame_count or "", job.status),
            )
        except Exception:
            pass
        self.refresh_queue_summary()

    def refresh_queue_row(self, job: SwfJob) -> None:
        key = str(job.path)
        if key not in self.queue_tree.get_children():
            return
        status = job.status
        if job.progress:
            status = f"{status} {job.progress}"
        try:
            self.queue_tree.item(
                key,
                values=(job.path.name, len(job.animations) or "", job.frame_count or "", status),
            )
        except Exception:
            pass

    def refresh_queue_summary(self) -> None:
        cached = sum(1 for job in self.job_order if job.is_cached())
        self.queue_summary_var.set(f"共 {len(self.job_order)} 个文件，已解包 {cached} 个")
        if hasattr(self, "queue_empty"):
            try:
                if self.job_order:
                    self.queue_empty.place_forget()
                else:
                    self.queue_empty.place(relx=0.5, rely=0.44, anchor="center")
                    self.queue_empty.lift()
            except Exception:
                pass

    def clear_queue(self) -> None:
        if self.busy:
            return
        self._reset_playback()
        self.queue_tree.delete(*self.queue_tree.get_children())
        self.jobs.clear()
        self.job_order.clear()
        self.current_job = None
        self.current_anim = None
        self.anim_tree.delete(*self.anim_tree.get_children())
        self.anim_map = {}
        self.anim_count_var.set("未加载文件")
        self._update_anim_empty()
        self.frame_info_var.set("—")
        self.estimate_var.set("预计尺寸：—")
        self.preview_view.set_message("单击已解包行预览，未解包时双击解析")
        self.preview_photo = None
        self.range_enabled_var.set(False)
        self.range_start_var.set(1)
        self.range_end_var.set(1)
        self._update_favorite_button()
        self._update_output_hint()
        self.refresh_queue_summary()
        self.log("已清空队列（缓存文件仍保留）")

    def _on_queue_delete_key(self, _event=None):
        self.remove_selected_jobs()
        return "break"

    def remove_selected_jobs(self) -> None:
        if self.busy:
            return
        selection = list(self.queue_tree.selection())
        if not selection:
            return
        removed = 0
        current_removed = False
        for iid in selection:
            job = self.jobs.pop(iid, None)
            if job is None:
                continue
            try:
                self.job_order.remove(job)
            except ValueError:
                pass
            try:
                self.queue_tree.delete(iid)
            except Exception:
                pass
            if job is self.current_job:
                current_removed = True
            removed += 1
        if not removed:
            return
        if current_removed:
            self._reset_playback()
            self.current_job = None
            self.current_anim = None
            self.current_frame_index = 0
            self.anim_tree.delete(*self.anim_tree.get_children())
            self.anim_map = {}
            self.anim_count_var.set("未加载文件")
            self.frame_info_var.set("—")
            self.estimate_var.set("预计尺寸：—")
            self.preview_photo = None
            self.range_enabled_var.set(False)
            self.range_start_var.set(1)
            self.range_end_var.set(1)
            self.preview_view.set_message("单击已解包行预览，未解包时双击解析")
            self._update_anim_empty()
            self._update_favorite_button()
            self._update_output_hint()
        self.refresh_queue_summary()
        self.log(f"已从队列移除 {removed} 个文件")
        self.status_var.set(f"已移除 {removed} 个文件")

    def _on_queue_select(self, _event=None) -> None:
        if self.busy:
            return
        selection = self.queue_tree.selection()
        if not selection:
            return
        job = self.jobs.get(selection[0])
        if job is None or job is self.current_job:
            return
        if job.animations or job.is_cached():
            self.load_job(job)
        else:
            self.status_var.set(f"{job.path.name} 尚未解包，双击解析并预览")

    def _on_queue_double_click(self, _event=None) -> None:
        selection = self.queue_tree.selection()
        if not selection:
            return
        job = self.jobs.get(selection[0])
        if job is not None:
            self.load_job(job)

    # -- 解包 ---------------------------------------------------------

    def start_batch_extract(self) -> None:
        if self.busy:
            return
        jobs = [j for j in self.job_order if j.path.is_file()]
        if not jobs:
            messagebox.showinfo(APP_TITLE, "请先添加 SWF 或 FLA。")
            return
        self._start_extract(jobs, reuse=self.reuse_cache_var.get(), load_after=None)

    def _start_extract(self, jobs: list[SwfJob], reuse: bool, load_after: SwfJob | None) -> None:
        needs_ffdec = any(j.path.suffix.lower() == ".swf" for j in jobs)
        needs_animate = any(j.binary_fla for j in jobs)
        animate_exe = self.cfg.get("animate", "") or ""
        if ((needs_ffdec and not self.tool.ffdec_ok)
                or (needs_animate and not Path(animate_exe).is_file())
                or not self.tool.magick_ok):
            if needs_ffdec and not self.tool.ffdec_ok:
                messagebox.showerror(APP_TITLE, "未找到 FFDec，请先在「设置」里指定 ffdec-cli.exe。")
            elif needs_animate and not Path(animate_exe).is_file():
                messagebox.showerror(
                    APP_TITLE,
                    "二进制 FLA 需要 Adobe Animate 导出实际帧。"
                    "请先在「设置」里指定 Animate.exe。",
                )
            else:
                messagebox.showerror(APP_TITLE, "未找到 ImageMagick，请先在「设置」里指定 magick.exe。")
            self.open_settings()
            return

        self.stop_event = threading.Event()
        self.set_busy(True)
        self.queue_progress.configure(maximum=max(1, len(jobs)), value=0)
        self.log(f"开始解包 {len(jobs)} 个文件…")
        self.worker = ExtractWorker(
            self, self.tool, jobs, self.stop_event,
            reuse_cache=reuse, load_after=load_after,
        )
        self.worker.start()

    def load_job(self, job: SwfJob) -> None:
        if self.busy:
            return
        if not job.animations:
            if job.is_cached():
                job.scan()
            else:
                if messagebox.askyesno(APP_TITLE, "这个文件还没解包，现在解析吗？\n（SWF 约 5–30 秒，FLA 通常几秒）"):
                    self._start_extract([job], reuse=False, load_after=job)
                return
        self.current_job = job
        self.current_anim = None
        self.current_frame_index = 0
        self._reset_playback()
        self._update_favorite_button()
        self.refresh_animations()
        self._update_output_hint()
        self.log(f"已加载 {job.path.name}：{len(job.animations)} 动画 / {job.frame_count} 帧")

    # -- 动画 ---------------------------------------------------------

    def _update_anim_empty(self, text: str | None = None) -> None:
        if not hasattr(self, "anim_empty"):
            return
        try:
            if getattr(self, "anim_map", None):
                self.anim_empty.place_forget()
                return
            if text:
                self.anim_empty.configure(text=text)
            self.anim_empty.place(relx=0.5, rely=0.45, anchor="center")
            self.anim_empty.lift()
        except Exception:
            pass

    def refresh_animations(self) -> None:
        self.anim_tree.delete(*self.anim_tree.get_children())
        self.anim_map: dict[str, SpriteAnimation] = {}
        if self.current_job is None:
            self.anim_count_var.set("未加载文件")
            self._update_anim_empty()
            return

        anims = list(self.current_job.animations)
        query = self.filter_var.get().strip().lower()
        if query:
            anims = [
                a for a in anims
                if query in a.label.lower()
                or query in a.cn_name.lower()
                or query in str(a.sprite_id)
            ]
        if not self.show_unnamed_var.get():
            named = [a for a in anims if a.label]
            if named:
                anims = named
        anims.sort(key=SpriteAnimation.sort_key)

        for index, anim in enumerate(anims):
            iid = str(index)
            self.anim_tree.insert(
                "", "end", iid=iid,
                values=(anim.display_name, anim.sprite_id, len(anim.frames)),
            )
            self.anim_map[iid] = anim

        total_frames = sum(len(a.frames) for a in anims)
        self.anim_count_var.set(f"{len(anims)} 个动画 · 共 {total_frames} 帧")
        if not anims:
            self.frame_info_var.set("没有匹配的动画")
            self._update_anim_empty("没有匹配的动画\n\n可以调整筛选关键词，或勾选「显示未命名」")
            return
        self._update_anim_empty()

        previous = self.current_anim
        selected = None
        if previous is not None:
            for iid, anim in self.anim_map.items():
                if anim.path == previous.path:
                    selected = iid
                    break
        if selected is None:
            best = min(anims, key=SpriteAnimation.default_score)
            for iid, anim in self.anim_map.items():
                if anim.path == best.path:
                    selected = iid
                    break
        if selected is not None:
            self.anim_tree.selection_set(selected)
            self.anim_tree.focus(selected)
            self.anim_tree.see(selected)
            self._on_anim_select()

    def _on_anim_select(self, _event=None) -> None:
        selection = self.anim_tree.selection()
        if not selection:
            return
        anim = self.anim_map.get(selection[0])
        if anim is None or (self.current_anim is not None and anim.path == self.current_anim.path):
            return
        self.set_animation(anim)

    def set_animation(self, anim: SpriteAnimation) -> None:
        self.pause_playback(update_preview=False)
        self._cancel_playback_build()
        self._cancel_playback_timers()
        self._close_frame_overview()
        self._cancel_hd_preview()
        self.play_frames = []
        self.play_paths = []
        self.play_fit_frames = []
        self.play_fit_paths = []
        self.play_fit_anim = None
        self.play_fit_size = None
        self.play_fit_busy_size = None
        self.play_fit_failed_size = None
        self.play_fit_stop.set()
        self.play_ready = False
        self.play_anim_path = None
        self.play_requested = False
        self.play_request_edge = None
        self.onion_token += 1
        self.onion_photo = None
        self.preview_view.set_onion(None)
        try:
            self.btn_play.configure(state="disabled", text="▶ 播放")
            self.btn_overview.configure(state="disabled")
        except Exception:
            pass
        self.current_anim = anim
        self.current_frame_index = 0
        self.preview_uses_playback = False
        self.preview_shown = None
        self._update_favorite_button()
        self.preview_token += 1
        self.preview_exact_seq = -1
        count = max(1, len(anim.frames))
        self._syncing_range = True
        self.range_enabled_var.set(False)
        self.range_start_var.set(1)
        self.range_end_var.set(count)
        self.range_start_spin.configure(from_=1, to=count, state="normal")
        self.range_end_spin.configure(from_=1, to=count, state="normal")
        self.btn_export_all.configure(text="导出全部帧")
        self._syncing_range = False
        self._syncing_frame = True
        self.frame_scale.configure(from_=1, to=count, state="normal" if count > 1 else "disabled")
        self.frame_scale_var.set(1)
        self.frame_var.set(1)
        self.frame_spin.configure(from_=1, to=count, state="normal" if count > 1 else "disabled")
        self._syncing_frame = False
        self.current_native = (0, 0)
        self.preview_exact_seq = -1
        self._update_frame_info()
        self.estimate_var.set("预计尺寸：—")
        self.preview_view.set_message(f"正在渲染 {anim.display_name} 第 1 帧…")
        self.preview_view.reset_view()
        self.preview_photo = None
        self.schedule_preview(10)
        self._start_playback_build(anim)

    def _step_frame(self, delta: int) -> None:
        if self.current_anim is None or not self.current_anim.frames:
            return
        self._set_frame_index(self.current_frame_index + delta)

    def _on_scale(self, value) -> None:
        if self._syncing_frame or self.current_anim is None:
            return
        try:
            index = int(round(float(value))) - 1
        except Exception:
            return
        self._set_frame_index(index)

    def _on_spin(self) -> None:
        if self._syncing_frame or self.current_anim is None:
            return
        try:
            index = int(self.frame_var.get()) - 1
        except Exception:
            return
        self._set_frame_index(index)

    def _set_frame_index(self, index: int, preview: bool = True) -> None:
        if self.current_anim is None or not self.current_anim.frames:
            return
        if preview and self.playing:
            self.pause_playback(update_preview=False)
        index = max(0, min(len(self.current_anim.frames) - 1, int(index)))
        self.current_frame_index = index
        if preview:
            self._cancel_hd_preview()
            self.preview_token += 1
            self.preview_exact_seq = -1
        self._syncing_frame = True
        self.frame_scale_var.set(index + 1)
        self.frame_var.set(index + 1)
        self._syncing_frame = False
        self._update_frame_info()
        self._update_favorite_button()
        if self.frame_overview is not None:
            try:
                if self.frame_overview.winfo_exists():
                    self.frame_overview.set_current(index)
            except tk.TclError:
                self.frame_overview = None
        if preview:
            if self.play_ready and self.play_anim_path == self.current_anim.path:
                self._show_play_frame(index)
                self._update_onion()
            else:
                self.schedule_preview(120)

    def _update_frame_info(self) -> None:
        if self.current_anim is None:
            self.frame_info_var.set("—")
            return
        anim = self.current_anim
        index = self.current_frame_index
        stem = anim.frames[index].stem
        if self.playing:
            mode = "播放中"
        elif self.preview_exact_seq == self.preview_token:
            mode = "精确预览"
        elif self.play_ready and self.play_anim_path == anim.path:
            mode = "动画帧"
        else:
            mode = "快速预览"
        raw = ""
        if anim.label and anim.cn_name and anim.cn_name != anim.label:
            raw = f"  ·  {anim.label}"
        range_text = ""
        if self.range_enabled_var.get():
            start, end = self._range()
            range_text = f"  ·  区段 {start + 1}–{end + 1}"
        self.frame_info_var.set(
            f"{anim.display_name}{raw}  ·  #{anim.sprite_id}  ·  "
            f"{index + 1}/{len(anim.frames)} 帧（#{stem}）  ·  {mode}"
            f"{range_text}"
        )

    def _range(self) -> tuple[int, int]:
        """返回当前生效的 0-based 闭区间；区段关闭时返回整段。"""
        if self.current_anim is None or not self.current_anim.frames:
            return 0, -1
        count = len(self.current_anim.frames)
        if not self.range_enabled_var.get():
            return 0, count - 1
        try:
            start = int(self.range_start_var.get()) - 1
            end = int(self.range_end_var.get()) - 1
        except (ValueError, tk.TclError):
            start, end = 0, count - 1
        start = max(0, min(count - 1, start))
        end = max(0, min(count - 1, end))
        if start > end:
            start, end = end, start
        return start, end

    def _on_range_toggle(self) -> None:
        if self.current_anim is None:
            return
        self._on_range_change()
        if self.range_enabled_var.get():
            start, end = self._range()
            if not (start <= self.current_frame_index <= end):
                self._set_frame_index(start)
            self.status_var.set(f"仅播放/导出区段：第 {start + 1}–{end + 1} 帧")
            self.btn_export_all.configure(text="导出区段帧")
        else:
            self.status_var.set("已关闭区段限制")
            self.btn_export_all.configure(text="导出全部帧")
        self._update_frame_info()

    def _on_range_change(self) -> None:
        if self._syncing_range or self.current_anim is None:
            return
        count = len(self.current_anim.frames)
        if count <= 0:
            return
        try:
            start = int(self.range_start_var.get())
            end = int(self.range_end_var.get())
        except (ValueError, tk.TclError):
            start, end = 1, count
        start = max(1, min(count, start))
        end = max(1, min(count, end))
        if start > end:
            start, end = end, start
        self._syncing_range = True
        self.range_start_var.set(start)
        self.range_end_var.set(end)
        self._syncing_range = False
        self.btn_export_all.configure(
            text="导出区段帧" if self.range_enabled_var.get()
            else "导出全部帧"
        )
        if self.range_enabled_var.get():
            self.status_var.set(f"仅播放/导出区段：第 {start}–{end} 帧")
        self._update_frame_info()

    def _set_range_boundary(self, which: str) -> None:
        if self.current_anim is None:
            return
        value = self.current_frame_index + 1
        self._syncing_range = True
        try:
            start = int(self.range_start_var.get())
            end = int(self.range_end_var.get())
        except (ValueError, tk.TclError):
            start, end = 1, len(self.current_anim.frames)
        if which == "start":
            self.range_start_var.set(value)
            if value > end:
                self.range_end_var.set(value)
        else:
            self.range_end_var.set(value)
            if value < start:
                self.range_start_var.set(value)
        self._syncing_range = False
        self._on_range_change()

    def _reset_range(self) -> None:
        if self.current_anim is None:
            return
        self._syncing_range = True
        self.range_start_var.set(1)
        self.range_end_var.set(len(self.current_anim.frames))
        self._syncing_range = False
        self.range_enabled_var.set(False)
        self.btn_export_all.configure(text="导出全部帧")
        self._update_frame_info()
        self.status_var.set("已恢复整段")

    # -- 预览 ---------------------------------------------------------

    def schedule_preview(self, delay: int = 120) -> None:
        if self._preview_after is not None:
            try:
                self.after_cancel(self._preview_after)
            except Exception:
                pass
        self._preview_after = self.after(delay, self._request_preview)

    def _preview_crop(self) -> tuple[int, int, int, int] | None:
        """当前动画的预览裁剪框（画布坐标）；缓存未就绪时返回 None。"""
        anim = self.current_anim
        if anim is None or not anim.frames:
            return None
        crop_key = (str(anim.path), len(anim.frames))
        try:
            crop = playback_crop_for(anim, Path(self.cfg.get("cache_dir")))
        except Exception:
            crop = None
        if crop is not None and crop[2] > 0 and crop[3] > 0:
            self._crop_cache = (crop_key, crop)
            return crop
        cached = getattr(self, "_crop_cache", None)
        if cached is not None and cached[0] == crop_key:
            return cached[1]
        return None

    def _preview_native(self) -> tuple[int, int] | None:
        crop = self._preview_crop()
        if crop is not None and crop[2] > 0 and crop[3] > 0:
            return (int(crop[2]), int(crop[3]))
        return None

    def _preview_desired_target(self) -> tuple[int, int] | None:
        """按当前缩放/适应规则，把「当前帧」显示到屏幕上的目标像素尺寸。

        基准优先使用当前动画的裁剪画布（与播放帧同一坐标系）；裁剪元数据
        尚未生成时退回现有位图的基准。"""
        pv = self.preview_view
        if pv.photo is None:
            return None
        basis = self._preview_native()
        if basis is None and pv.native_w > 0 and pv.native_h > 0:
            basis = (pv.native_w, pv.native_h)
        if basis is None:
            return None
        avail_w, avail_h = self._viewport_raw()
        fit = min(1.0, avail_w / max(1, basis[0]), avail_h / max(1, basis[1]))
        try:
            zoom = float(pv.zoom)
        except Exception:
            zoom = 1.0
        return (
            max(1, int(round(basis[0] * fit * zoom))),
            max(1, int(round(basis[1] * fit * zoom))),
        )

    def _request_preview(self) -> None:
        self._preview_after = None
        if self.current_anim is None or not self.current_anim.frames:
            return
        svg = self.current_anim.frames[self.current_frame_index]
        fast_src = None
        if self.play_frames and self.play_requested:
            try:
                if self.current_frame_index < len(self.play_frames):
                    fast_src = self.play_frames[self.current_frame_index]
            except Exception:
                fast_src = None
        if fast_src is not None and self._show_fast_frame():
            self.status_var.set("就绪（播放缓存）")
            return
        if self.onion_var.get():
            self.onion_token += 1
            self.onion_photo = None
            self.preview_view.set_onion(None)
        token = f"{self.preview_token}:fast"
        crop = self._preview_crop()
        self.preview_manager.request(
            svg, token, self._preview_target_px(460, svg=svg, crop=crop),
            use_filters=False, crop=crop,
        )
        self.status_var.set("预览渲染中…")

    def _preview_target_px(self, fallback: int = 460, svg: Path | None = None,
                           crop: tuple[int, int, int, int] | None = None) -> int:
        """快速预览按当前显示尺寸渲染，送达后 1:1 显示就是清晰的。"""
        pv = self.preview_view
        native_w, native_h = 0, 0
        if crop is not None and crop[2] > 0 and crop[3] > 0:
            native_w, native_h = int(crop[2]), int(crop[3])
        elif pv.photo is not None and pv.native_w > 0 and pv.native_h > 0:
            native_w, native_h = pv.native_w, pv.native_h
        elif self.current_native[0] > 0 and self.current_native[1] > 0:
            native_w, native_h = self.current_native
        elif svg is not None:
            # 动画刚选中、还没有任何位图时先按画布宽高比估算适应视口的目标尺寸，
            # 避免按固定 460px 渲染后在暗处被放大或裁切。
            try:
                native_w, native_h = self.tool._svg_canvas_size(Path(svg))
            except Exception:
                native_w = native_h = 0
        if native_w > 0 and native_h > 0:
            avail_w, avail_h = self._viewport_raw()
            try:
                zoom = float(pv.zoom)
            except Exception:
                zoom = 1.0
            fit = min(1.0, avail_w / native_w, avail_h / native_h)
            edge = int(round(max(native_w, native_h) * fit * zoom))
            if edge > 0:
                return max(64, min(1280, edge))
        return fallback

    def _show_fast_frame(self) -> bool:
        try:
            self._show_play_frame(self.current_frame_index)
            self._update_frame_info()
            self._update_estimate()
            return True
        except Exception:
            return False

    def _cancel_hd_preview(self) -> None:
        if self.hd_after is not None:
            try:
                self.after_cancel(self.hd_after)
            except Exception:
                pass
            self.hd_after = None
        self.hd_seq += 1
        self.hd_key = None

    def _schedule_hd_preview(self) -> None:
        # 预览位图始终 1:1 显示：只要不在播放，缩放、适应、切帧、松手后
        # 都按当前显示尺寸重新渲染一张清晰位图替换进来（Tk 自身不做缩放）。
        # 节流而非纯防抖：首个缩放事件立即开渲，连续滚轮时已排定的渲染照常
        # 触发并读取最新目标（PreviewManager 只保留最新请求），渲染完一帧马上
        # 接上最新目标，不必等到“松手”才有反馈。
        if self.playing:
            return
        if self.hd_after is not None:
            return
        self.hd_after = self.after(20, self._request_hd_preview)

    def _request_hd_preview(self) -> None:
        self.hd_after = None
        if (self.playing or self.current_anim is None
                or not self.current_anim.frames
                or not hasattr(self, "hd_manager")):
            return
        pv = self.preview_view
        if pv.photo is None:
            return
        target = self._preview_desired_target()
        if target is None:
            return
        target_w, target_h = target
        target_max = max(1, target_w, target_h)
        crop = self._preview_crop()
        basis = self._preview_native()
        if basis is None:
            basis = (pv.native_w, pv.native_h)
        exact = self.preview_exact_seq == self.preview_token
        hd_px = min(target_max, 1280 if exact else 3200)
        key = (
            str(self.current_anim.path), self.current_frame_index,
            hd_px, crop, exact,
        )
        # 当前位图已经是当前帧、目标显示尺寸（如 Lanczos 适配帧，或刚渲染好的
        # 高清位图），不需要再重渲染一次。
        shown = self.preview_shown
        if (shown is not None and shown[0] == key[0]
                and shown[1] == self.current_frame_index
                and shown[2] == exact
                and basis[0] > 0 and basis[1] > 0
                and (pv.native_w, pv.native_h) == basis
                and abs(pv.photo.width() - target_w) <= 1
                and abs(pv.photo.height() - target_h) <= 1):
            return
        self.hd_key = key
        self.hd_seq += 1
        token = f"hd:{self.hd_seq}"
        self.status_var.set("高清预览渲染中…")
        self.hd_manager.request(
            self.current_anim.frames[self.current_frame_index],
            token, hd_px, use_filters=exact, crop=crop,
        )

    def exact_preview(self) -> None:
        """单独渲染一帧带滤镜的精确预览，不阻塞快速预览。"""
        if self.current_anim is None or not self.current_anim.frames:
            return
        if self.playing:
            self.pause_playback(update_preview=False)
        self._cancel_hd_preview()
        self.onion_token += 1
        self.onion_photo = None
        self.preview_view.set_onion(None)
        svg = self.current_anim.frames[self.current_frame_index]
        token = f"{self.preview_token}:exact"
        exact_px = 460
        target = self._preview_desired_target()
        if target is not None:
            exact_px = max(64, min(1280, max(target)))
        crop = self._preview_crop()
        self.exact_manager.request(
            svg, token, exact_px, use_filters=True, crop=crop
        )
        self.status_var.set("精确预览渲染中（较慢）…")

    def _on_preview_ready(self, token: str, path: str, native: tuple[int, int], error: str,
                          content_native: tuple[int, int] | None = None) -> None:
        if token.startswith("hd:"):
            try:
                hd_seq = int(token.split(":", 1)[1])
            except Exception:
                return
            if hd_seq != self.hd_seq or self.playing:
                return
            if error or not path:
                self.log(f"高清预览失败：{error}")
                self.status_var.set("高清预览失败，继续使用快速预览")
                return
            try:
                image = tk.PhotoImage(file=path)
            except Exception as exc:
                self.log(f"高清预览加载失败：{exc}")
                return
            key = self.hd_key
            self.preview_photo = image
            use_native = (native if native and native[0] > 0 and native[1] > 0
                          else None)
            self.preview_view.set_photo_keep_view(
                image, source_path=Path(path), native=use_native
            )
            if key is not None:
                self.preview_shown = (key[0], key[1], bool(key[4]))
            content = (content_native if content_native and max(content_native) > 0
                       else native)
            if content and max(content) > 0:
                self.current_native = content
                self._update_estimate()
            self._update_onion()
            self.status_var.set("高清预览完成")
            return
        try:
            seq_text, kind = token.split(":", 1)
            seq = int(seq_text)
        except Exception:
            return
        if seq != self.preview_token:
            return
        if kind == "fast" and self.preview_exact_seq == self.preview_token:
            return
        if (kind == "fast" and self.play_ready
                and self.current_anim is not None
                and self.play_anim_path == self.current_anim.path):
            content = (content_native if content_native and max(content_native) > 0
                       else native)
            if content and max(content) > 0:
                self.current_native = content
                self._update_estimate()
            return
        if error or not path:
            if kind == "exact":
                self.log(f"精确预览失败：{error}")
                self.status_var.set("精确预览失败（快速预览仍可用）")
                return
            self.preview_view.set_message(f"预览失败：{error}")
            self.preview_photo = None
            self.status_var.set("预览失败")
            self.log(f"预览失败：{error}")
            return
        try:
            image = tk.PhotoImage(file=path)
        except Exception as exc:
            self.preview_view.set_message(f"预览加载失败：{exc}")
            self.status_var.set("预览失败")
            return
        self.preview_photo = image
        self.preview_uses_playback = False
        if self.current_anim is not None:
            self.preview_shown = (
                str(self.current_anim.path), self.current_frame_index,
                kind == "exact",
            )
        pv = self.preview_view
        use_native = (native if native and native[0] > 0 and native[1] > 0
                      else None)
        if pv.photo is not None and pv.native_w > 0 and pv.native_h > 0:
            # 同一动画内更新位图：保持显示基准与缩放/平移，位图本身已是目标尺寸
            pv.set_photo_keep_view(image, source_path=Path(path), native=use_native)
        else:
            # 新动画的第一张位图：用裁剪画布（无裁剪元数据时用内容）尺寸作为显示基准
            pv.set_photo(
                image, source_path=Path(path), fast=False,
                native=use_native,
            )
        self._schedule_hd_preview()
        content = (content_native if content_native and max(content_native) > 0
                   else native)
        if content and max(content) > 0:
            self.current_native = content
        if kind == "exact":
            self.preview_exact_seq = seq
            self._update_frame_info()
            self.status_var.set("精确预览完成")
        elif not self.status_var.get().startswith("精确预览渲染"):
            self.status_var.set("就绪")
        self._update_estimate()

    def _update_estimate(self) -> None:
        target = self._parse_target(silent=True)
        if target is None:
            self.estimate_var.set("预计尺寸：—")
            return
        if self._crop_mode() == "raw" and self.current_anim is not None and self.current_anim.frames:
            svg = self.current_anim.frames[self.current_frame_index]
            canvas_w, canvas_h = Toolchain._svg_canvas_size(svg)
            scale = target / max(canvas_w, canvas_h)
            self.estimate_var.set(
                f"原始画布：{int(round(canvas_w * scale))} × {int(round(canvas_h * scale))} px"
                f"（原生 {canvas_w}×{canvas_h}，不裁边）"
            )
            return
        if self._crop_mode() == "uniform":
            self.estimate_var.set("统一裁剪：导出时计算（所有帧共用裁剪框）")
            return
        if not self.current_native or max(self.current_native) <= 0:
            self.estimate_var.set("预计尺寸：—")
            return
        native_w, native_h = self.current_native
        scale = target / max(native_w, native_h)
        self.estimate_var.set(
            f"预计尺寸：{int(round(native_w * scale))} × {int(round(native_h * scale))} px"
            f"（原生 {native_w}×{native_h}）"
        )

    # -- 播放 ---------------------------------------------------------

    def _close_frame_overview(self) -> None:
        dialog = self.frame_overview
        self.frame_overview = None
        if dialog is not None:
            try:
                dialog.destroy()
            except tk.TclError:
                pass

    def show_frame_overview(self) -> None:
        if self.current_anim is None or not self.current_anim.frames:
            messagebox.showinfo(APP_TITLE, "请先选择一个动画。")
            return
        if not self.play_ready or self.play_anim_path != self.current_anim.path:
            messagebox.showinfo(
                APP_TITLE,
                "缩略图还在准备中。等状态栏显示「动画已就绪」后再打开帧总览。",
            )
            return
        try:
            if self.frame_overview is not None and self.frame_overview.winfo_exists():
                self.frame_overview.lift()
                self.frame_overview.focus_force()
                return
        except tk.TclError:
            self.frame_overview = None
        self.frame_overview = FrameOverviewDialog(
            self, self.current_anim, self.play_frames,
            self.current_frame_index, self.play_paths,
        )

    def _cancel_playback_build(self) -> None:
        self.playback_stop.set()

    def _cancel_playback_timers(self) -> None:
        for attr in ("_play_fit_after", "_play_recheck_after"):
            timer = getattr(self, attr, None)
            if timer is not None:
                try:
                    self.after_cancel(timer)
                except Exception:
                    pass
                setattr(self, attr, None)

    def _viewport_raw(self) -> tuple[int, int]:
        try:
            return (
                max(40, self.preview_view.winfo_width() - 8),
                max(40, self.preview_view.winfo_height() - 8),
            )
        except Exception:
            return 640, 360

    def _playback_viewport(self) -> tuple[int, int]:
        """播放帧的目标显示区域；窗口尚未布局时用保守值。"""
        width, height = self._viewport_raw()
        if width < 120 or height < 80:
            return 640, 360
        return width, height

    def _playback_zoom(self) -> float:
        if not self.keep_zoom_play_var.get():
            return 1.0
        try:
            return max(1.0, min(6.0, float(self.preview_view.zoom)))
        except Exception:
            return 1.0

    def _play_display_size(self, width: int, height: int) -> tuple[int, int]:
        """当前视口下播放帧的实际显示尺寸（与 PreviewView 的缩放规则一致）。"""
        avail_w, avail_h = self._viewport_raw()
        crop = self._preview_crop()
        if crop is not None and crop[2] > 0 and crop[3] > 0:
            width, height = int(crop[2]), int(crop[3])
        fit = min(1.0, avail_w / max(1, width), avail_h / max(1, height))
        try:
            zoom = float(self.preview_view.zoom)
        except Exception:
            zoom = 1.0
        scale = fit * zoom
        return (
            max(1, int(round(width * scale))),
            max(1, int(round(height * scale))),
        )

    def _playback_needed_edge(self) -> float:
        """按当前视口与缩放，播放帧需要的长边（未做内存上限约束）。"""
        if not self.play_frames:
            return 0.0
        base = self.play_frames[0]
        avail_w, avail_h = self._playback_viewport()
        crop = self._preview_crop()
        if crop is not None and crop[2] > 0 and crop[3] > 0:
            nw, nh = int(crop[2]), int(crop[3])
        else:
            nw, nh = base.width(), base.height()
        fit = min(1.0, avail_w / max(1, nw), avail_h / max(1, nh))
        return max(nw, nh) * fit * self._playback_zoom()

    def _playback_needs_rebuild(self) -> bool:
        if (self.current_anim is None or not self.play_frames
                or self.play_anim_path != self.current_anim.path):
            return False
        if self.playback_worker is not None and self.playback_worker.is_alive():
            return False
        needed = self._playback_needed_edge()
        base = self.play_frames[0]
        built = max(base.width(), base.height())
        reference = max(built, float(self.play_request_edge or 0))
        return needed > reference * 1.08

    def _schedule_playback_recheck(self, delay: int = 600) -> None:
        if self._play_recheck_after is not None:
            try:
                self.after_cancel(self._play_recheck_after)
            except Exception:
                pass
        try:
            self._play_recheck_after = self.after(delay, self._maybe_rebuild_playback)
        except tk.TclError:
            self._play_recheck_after = None

    def _maybe_rebuild_playback(self) -> None:
        self._play_recheck_after = None
        if (self.busy or self.current_anim is None
                or self.play_anim_path != self.current_anim.path
                or (self.playback_worker is not None and self.playback_worker.is_alive())):
            return
        if not self._playback_needs_rebuild():
            # 不需要重渲染，但显示尺寸可能与帧尺寸不同：提前备好适配帧
            self._schedule_play_fit()
            return
        self.log(
            "预览区域变大，按当前尺寸重新准备播放帧"
            f"（约 {int(self._playback_needed_edge())}px）…"
        )
        self._start_playback_build(self.current_anim)

    def _start_playback_build(self, anim: SpriteAnimation) -> None:
        self._cancel_playback_build()
        self.playback_stop = threading.Event()
        viewport = self._playback_viewport()
        self.playback_worker = PlaybackWorker(
            self, self.tool, anim, Path(self.cfg.get("cache_dir")),
            self.playback_stop, viewport=viewport, zoom=self._playback_zoom(),
        )
        self.playback_worker.start()
        self.status_var.set("准备动画帧…")

    def _on_playback_progress(self, anim: SpriteAnimation, done: int, total: int) -> None:
        if self.busy:
            return
        if self.current_anim is not None and anim.path == self.current_anim.path:
            self.status_var.set(f"准备动画帧… {done}/{total}")

    def _on_playback_ready(self, anim: SpriteAnimation, paths: list[str],
                           requested_edge: float | None = None) -> None:
        if self.current_anim is None or anim.path != self.current_anim.path:
            return
        self.status_var.set("加载播放帧…")
        try:
            self.update_idletasks()
        except Exception:
            pass
        try:
            frames = [tk.PhotoImage(file=path) for path in paths]
        except Exception as exc:
            if self.playback_worker is not None and self.playback_worker.is_alive():
                # 目录正在被新一次渲染换入，等它的 playback_ready 即可
                return
            self.log(f"播放帧加载失败：{exc}")
            self.status_var.set("动画帧加载失败")
            return
        self.play_frames = frames
        self.play_paths = paths
        self.play_fit_frames = []
        self.play_fit_paths = []
        self.play_fit_anim = None
        self.play_fit_size = None
        self.play_fit_busy_size = None
        self.play_fit_failed_size = None
        self.play_fit_stop.set()
        self.play_request_edge = requested_edge
        self.play_ready = True
        self.play_anim_path = anim.path
        self.btn_play.configure(
            state="normal", text="⏸ 暂停" if self.playing else "▶ 播放",
        )
        self.btn_overview.configure(state="normal")
        fps = 24.0
        if self.current_job is not None:
            fps = self.current_job.frame_rate or 24.0
        self.play_interval = max(16, int(round(1000 / max(1.0, round(fps)))))
        if not self.playing:
            self.status_var.set(
                f"动画已就绪 · {fps:.0f} fps · {len(frames)} 帧 · "
                f"{frames[0].width()}×{frames[0].height()}"
            )
        self._schedule_play_fit(60)
        self._schedule_playback_recheck(450)
        if self.preview_exact_seq != self.preview_token:
            self._show_play_frame(self.current_frame_index)
            self._update_frame_info()
            self._update_onion()
        if self.play_requested:
            self.start_playback()

    def _schedule_play_fit(self, delay: int = 120) -> None:
        if self._play_fit_after is not None:
            try:
                self.after_cancel(self._play_fit_after)
            except Exception:
                pass
        try:
            self._play_fit_after = self.after(delay, self._start_play_fit)
        except tk.TclError:
            self._play_fit_after = None

    def _play_fit_pending(self) -> bool:
        """播放前是否要先准备适配帧（显示尺寸与帧尺寸不同，且没有现成的适配帧）。"""
        anim = self.current_anim
        if anim is None or not self.play_frames or self.play_anim_path != anim.path:
            return False
        if len(self.play_frames) > PLAYBACK_FIT_MAX_FRAMES:
            return False
        base = self.play_frames[0]
        target = self._play_display_size(base.width(), base.height())
        if abs(target[0] - base.width()) <= 1 and abs(target[1] - base.height()) <= 1:
            return False
        if (self.play_fit_anim == anim.path and self.play_fit_size == target
                and len(self.play_fit_frames) == len(self.play_frames)):
            return False
        if self.play_fit_failed_size == target:
            return False
        return True

    def _start_play_fit(self) -> None:
        """显示尺寸与帧尺寸不一致时，用 Lanczos 重采样出刚好匹配的播放帧。"""
        self._play_fit_after = None
        anim = self.current_anim
        if (anim is None or not self.play_frames
                or self.play_anim_path != anim.path):
            return
        if self.playing:
            # 播放中绝不后台跑 Lanczos：多进程重采样会和 Tk 重绘抢 CPU，帧率
            # 直接掉到十几帧。播放中确实需要新适配帧时由 _play_tick 先暂停、
            # 再排程到这里生成。
            return
        if not self._play_fit_pending():
            return
        if self.playback_worker is not None and self.playback_worker.is_alive():
            self._schedule_play_fit(250)  # 渲染线程刚发出 ready 还没退出，稍后再试
            return
        base = self.play_frames[0]
        target = self._play_display_size(base.width(), base.height())
        if self.play_fit_busy_size == target:
            return  # 已经在生成
        self.play_fit_stop.set()
        self.play_fit_stop = threading.Event()
        self.play_fit_busy_size = target
        if self.play_requested and not self.playing:
            self.status_var.set("正在准备平滑播放帧…")
        PlaybackFitWorker(
            self, self.tool, anim, [Path(p) for p in self.play_paths],
            target[0], target[1], Path(self.cfg.get("cache_dir")),
            self.play_fit_stop,
        ).start()

    def _on_playback_error(self, anim: SpriteAnimation, message: str) -> None:
        if self.current_anim is None or anim.path != self.current_anim.path:
            return
        self.play_ready = False
        self.play_frames = []
        self.play_paths = []
        self.play_requested = False
        self.onion_token += 1
        self.onion_photo = None
        self.preview_view.set_onion(None)
        self._close_frame_overview()
        self.btn_play.configure(state="disabled", text="▶ 播放")
        self.btn_overview.configure(state="disabled")
        self.status_var.set("动画帧准备失败")
        self.log(f"动画帧准备失败：{message}")

    def _show_play_frame(self, index: int) -> None:
        if not self.play_frames or index < 0 or index >= len(self.play_frames):
            return
        base = self.play_frames[0]
        base_native = (base.width(), base.height())
        crop = self._preview_crop()
        if crop is not None and crop[2] > 0 and crop[3] > 0:
            basis = (int(crop[2]), int(crop[3]))
        else:
            basis = base_native
        use_fit = False
        if self.play_fit_frames and self.current_anim is not None:
            target = self._play_display_size(base_native[0], base_native[1])
            use_fit = (
                self.play_fit_anim == self.current_anim.path
                and self.play_fit_size == target
                and index < len(self.play_fit_frames)
            )
        if use_fit:
            image = self.play_fit_frames[index]
            source = (
                Path(self.play_fit_paths[index])
                if index < len(self.play_fit_paths) else None
            )
        else:
            image = self.play_frames[index]
            source = (
                Path(self.play_paths[index])
                if index < len(self.play_paths) else None
            )
        self.preview_uses_playback = True
        if self.playing:
            self.preview_photo = image
            self.preview_shown = None
            self.preview_view.set_photo_fast(image, source_path=source)
            return
        pv = self.preview_view
        shown = pv.photo
        if shown is None or use_fit:
            # 没有位图，或已有适配帧：用播放基帧尺寸作显示基准，保持位图 1:1 显示。
            # 无适配帧且已有同尺寸位图时保持旧帧，等高清位图到了再整帧替换，避免缩放跳动。
            self.preview_photo = image
            self.preview_shown = None
            self.preview_view.set_photo_keep_view(
                image, source_path=source, native=basis
            )
        # 非播放态：高清调度会按当前显示尺寸重新渲染矢量位图（比 Lanczos 适配帧更清晰）
        self._schedule_hd_preview()

    def toggle_play(self) -> None:
        if self.current_anim is None:
            return
        if self.playing:
            self.pause_playback()
            return
        if self.play_requested:
            # 再按一次取消「就绪后自动播放」
            self.play_requested = False
            self.status_var.set("已取消自动播放")
            return
        if not self.play_ready or self.play_anim_path != self.current_anim.path:
            self.play_requested = True
            self.status_var.set("动画帧准备中，就绪后自动播放")
            return
        self.start_playback()

    def start_playback(self) -> None:
        if not self.play_frames:
            return
        if self.current_anim is None:
            return
        # 未勾选「保持缩放」时播放本来就要回到适应视图，必须先复位再判断是否
        # 需要重建/适配：否则放大后点播放会按放大尺寸等一整组 Lanczos 适配帧
        # （甚至重渲染整组播放帧），复位后却根本用不上，白白卡几秒到十几秒。
        if (not self.keep_zoom_play_var.get()
                and (abs(self.preview_view.zoom - 1.0) > 0.01
                     or abs(self.preview_view.pan_x) > 0.5
                     or abs(self.preview_view.pan_y) > 0.5)):
            self.preview_view.fit_to_window()
            self.log("播放已恢复适应视图（可勾选「保持缩放」放大播放）")
        if self._playback_needs_rebuild():
            # 视口变大或勾选了「保持缩放」放大播放：先按新尺寸重渲染，再自动开始
            self.play_requested = True
            self.status_var.set("正在按当前窗口大小重新准备高清播放帧…")
            self._start_playback_build(self.current_anim)
            return
        if self._play_fit_pending():
            # 显示尺寸和帧尺寸不一致：先等 Lanczos 适配帧就绪，避免播放时最近邻缩放
            self.play_requested = True
            self.btn_play.configure(text="▶ 播放")
            self.status_var.set("正在准备平滑播放帧…")
            self._schedule_play_fit(0)
            return
        self._cancel_hd_preview()
        if self.range_enabled_var.get():
            start, end = self._range()
            if not (start <= self.current_frame_index <= end):
                self._set_frame_index(start, preview=False)
        self.playing = True
        self.play_requested = False
        self.preview_exact_seq = -1
        self.btn_play.configure(text="⏸ 暂停")
        self._show_play_frame(self.current_frame_index)
        self._update_frame_info()
        self._update_onion()
        fps = 24.0
        if self.current_job is not None:
            fps = self.current_job.frame_rate or 24.0
        if self.range_enabled_var.get():
            start, end = self._range()
            self.status_var.set(
                f"播放中 · {fps:.0f} fps · 区段 {start + 1}–{end + 1}"
            )
        else:
            suffix = " · 放大播放" if self.preview_view.zoom != 1.0 else ""
            self.status_var.set(f"播放中 · {fps:.0f} fps{suffix}")
        _begin_high_res_timer()
        self._play_deadline = time.perf_counter() + self.play_interval / 1000.0
        self._play_after = self.after(self.play_interval, self._play_tick)

    def _play_tick(self) -> None:
        self._play_after = None
        if not self.playing or not self.play_frames:
            return
        if self._playback_needs_rebuild():
            # 播放中视口变大 / 放大：暂停并按新尺寸重渲染，就绪后自动续播
            self.playing = False
            self._play_deadline = None
            _end_high_res_timer()
            self.play_requested = True
            try:
                self.btn_play.configure(text="▶ 播放")
            except Exception:
                pass
            self.status_var.set("正在按当前窗口大小重新准备高清播放帧…")
            self._start_playback_build(self.current_anim)
            return
        if self._play_fit_pending():
            # 播放中视口变小等：暂停并等待新的适配帧，就绪后自动续播
            self.playing = False
            self._play_deadline = None
            _end_high_res_timer()
            self.play_requested = True
            try:
                self.btn_play.configure(text="▶ 播放")
            except Exception:
                pass
            self.status_var.set("正在准备平滑播放帧…")
            self._schedule_play_fit(0)
            return
        if self.range_enabled_var.get():
            start, end = self._range()
            current = self.current_frame_index
            if current < start or current >= end:
                next_index = start
            else:
                next_index = current + 1
                if next_index > end:
                    if not self.loop_var.get():
                        self.pause_playback()
                        return
                    next_index = start
        else:
            count = len(self.play_frames)
            if not self.loop_var.get() and self.current_frame_index >= count - 1:
                self.pause_playback()
                return
            next_index = (self.current_frame_index + 1) % count
        self._set_frame_index(next_index, preview=False)
        self._show_play_frame(next_index)
        interval = max(1, self.play_interval) / 1000.0
        now = time.perf_counter()
        if self._play_deadline is None:
            self._play_deadline = now
        self._play_deadline += interval
        if now - self._play_deadline > interval:
            # 已经落后超过一整帧（例如窗口拖动阻塞了事件循环）：重置基准，
            # 不连续追帧，避免突然快进。
            self._play_deadline = now + interval
        delay = int(round((self._play_deadline - now) * 1000))
        delay = max(1, min(delay, max(1, self.play_interval)))
        self._play_after = self.after(delay, self._play_tick)

    def pause_playback(self, update_preview: bool = True) -> None:
        was_playing = self.playing
        self._play_deadline = None
        _end_high_res_timer()
        if self._play_after is not None:
            try:
                self.after_cancel(self._play_after)
            except Exception:
                pass
            self._play_after = None
        self.playing = False
        try:
            self.btn_play.configure(text="▶ 播放")
        except Exception:
            pass
        if was_playing:
            self.status_var.set("已暂停")
        if update_preview and self.current_anim is not None:
            self.preview_exact_seq = -1
            if self.play_ready and self.play_anim_path == self.current_anim.path:
                self._show_play_frame(self.current_frame_index)
                self._update_frame_info()
                self._update_onion()
            else:
                self.onion_token += 1
                self.onion_photo = None
                self.preview_view.set_onion(None)
                self.schedule_preview(45)

    def _reset_playback(self) -> None:
        self.pause_playback(update_preview=False)
        self._cancel_playback_build()
        self._cancel_playback_timers()
        self._close_frame_overview()
        self._cancel_hd_preview()
        self.play_frames = []
        self.play_paths = []
        self.play_fit_frames = []
        self.play_fit_paths = []
        self.play_fit_anim = None
        self.play_fit_size = None
        self.play_fit_busy_size = None
        self.play_fit_failed_size = None
        self.play_fit_stop.set()
        self.play_ready = False
        self.play_anim_path = None
        self.play_requested = False
        self.play_request_edge = None
        self.onion_token += 1
        self.onion_photo = None
        self.preview_view.set_onion(None)
        try:
            self.btn_play.configure(state="disabled", text="▶ 播放")
            self.btn_overview.configure(state="disabled")
        except Exception:
            pass

    def _on_size_changed(self) -> None:
        custom = self.size_var.get() == "自定义"
        try:
            if custom:
                self.custom_spin.grid()
                self.custom_spin.configure(state="normal")
            else:
                self.custom_spin.grid_remove()
        except Exception:
            pass
        self._update_estimate()

    def _parse_target(self, silent: bool = False) -> int | None:
        raw = self.custom_size_var.get() if self.size_var.get() == "自定义" else self.size_var.get()
        try:
            value = int(str(raw).strip())
        except Exception:
            if not silent:
                messagebox.showerror(APP_TITLE, "输出尺寸需要是整数。")
            return None
        if value < MIN_TARGET or value > MAX_TARGET:
            if not silent:
                messagebox.showerror(APP_TITLE, f"输出尺寸需在 {MIN_TARGET}–{MAX_TARGET} 之间。")
            return None
        return value

    # -- 导出 ---------------------------------------------------------

    def _pet_folder_name(self, job: SwfJob | None = None) -> str:
        job = job or self.current_job
        if job is None:
            return "未命名"
        parent = job.path.parent.name
        if parent in ("洛克王国", "封面工具", "task", "地图", "封面") or not parent:
            return safe_name(job.path.stem, 50)
        return safe_name(parent, 50)

    def _export_out_dir(self, job: SwfJob | None = None) -> Path:
        job = job or self.current_job
        if self.source_mode_var.get() and job is not None:
            return job.path.parent / self._source_subdir()
        return Path(self.out_dir_var.get()) / self._pet_folder_name(job)

    def _export_target_dir(self, job: SwfJob | None = None) -> Path:
        base = self._export_out_dir(job)
        extra = self._layout_suffix()
        return base / extra if extra.parts else base

    def _export_trim(self) -> bool:
        return self._crop_mode() == "frame"

    def _load_favorites(self) -> list[dict]:
        try:
            data = json.loads(self.favorites_path.read_text(encoding="utf-8"))
            if isinstance(data, dict):
                data = data.get("favorites", [])
            if not isinstance(data, list):
                return []
            return [
                r for r in data
                if isinstance(r, dict) and r.get("anim") and "index" in r
            ]
        except Exception:
            return []

    def _save_favorites(self) -> None:
        try:
            self.favorites_path.parent.mkdir(parents=True, exist_ok=True)
            tmp = self.favorites_path.with_suffix(".json.tmp")
            tmp.write_text(
                json.dumps(
                    {"version": 1, "favorites": self.favorites},
                    ensure_ascii=False, indent=2,
                ),
                encoding="utf-8",
            )
            os.replace(tmp, self.favorites_path)
        except Exception as exc:
            self.log(f"收藏夹保存失败：{exc}")

    def _update_favorites_button(self) -> None:
        try:
            self.btn_favorites.configure(text=f"收藏夹 ({len(self.favorites)})")
        except Exception:
            pass

    def _current_favorite_index(self) -> int:
        if self.current_anim is None or not self.current_anim.frames:
            return -1
        frame = self.current_anim.frames[self.current_frame_index]
        anim_text = str(self.current_anim.path)
        for i, record in enumerate(self.favorites):
            if (str(record.get("anim", "")) == anim_text
                    and str(record.get("frame", "")) == frame.name):
                return i
        return -1

    def _update_favorite_button(self) -> None:
        try:
            if self.current_anim is None or not self.current_anim.frames:
                self.btn_fav_add.configure(text="☆ 收藏", state="disabled")
                return
            index = self._current_favorite_index()
            self.btn_fav_add.configure(
                text="★ 取消收藏" if index >= 0 else "☆ 收藏",
                state="normal",
            )
        except Exception:
            pass

    def toggle_favorite(self) -> None:
        if self.current_anim is None or not self.current_anim.frames:
            messagebox.showinfo(APP_TITLE, "请先选择一个动画。")
            return
        index = self._current_favorite_index()
        if index >= 0:
            removed = self.favorites.pop(index)
            self._save_favorites()
            self._update_favorite_button()
            self._update_favorites_button()
            self.status_var.set("已取消收藏")
            self.log(f"取消收藏：{removed.get('display', '')} #{removed.get('frame_no', '')}")
            return
        anim = self.current_anim
        frame_index = self.current_frame_index
        frame = anim.frames[frame_index]
        frame_no = frame.stem if frame.stem.isdigit() else str(frame_index + 1)
        record = {
            "swf": str(self.current_job.path) if self.current_job is not None else "",
            "anim": str(anim.path),
            "sprite_id": anim.sprite_id,
            "label": anim.label,
            "display": anim.display_name,
            "index": frame_index,
            "frame": frame.name,
            "frame_no": int(frame_no),
            "created": time.strftime("%Y-%m-%d %H:%M:%S"),
        }
        self.favorites.append(record)
        self._save_favorites()
        self._update_favorite_button()
        self._update_favorites_button()
        self.status_var.set(f"已收藏第 {frame_index + 1} 帧")
        self.log(f"收藏：{anim.display_name} 第 {frame_index + 1} 帧（{frame.name}）")

    def _find_job_for_swf(self, swwf: str) -> SwfJob | None:
        if not swwf:
            return None
        target = os.path.normcase(str(Path(swwf)))
        for job in self.job_order:
            if os.path.normcase(str(job.path)) == target:
                return job
        return None

    def _find_anim_for_record(self, job: SwfJob, record: dict) -> SpriteAnimation | None:
        anim_text = str(record.get("anim", ""))
        for anim in job.animations:
            if str(anim.path) == anim_text:
                return anim
        try:
            sprite_id = int(record.get("sprite_id", -1))
        except Exception:
            return None
        for anim in job.animations:
            if anim.sprite_id == sprite_id:
                return anim
        return None

    def jump_to_favorite(self, record: dict) -> bool:
        if self.busy:
            return False
        swwf = Path(str(record.get("swf", "")))
        if not swwf.is_file():
            messagebox.showerror(APP_TITLE, f"收藏帧所属 SWF 不存在：\n{swwf}")
            return False
        job = self._find_job_for_swf(str(swwf))
        if job is None:
            self.add_job(swwf)
            job = self._find_job_for_swf(str(swwf))
        if job is None:
            messagebox.showerror(APP_TITLE, "无法加入这个 SWF。")
            return False
        if not job.animations:
            if job.is_cached():
                job.scan()
            else:
                messagebox.showinfo(
                    APP_TITLE,
                    "这个 SWF 还没有解包，请先在队列里解包后再跳到收藏帧。",
                )
                return False
        if self.current_job is not job:
            self.load_job(job)
            self.after(80, lambda rec=record: self._apply_favorite_record(rec))
        else:
            self._apply_favorite_record(record)
        return True

    def _apply_favorite_record(self, record: dict) -> None:
        if self.busy or self.current_job is None:
            return
        anim = self._find_anim_for_record(self.current_job, record)
        if anim is None:
            messagebox.showinfo(
                APP_TITLE,
                "找不到这个收藏帧对应的动画；缓存可能已被清理，请重新解包。",
            )
            return
        if self.current_anim is None or self.current_anim.path != anim.path:
            self.set_animation(anim)
        for iid, candidate in self.anim_map.items():
            if candidate.path == anim.path:
                self.anim_tree.selection_set(iid)
                self.anim_tree.focus(iid)
                self.anim_tree.see(iid)
                break
        try:
            index = int(record.get("index", 0))
        except Exception:
            index = 0
        self._set_frame_index(index)
        self.status_var.set(
            f"已跳到收藏帧：{anim.display_name} 第 {index + 1} 帧"
        )

    def search_index_path(self) -> Path:
        return Path(self.cfg.get("cache_dir")) / "search_index.json"

    def load_or_build_search_index(self, force: bool = False) -> list[dict]:
        path = self.search_index_path()
        if not force:
            try:
                data = json.loads(path.read_text(encoding="utf-8"))
                if isinstance(data, list) and data:
                    return [r for r in data if isinstance(r, dict)]
            except Exception:
                pass
        records: list[dict] = []
        for job in self.job_order:
            if not job.animations and job.is_cached():
                job.scan()
            pet = job.path.parent.name or job.path.stem
            for anim in job.animations:
                records.append({
                    "swf": str(job.path),
                    "anim": str(anim.path),
                    "sprite_id": anim.sprite_id,
                    "label": anim.label,
                    "display": anim.display_name,
                    "cn": anim.cn_name,
                    "frames": len(anim.frames),
                    "pet": pet,
                })
        try:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_text(
                json.dumps(records, ensure_ascii=False, indent=2),
                encoding="utf-8",
            )
        except Exception:
            pass
        return records

    def _load_presets(self) -> dict[str, dict]:
        defaults = {
            "封面 4096 原始画布": {
                "target": 4096, "crop_mode": "raw", "filters": True,
            },
            "视频 2048 统一裁剪": {
                "target": 2048, "crop_mode": "uniform", "filters": False,
            },
            "快速素材 2048 裁边": {
                "target": 2048, "crop_mode": "frame", "filters": False,
            },
        }
        try:
            data = json.loads(PRESETS_PATH.read_text(encoding="utf-8"))
            if isinstance(data, dict) and data:
                return {
                    str(k): v for k, v in data.items() if isinstance(v, dict)
                }
        except Exception:
            pass
        try:
            PRESETS_PATH.write_text(
                json.dumps(defaults, ensure_ascii=False, indent=2),
                encoding="utf-8",
            )
        except Exception:
            pass
        return defaults

    def _save_presets(self) -> None:
        try:
            PRESETS_PATH.write_text(
                json.dumps(self.presets, ensure_ascii=False, indent=2),
                encoding="utf-8",
            )
        except Exception as exc:
            self.log(f"导出预设保存失败：{exc}")

    def save_current_preset(self) -> None:
        target = self._parse_target()
        if target is None:
            return
        name = simpledialog.askstring(
            "保存导出预设", "预设名称：", parent=self,
        )
        if not name:
            return
        name = name.strip()
        if not name:
            return
        if name in self.presets and not messagebox.askyesno(
            APP_TITLE, f"预设「{name}」已存在，覆盖吗？"
        ):
            return
        self.presets[name] = {
            "target": target,
            "crop_mode": self._crop_mode(),
            "filters": bool(self.export_filters_var.get()),
        }
        self._save_presets()
        self.status_var.set(f"已保存导出预设：{name}")
        self.log(f"已保存导出预设：{name}")

    def apply_preset(self, name: str) -> None:
        preset = self.presets.get(name)
        if not preset:
            return
        target = int(preset.get("target", 4096))
        if str(target) in ("2048", "4096", "6000", "8192"):
            self.size_var.set(str(target))
        else:
            self.size_var.set("自定义")
            self.custom_size_var.set(str(target))
        mode = str(preset.get("crop_mode", "raw"))
        self.crop_mode_var.set(CROP_MODE_LABELS.get(mode, CROP_MODE_LABELS["raw"]))
        self.export_filters_var.set(bool(preset.get("filters", True)))
        self._on_crop_mode_change()
        self._on_size_changed()
        self.status_var.set(f"已应用导出预设：{name}")
        self.log(f"应用导出预设：{name}")

    def open_presets(self) -> None:
        PresetDialog(self)

    def open_global_search(self) -> None:
        if not self.job_order:
            messagebox.showinfo(APP_TITLE, "请先添加 SWF 或 FLA。")
            return
        for job in self.job_order:
            if not job.animations and job.is_cached():
                job.scan()
        if not any(job.animations for job in self.job_order):
            messagebox.showinfo(
                APP_TITLE,
                "队列里的 SWF 还没有解包，请先「批量解包」后再搜索。",
            )
            return
        GlobalSearchDialog(self)

    def jump_to_global_animation(self, job: SwfJob,
                                 anim: SpriteAnimation) -> bool:
        if self.busy:
            return False
        if not job.animations:
            if job.is_cached():
                job.scan()
            else:
                messagebox.showinfo(APP_TITLE, "这个 SWF 还没有解包。")
                return False
        if self.current_job is not job:
            self.load_job(job)
            self.after(80, lambda: self._apply_global_animation(job, anim))
        else:
            self._apply_global_animation(job, anim)
        return True

    def _apply_global_animation(self, job: SwfJob,
                                anim: SpriteAnimation) -> None:
        if self.busy or self.current_job is not job:
            return
        target = next(
            (a for a in job.animations if str(a.path) == str(anim.path)),
            None,
        )
        if target is None:
            messagebox.showinfo(APP_TITLE, "找不到这个动画，缓存可能已更新。")
            return
        self.set_animation(target)
        for iid, candidate in self.anim_map.items():
            if candidate.path == target.path:
                self.anim_tree.selection_set(iid)
                self.anim_tree.focus(iid)
                self.anim_tree.see(iid)
                break
        self.status_var.set(f"已跳转：{target.display_name}")

    def show_favorites(self) -> None:
        if not self.favorites:
            messagebox.showinfo(APP_TITLE, "收藏夹为空。选中一帧后点「☆ 收藏」即可加入。")
            return
        FavoritesDialog(self)

    def remove_favorites(self, records: list[dict]) -> None:
        keys = {(str(r.get("anim", "")), str(r.get("frame", ""))) for r in records}
        self.favorites = [
            f for f in self.favorites
            if (str(f.get("anim", "")), str(f.get("frame", ""))) not in keys
        ]
        self._save_favorites()
        self._update_favorites_button()
        self._update_favorite_button()
        self.status_var.set(f"收藏夹剩余 {len(self.favorites)} 帧")

    def export_favorites(self) -> None:
        if self.busy:
            return
        if not self.favorites:
            messagebox.showinfo(APP_TITLE, "收藏夹为空。")
            return
        if self.playing:
            self.pause_playback(update_preview=False)
        target = self._parse_target()
        if target is None:
            return
        tasks: list[tuple[Path, Path]] = []
        crops: list[tuple[int, int, int, int] | None] = []
        crop_cache: dict[str, tuple[int, int, int, int] | None] = {}
        missing: list[str] = []
        out_dirs: set[Path] = set()
        seen: set[Path] = set()
        for record in self.favorites:
            anim_path = Path(str(record.get("anim", "")))
            frame_name = str(record.get("frame", ""))
            frame = anim_path / frame_name
            if not frame.is_file():
                missing.append(str(frame))
                continue
            swwf = Path(str(record.get("swf", "")))
            job = self._find_job_for_swf(str(swwf))
            if job is None:
                job = make_job(swwf, Path(self.cfg.get("cache_dir")))
            out_dir = self._export_out_dir(job) / "收藏帧"
            label = str(record.get("label", "")) or anim_path.name
            file_label = safe_name(label.split(".")[-1], 50)
            try:
                sprite_id = int(record.get("sprite_id", 0))
                frame_no = int(record.get("frame_no", 1))
            except Exception:
                continue
            out_path = out_dir / (
                f"{file_label}_{sprite_id}_f{frame_no:03d}_{target}px.png"
            )
            if out_path in seen:
                continue
            seen.add(out_path)
            out_dirs.add(out_dir)
            crop = None
            if self._crop_mode() == "uniform":
                key = str(anim_path)
                if key not in crop_cache:
                    anim_obj = next(
                        (a for a in job.animations if str(a.path) == key), None
                    )
                    if anim_obj is None:
                        frames = sorted(
                            anim_path.glob("*.svg"), key=frame_sort_key
                        )
                        anim_obj = SpriteAnimation(
                            sprite_id, label, anim_path, frames
                        )
                    crop_cache[key] = self._uniform_crop(anim_obj)
                crop = crop_cache[key]
                if crop is None:
                    return
            crops.append(crop)
            tasks.append((frame, out_path))
        if missing:
            if not tasks:
                messagebox.showerror(
                    APP_TITLE,
                    f"收藏夹里的源帧都找不到了（缓存可能已清理）：\n{missing[0]}",
                )
                return
            if not messagebox.askyesno(
                APP_TITLE,
                f"有 {len(missing)} 个收藏帧的缓存文件缺失，跳过它们并导出其余 "
                f"{len(tasks)} 帧吗？",
            ):
                return
        if not tasks:
            messagebox.showinfo(APP_TITLE, "没有可导出的收藏帧。")
            return
        for out_dir in out_dirs:
            out_dir.mkdir(parents=True, exist_ok=True)
        if any(out.is_file() for _, out in tasks):
            if not messagebox.askyesno(
                APP_TITLE, "有同名收藏帧已存在，继续会覆盖。继续吗？"
            ):
                return
        if not self._confirm_disk_space(
            next(iter(out_dirs)), max(200, len(tasks) * 20), "导出收藏帧"
        ):
            return
        self.log(
            f"开始导出收藏帧：{len(tasks)} 帧，最长边 {target}px"
        )
        self._start_export(
            tasks, target,
            crops=crops if self._crop_mode() == "uniform" else None,
        )

    def _on_preview_zoom_start(self) -> None:
        if self.playing:
            self.pause_playback(update_preview=False)
            self.status_var.set("已暂停（缩放查看）")

    def _on_preview_zoom(self, percent: int | None) -> None:
        try:
            if percent is None:
                self.zoom_text_var.set("—")
                self.zoom_bar.place_forget()
                self.quick_bar.place_forget()
            else:
                self.zoom_text_var.set(f"{percent}%")
                self.zoom_bar.place(relx=0.995, rely=0.01, anchor="ne")
                self.quick_bar.place(relx=0.005, rely=0.01, anchor="nw")
        except Exception:
            pass
        if percent is not None:
            self._schedule_hd_preview()

    def _on_checker(self) -> None:
        self.preview_view.set_checker(bool(self.checker_var.get()))

    def _on_onion(self) -> None:
        self._update_onion()

    def _update_onion(self) -> None:
        self.onion_token += 1
        token = self.onion_token
        if self.onion_after is not None:
            try:
                self.after_cancel(self.onion_after)
            except Exception:
                pass
            self.onion_after = None
        if (not self.onion_var.get()
                or self.playing
                or not self.play_ready
                or self.current_anim is None
                or self.play_anim_path != self.current_anim.path
                or self.current_frame_index <= 0):
            self.onion_photo = None
            self.preview_view.set_onion(None)
            return
        index = self.current_frame_index - 1
        if index >= len(self.play_paths):
            self.onion_photo = None
            self.preview_view.set_onion(None)
            return
        src = Path(self.play_paths[index])
        if not src.is_file():
            self.onion_photo = None
            self.preview_view.set_onion(None)
            return
        self.status_var.set("洋葱皮生成中…")
        target = None
        main = self.preview_view.photo
        if main is not None and main.width() > 0 and main.height() > 0:
            target = (main.width(), main.height())
        self.onion_after = self.after(
            80, lambda: self._start_onion_build(src, token, target)
        )
        self._prefetch_onion_neighbors()

    def _start_onion_build(self, src: Path, token: int,
                           target: tuple[int, int] | None = None) -> None:
        self.onion_after = None
        threading.Thread(
            target=self._build_onion, args=(src, token, target), daemon=True
        ).start()

    def _ensure_onion_cache(self, src: Path,
                            target: tuple[int, int] | None) -> tuple[Path | None, str]:
        """确保某帧残影的缓存文件存在，返回 (路径, 错误信息)。可被预取线程调用。"""
        try:
            out = onion_cache_path(Path(self.cfg.get("cache_dir")), src, target)
        except Exception as exc:
            return None, str(exc)
        try:
            if out.is_file() and out.stat().st_size > 0:
                return out, ""
        except OSError:
            pass
        ok, msg = self.tool.make_onion_png(src, out, 0.35, size=target)
        if not ok:
            return None, msg
        return out, ""

    def _build_onion(self, src: Path, token: int,
                     target: tuple[int, int] | None = None) -> None:
        try:
            out, msg = self._ensure_onion_cache(src, target)
            if out is None:
                self.post(("onion", token, "", msg))
                return
            self.post(("onion", token, str(out), ""))
        except Exception as exc:
            self.post(("onion", token, "", str(exc)))

    def _onion_prefetch_target(self) -> tuple[int, int] | None:
        main = self.preview_view.photo
        if main is not None and main.width() > 0 and main.height() > 0:
            return (main.width(), main.height())
        return None

    def _prefetch_onion_neighbors(self) -> None:
        """空闲时预生成前后相邻帧的洋葱皮残影，切帧后可直接命中缓存。"""
        if (self.playing
                or not self.onion_var.get()
                or not self.play_ready
                or self.current_anim is None
                or self.play_anim_path != self.current_anim.path):
            return
        target = self._onion_prefetch_target()
        current_prev = self.current_frame_index - 1
        cache_root = Path(self.cfg.get("cache_dir"))
        for index in (current_prev - 1, current_prev + 1):
            if index < 0 or index >= len(self.play_paths):
                continue
            src = Path(self.play_paths[index])
            if not src.is_file():
                continue
            try:
                out = onion_cache_path(cache_root, src, target)
            except Exception:
                continue
            name = out.name
            if name in self._onion_prefetch_seen:
                continue
            try:
                if out.is_file() and out.stat().st_size > 0:
                    continue
            except OSError:
                pass
            if len(self._onion_prefetch_seen) >= 512:
                self._onion_prefetch_seen.clear()
            self._onion_prefetch_seen.add(name)
            try:
                self._onion_prefetch_q.put_nowait((src, target))
            except queue.Full:
                self._onion_prefetch_seen.discard(name)
                break
        self._ensure_onion_prefetch_thread()

    def _ensure_onion_prefetch_thread(self) -> None:
        thread = self._onion_prefetch_thread
        if thread is not None and thread.is_alive():
            return
        thread = threading.Thread(target=self._onion_prefetch_loop, daemon=True)
        self._onion_prefetch_thread = thread
        thread.start()

    def _onion_prefetch_loop(self) -> None:
        while True:
            src, target = self._onion_prefetch_q.get()
            try:
                if self.playing or not self.onion_var.get():
                    continue
                self._ensure_onion_cache(src, target)
            except Exception:
                pass
            finally:
                self._onion_prefetch_q.task_done()

    def _on_onion_ready(self, token: int, path: str, error: str) -> None:
        if token != self.onion_token or self.playing or not self.onion_var.get():
            return
        if error or not path:
            self.log(f"洋葱皮生成失败：{error}")
            return
        try:
            image = tk.PhotoImage(file=path)
        except Exception as exc:
            self.log(f"洋葱皮加载失败：{exc}")
            return
        self.onion_photo = image
        self.preview_view.set_onion(
            image, source_path=Path(path), fast=False
        )
        if self.status_var.get() == "洋葱皮生成中…":
            self.status_var.set("洋葱皮已显示")

    def _confirm_disk_space(self, path: Path, need_mb: int, action: str) -> bool:
        try:
            free = shutil.disk_usage(str(path)).free
        except Exception:
            return True
        needed = need_mb * 1024 * 1024
        if free >= needed:
            return True
        return messagebox.askyesno(
            APP_TITLE,
            f"{action}预计需要约 {need_mb} MB，但磁盘只剩 {human_size(free)}。\n"
            f"空间不足会导致导出失败或文件损坏，仍要继续吗？",
        )

    def _ps_quote(self, text: Path | str) -> str:
        return "'" + str(text).replace("'", "''") + "'"

    def _copy_png_to_clipboard(self, path: Path) -> None:
        script = (
            "Add-Type -AssemblyName System.Windows.Forms,System.Drawing; "
            f"$p={self._ps_quote(path)}; "
            "$img=[System.Drawing.Image]::FromFile($p); "
            "$data=New-Object System.Windows.Forms.DataObject; "
            "$data.SetImage($img); "
            "$ms=New-Object System.IO.MemoryStream; "
            "$img.Save($ms,[System.Drawing.Imaging.ImageFormat]::Png); "
            "$ms.Position=0; $data.SetData('PNG',$false,$ms); "
            "[System.Windows.Forms.Clipboard]::SetDataObject($data,$true); "
            "$img.Dispose()"
        )
        try:
            proc = subprocess.run(
                ["powershell", "-NoProfile", "-STA", "-Command", script],
                capture_output=True, text=True, timeout=60,
                creationflags=CREATE_NO_WINDOW,
            )
        except Exception as exc:
            messagebox.showerror(APP_TITLE, f"复制到剪贴板失败：{exc}")
            return
        if proc.returncode != 0:
            messagebox.showerror(
                APP_TITLE,
                "复制到剪贴板失败：\n" + (proc.stderr or proc.stdout or "").strip()[:500],
            )
            return
        self.status_var.set("当前帧已复制到剪贴板")
        self.log("当前帧已复制到剪贴板（PNG + 位图格式）")

    def _open_png_in_photoshop(self, path: Path) -> None:
        script = (
            "$ps=New-Object -ComObject Photoshop.Application; "
            "$ps.Visible=$true; "
            f"$ps.Open({self._ps_quote(path)})"
        )
        try:
            proc = subprocess.run(
                ["powershell", "-NoProfile", "-STA", "-Command", script],
                capture_output=True, text=True, timeout=120,
                creationflags=CREATE_NO_WINDOW,
            )
        except Exception as exc:
            messagebox.showerror(APP_TITLE, f"调用 Photoshop 失败：{exc}")
            return
        if proc.returncode != 0:
            messagebox.showerror(
                APP_TITLE,
                "调用 Photoshop 失败：\n" + (proc.stderr or proc.stdout or "").strip()[:500],
            )
            return
        self.status_var.set("已在 Photoshop 中打开当前帧")
        self.log(f"已在 Photoshop 中打开：{path}")

    def _quick_export(self, action: str) -> None:
        if self.busy:
            return
        if self.current_anim is None or not self.current_anim.frames:
            messagebox.showinfo(APP_TITLE, "请先选择一个动画。")
            return
        if action == "ps" and not photoshop_available():
            messagebox.showerror(
                APP_TITLE,
                "未检测到可用的 Photoshop（COM：Photoshop.Application）。",
            )
            return
        if not self.tool.magick_ok:
            messagebox.showerror(APP_TITLE, "未找到 ImageMagick，请先在「设置」里指定。")
            return
        target = self._parse_target()
        if target is None:
            return
        anim = self.current_anim
        index = self.current_frame_index
        frame = anim.frames[index]
        frame_no = frame.stem if frame.stem.isdigit() else str(index + 1)
        out_dir = Path(self.cfg.get("cache_dir")) / "quick"
        out_dir.mkdir(parents=True, exist_ok=True)
        out_path = out_dir / (
            f"{anim.file_label}_{anim.sprite_id}_f{int(frame_no):03d}_"
            f"{target}px_quick.png"
        )
        crop = self._uniform_crop(anim)
        if self._crop_mode() == "uniform" and crop is None:
            return
        self.pending_quick_action = (action, out_path)
        label = "复制到剪贴板" if action == "copy" else "在 Photoshop 打开"
        self.log(f"准备{label}：{anim.display_name} 第 {index + 1} 帧 · {target}px")
        self._start_export(
            [(frame, out_path)], target, crops=[crop] if crop else None
        )

    def copy_current_frame(self) -> None:
        self._quick_export("copy")

    def open_current_in_photoshop(self) -> None:
        self._quick_export("ps")

    def _uniform_crop(self, anim: SpriteAnimation) -> tuple[int, int, int, int] | None:
        if self._crop_mode() != "uniform":
            return None
        cache_root = Path(self.cfg.get("cache_dir"))
        crop = load_uniform_crop(anim, cache_root)
        if crop is not None:
            return crop
        self.log(f"计算统一内容裁剪：{anim.display_name}（{len(anim.frames)} 帧）…")
        dialog = UniformCropDialog(self, anim)
        self.wait_window(dialog)
        if dialog.cancelled:
            return None
        crop = dialog.crop
        if crop is None:
            messagebox.showerror(APP_TITLE, "无法计算统一裁剪范围。")
        return crop

    def _frame_crop(self, frame_svg: Path,
                    margin: float = 0.015) -> tuple[int, int, int, int] | None:
        box = self.tool.native_bbox(frame_svg)
        if box is None:
            return None
        cw, ch = Toolchain._svg_canvas_size(frame_svg)
        x, y, w, h = (float(v) for v in box)
        m = margin * max(w, h)
        bx = max(0.0, x - m)
        by = max(0.0, y - m)
        bx2 = min(float(cw), x + w + m)
        by2 = min(float(ch), y + h + m)
        bw = max(1, int(round(bx2 - bx)))
        bh = max(1, int(round(by2 - by)))
        bx = max(0, min(cw - bw, int(round(bx))))
        by = max(0, min(ch - bh, int(round(by))))
        return bx, by, bw, bh

    def export_current(self) -> None:
        if self.busy:
            return
        if self.playing:
            self.pause_playback(update_preview=False)
        if self.current_anim is None or not self.current_anim.frames:
            messagebox.showinfo(APP_TITLE, "请先加载一个动画。")
            return
        target = self._parse_target()
        if target is None:
            return
        anim = self.current_anim
        index = self.current_frame_index
        frame = anim.frames[index]
        frame_no = frame.stem if frame.stem.isdigit() else str(index + 1)
        out_dir = self._export_target_dir()
        if not self._confirm_disk_space(out_dir, 300, "导出当前帧"):
            return
        out_dir.mkdir(parents=True, exist_ok=True)
        self.log(f"输出目录：{out_dir}")
        out_name = self._export_filename(anim, frame_no, target)
        out_path = out_dir / out_name
        if out_path.exists() and not messagebox.askyesno(
            APP_TITLE, f"{out_name} 已存在，覆盖吗？"
        ):
            return
        crop = self._uniform_crop(anim)
        if self._crop_mode() == "uniform" and crop is None:
            return
        self._start_export(
            [(frame, out_path)], target, crops=[crop] if crop else None
        )

    def export_all(self) -> None:
        if self.busy:
            return
        if self.playing:
            self.pause_playback(update_preview=False)
        if self.current_anim is None or not self.current_anim.frames:
            messagebox.showinfo(APP_TITLE, "请先加载一个动画。")
            return
        target = self._parse_target()
        if target is None:
            return
        anim = self.current_anim
        start, end = self._range()
        count = end - start + 1
        range_label = (
            f"区段 第 {start + 1}–{end + 1} 帧（{count} 帧）"
            if self.range_enabled_var.get()
            else f"全部 {count} 帧"
        )
        keep_filters = bool(self.export_filters_var.get())
        seconds_per_frame = (45 if target >= 4096 else 20) if keep_filters else 1
        estimate = max(2, int(count * seconds_per_frame / 4))
        mode = "保留滤镜（完整发光）" if keep_filters else "去滤镜（快速）"
        if not messagebox.askyesno(
            APP_TITLE,
            f"将导出「{anim.display_name}」{range_label}，最长边 {target}px。\n"
            f"模式：{mode}\n预计约 {estimate} 秒，可能产生较大文件。继续吗？",
        ):
            return
        out_dir = self._export_target_dir()
        if not self._confirm_disk_space(out_dir, max(400, count * 20), "导出全部帧"):
            return
        out_dir.mkdir(parents=True, exist_ok=True)
        self.log(f"输出目录：{out_dir}（{range_label}）")
        tasks: list[tuple[Path, Path]] = []
        for index in range(start, end + 1):
            frame = anim.frames[index]
            frame_no = frame.stem if frame.stem.isdigit() else str(index + 1)
            name = self._export_filename(anim, frame_no, target)
            tasks.append((frame, out_dir / name))
        if any(p.exists() for _, p in tasks):
            if not messagebox.askyesno(APP_TITLE, "有同名文件已存在，继续会覆盖。继续吗？"):
                return
        crop = self._uniform_crop(anim)
        if self._crop_mode() == "uniform" and crop is None:
            return
        self._start_export(
            tasks, target, crops=[crop] * len(tasks) if crop else None
        )

    def asset_pack(self) -> None:
        """按动画批量导出代表帧，并生成 manifest.json 素材清单。"""
        if self.busy:
            return
        if self.current_job is None:
            messagebox.showinfo(APP_TITLE, "请先加载一个 SWF。")
            return
        if self.playing:
            self.pause_playback(update_preview=False)
        selected = [
            self.anim_map[iid]
            for iid in self.anim_tree.selection()
            if iid in self.anim_map
        ]
        current_named = [a for a in self.current_job.animations if a.label]
        cached_jobs: list[SwfJob] = []
        for job in self.job_order:
            if not job.animations and job.is_cached():
                job.scan()
            if job.animations:
                cached_jobs.append(job)
        all_named = sum(
            len([a for a in job.animations if a.label]) for job in cached_jobs
        )
        all_total = sum(len(job.animations) for job in cached_jobs)
        dialog = AssetPackDialog(
            self, len(selected), len(current_named), all_named,
            len(cached_jobs), len(self.current_job.animations), all_total,
        )
        self.wait_window(dialog)
        result = dialog.result
        if not result:
            return

        jobs = [self.current_job] if result["scope"] == "current" else cached_jobs
        if not jobs:
            messagebox.showinfo(APP_TITLE, "队列里没有已解包的 SWF。")
            return
        target = int(result["target"])
        use_filters = bool(result["use_filters"])
        tasks: list[tuple[Path, Path]] = []
        crops: list[tuple[int, int, int, int] | None] = []
        manifests: list[tuple[Path, dict]] = []
        out_dirs: list[Path] = []
        for job in jobs:
            if result["scope"] == "current" and result["anims"] == "selected":
                anims = selected or (
                    [self.current_anim] if self.current_anim is not None else []
                )
            elif result["anims"] == "all":
                anims = list(job.animations)
            else:
                anims = [a for a in job.animations if a.label]
            if not anims:
                continue
            out_dir = self._export_out_dir(job) / "素材包"
            out_dir.mkdir(parents=True, exist_ok=True)
            out_dirs.append(out_dir)
            manifest_entries: list[dict] = []
            manifest_name = "manifest.json"
            if any(path.parent == out_dir for path, _ in manifests):
                manifest_name = f"manifest_{safe_name(job.path.stem, 40)}.json"
            for anim in anims:
                n = len(anim.frames)
                if n <= 0:
                    continue
                crop = self._uniform_crop(anim)
                if self._crop_mode() == "uniform" and crop is None:
                    return
                if result["frames"] == "first":
                    indices = [0]
                else:
                    indices = sorted({0, (n - 1) // 2, n - 1})
                for index in indices:
                    frame = anim.frames[index]
                    frame_no = frame.stem if frame.stem.isdigit() else str(index + 1)
                    name = self._export_filename(anim, frame_no, target)
                    out_path = out_dir / name
                    tasks.append((frame, out_path))
                    crops.append(crop)
                    manifest_entries.append({
                        "animation": anim.display_name,
                        "class": anim.label,
                        "sprite_id": anim.sprite_id,
                        "frame_index": index + 1,
                        "frame_no": int(frame_no),
                        "file": name,
                    })
            if manifest_entries:
                manifests.append((
                    out_dir / manifest_name,
                    {
                        "tool": APP_TITLE,
                        "version": APP_VERSION,
                        "swf": str(job.path),
                        "pet": job.path.parent.name,
                        "target": target,
                        "use_filters": use_filters,
                        "created": time.strftime("%Y-%m-%d %H:%M:%S"),
                        "frames": manifest_entries,
                    },
                ))
        if not tasks:
            messagebox.showinfo(APP_TITLE, "没有匹配到可导出的动画。")
            return
        if not messagebox.askyesno(
            APP_TITLE,
            f"将为 {len(jobs)} 个 SWF 导出 {len(tasks)} 帧素材，最长边 {target}px。\n"
            f"模式：{'保留滤镜（慢）' if use_filters else '去滤镜（快速）'}\n"
            f"输出到各自的「素材包」目录并生成清单。继续吗？",
        ):
            return
        if not self._confirm_disk_space(
            out_dirs[0], max(400, len(tasks) * 20), "批量素材包"
        ):
            return
        if any(out.is_file() for _, out in tasks):
            if not messagebox.askyesno(
                APP_TITLE, "素材包里已有同名文件，继续会覆盖。继续吗？"
            ):
                return
        self.log(
            f"开始批量素材包：{len(jobs)} 个 SWF / {len(tasks)} 帧 / {target}px"
        )
        self._start_export(
            tasks, target, manifests=manifests, use_filters=use_filters,
            crops=crops if self._crop_mode() == "uniform" else None,
        )

    def export_selected_animations(self) -> None:
        """把动画列表里多选的动画各导出首帧；保留原始画布时不裁边。"""
        if self.busy:
            return
        if self.playing:
            self.pause_playback(update_preview=False)
        selected = [
            self.anim_map[iid]
            for iid in self.anim_tree.selection()
            if iid in self.anim_map
        ]
        if not selected:
            if self.current_anim is None:
                messagebox.showinfo(APP_TITLE, "请先在动画列表里选择动画。")
                return
            selected = [self.current_anim]
        target = self._parse_target()
        if target is None:
            return

        out_dir = self._export_target_dir()
        mode_text = CROP_MODE_LABELS[self._crop_mode()]
        if not messagebox.askyesno(
            APP_TITLE,
            f"将导出 {len(selected)} 个动画的首帧，最长边 {target}px。\n"
            f"布局：{mode_text}\n继续吗？",
        ):
            return
        if not self._confirm_disk_space(out_dir, max(300, len(selected) * 20), "批量导出首帧"):
            return

        out_dir.mkdir(parents=True, exist_ok=True)
        self.log(f"输出目录：{out_dir}")
        tasks: list[tuple[Path, Path]] = []
        crops: list[tuple[int, int, int, int] | None] = []
        for anim in selected:
            index = self.current_frame_index if anim.path == getattr(self.current_anim, "path", None) else 0
            index = max(0, min(len(anim.frames) - 1, index))
            frame = anim.frames[index]
            frame_no = frame.stem if frame.stem.isdigit() else str(index + 1)
            name = self._export_filename(anim, frame_no, target)
            crop = self._uniform_crop(anim)
            if self._crop_mode() == "uniform" and crop is None:
                return
            crops.append(crop)
            tasks.append((frame, out_dir / name))

        if any(p.exists() for _, p in tasks):
            if not messagebox.askyesno(APP_TITLE, "有同名文件已存在，继续会覆盖。继续吗？"):
                return
        self._start_export(
            tasks, target,
            crops=crops if self._crop_mode() == "uniform" else None,
        )

    def _write_pending_manifests(self) -> None:
        if not self.pending_manifests:
            return
        manifests = self.pending_manifests
        self.pending_manifests = None
        for path, data in manifests:
            try:
                frames = data.get("frames", [])
                for entry in frames:
                    out = path.parent / str(entry.get("file", ""))
                    entry["exists"] = out.is_file()
                    if entry["exists"]:
                        try:
                            entry["bytes"] = out.stat().st_size
                        except OSError:
                            pass
                data["written"] = time.strftime("%Y-%m-%d %H:%M:%S")
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(
                    json.dumps(data, ensure_ascii=False, indent=2),
                    encoding="utf-8",
                )
                self.log(f"素材包清单已写入：{path}")
            except Exception as exc:
                self.log(f"素材包清单写入失败：{path}：{exc}")

    def _start_export(self, tasks: list[tuple[Path, Path]], target: int,
                      manifests: list[tuple[Path, dict]] | None = None,
                      use_filters: bool | None = None,
                      crops: list[tuple[int, int, int, int] | None] | None = None) -> None:
        if not self.tool.magick_ok:
            messagebox.showerror(APP_TITLE, "未找到 ImageMagick，请先在「设置」里指定 magick.exe。")
            self.open_settings()
            return
        self.pending_manifests = manifests
        self._last_export_outputs = [out for _, out in tasks]
        self.stop_event = threading.Event()
        self.set_busy(True)
        self.export_progress.configure(maximum=max(1, len(tasks)), value=0)
        if use_filters is None:
            use_filters = bool(self.export_filters_var.get())
        mode = "保留滤镜" if use_filters else "去滤镜快速导出"
        layout = CROP_MODE_LABELS[self._crop_mode()]
        self.log(f"开始导出 {len(tasks)} 帧，最长边 {target}px，{mode}，{layout}…")
        self.worker = ExportWorker(
            self, self.tool, tasks, target, self._export_trim(), self.stop_event,
            use_filters=bool(use_filters),
            strip_dir=Path(self.cfg.get("cache_dir")) / "preview" / "stripped",
            crops=crops,
        )
        self.worker.start()

    def export_layered_vector(self) -> None:
        if self.busy:
            return
        if self.current_anim is None or not self.current_anim.frames:
            messagebox.showinfo(APP_TITLE, "请先选择一个动画。")
            return
        dialog = LayeredVectorDialog(self, self.current_anim)
        self.wait_window(dialog)
        if dialog.result == "svg":
            self.export_layered_svg()
        elif dialog.result == "fla":
            self.export_current_fla()

    def export_current_fla(self) -> None:
        if self.busy:
            return
        if self.current_job is None or self.current_anim is None:
            messagebox.showinfo(APP_TITLE, "请先加载一个动画。")
            return
        if is_fla_path(self.current_job.path):
            messagebox.showinfo(
                APP_TITLE,
                "当前队列项本身就是 FLA，已经完成解析。\n"
                "可以直接预览、导出 PNG/MOV/PSD/分层 SVG；如需原工程请使用源 FLA。",
            )
            return
        if not self.tool.ffdec_ok:
            messagebox.showerror(APP_TITLE, "未找到 FFDec，请先在「设置」里指定 ffdec-cli.exe。")
            self.open_settings()
            return
        if self.source_mode_var.get():
            out_dir = self.current_job.path.parent / self._source_subdir() / "FLA"
        else:
            out_dir = Path(self.out_dir_var.get()) / "FLA" / self._pet_folder_name()
        if not self._confirm_disk_space(out_dir, 1200, "导出当前动画 FLA"):
            return
        out_dir.mkdir(parents=True, exist_ok=True)
        self.stop_event = threading.Event()
        self.set_busy(True)
        self.log(
            f"开始导出 FLA：{self.current_anim.display_name}（整段动画）→ {out_dir}"
        )
        self.worker = FlaWorker(
            self, self.tool, self.current_job.path, out_dir, self.stop_event,
            animation=self.current_anim, selected_mode=True,
        )
        self.worker.start()

    def export_layered_svg(self) -> None:
        if self.busy:
            return
        if self.current_anim is None or not self.current_anim.frames:
            messagebox.showinfo(APP_TITLE, "请先选择一个动画。")
            return
        if self.playing:
            self.pause_playback(update_preview=False)
        anim = self.current_anim
        index = self.current_frame_index
        frame = anim.frames[index]
        frame_no = frame.stem if frame.stem.isdigit() else str(index + 1)
        out_dir = self._export_out_dir() / "SVG"
        out_path = out_dir / (
            f"{anim.file_label}_{anim.sprite_id}_f{int(frame_no):03d}_layers.svg"
        )
        if out_path.exists() and not messagebox.askyesno(
            APP_TITLE, f"{out_path.name} 已存在，覆盖吗？"
        ):
            return
        self.status_var.set("生成分层 SVG…")
        self.log(f"生成分层 SVG：{out_path}")
        try:
            self.update_idletasks()
        except Exception:
            pass
        ok, count, msg = build_layered_svg(frame, out_path, self.tool)
        if ok:
            self.status_var.set(f"分层 SVG 已导出 · {count} 组")
            self.log(
                f"分层 SVG 已导出：{count} 组（矢量；Illustrator/Inkscape "
                f"按组编辑，Photoshop 会作为一个智能对象）"
            )
            if messagebox.askyesno(APP_TITLE, "分层 SVG 已导出，打开目录吗？"):
                self._open_path(out_dir)
        else:
            self.status_var.set("分层 SVG 导出失败")
            self.log(f"分层 SVG 导出失败：{msg}")
            messagebox.showerror(APP_TITLE, f"分层 SVG 导出失败：{msg}")

    def export_contact_sheet(self) -> None:
        if self.busy:
            return
        if self.current_anim is None or not self.current_anim.frames:
            messagebox.showinfo(APP_TITLE, "请先选择一个动画。")
            return
        if not self.play_ready or self.play_anim_path != self.current_anim.path:
            messagebox.showinfo(
                APP_TITLE,
                "整段动画帧还在准备中，等状态栏显示「动画已就绪」后再导出接触表。",
            )
            return
        if self.playing:
            self.pause_playback(update_preview=False)
        anim = self.current_anim
        start, end = self._range()
        count = end - start + 1
        range_text = (
            f"区段 {start + 1}–{end + 1}"
            if self.range_enabled_var.get()
            else f"全部 {count} 帧"
        )
        out_dir = self._export_out_dir() / "接触表"
        dialog = ContactSheetDialog(self, anim, count, out_dir, range_text)
        self.wait_window(dialog)
        result = dialog.result
        if not result:
            return
        range_suffix = f"f{start + 1:03d}-{end + 1:03d}"
        out_path = out_dir / (
            f"{anim.file_label}_{anim.sprite_id}_{range_suffix}_contact.png"
        )
        if out_path.exists() and not messagebox.askyesno(
            APP_TITLE, f"{out_path.name} 已存在，覆盖吗？"
        ):
            return
        frames = anim.frames[start:end + 1]
        labels = [frame.stem for frame in frames]
        if not result["labels"]:
            labels = [""] * len(frames)
        crop = playback_crop_for(anim, Path(self.cfg.get("cache_dir")))
        out_dir.mkdir(parents=True, exist_ok=True)
        self.stop_event = threading.Event()
        self.set_busy(True)
        try:
            self.export_progress.configure(mode="indeterminate")
            self.export_progress.start(12)
        except Exception:
            pass
        self.status_var.set("渲染接触表帧…")
        self.log(f"生成帧接触表：{range_text} → {out_path}")
        self.worker = ContactSheetWorker(
            self, self.tool, frames, labels, out_path,
            int(result["columns"]), int(result["cell"]),
            result["background"], self.stop_event, crop=crop,
            strip_dir=Path(self.cfg.get("cache_dir")) / "preview" / "stripped",
        )
        self.worker.start()

    def export_psd(self) -> None:
        if self.busy:
            return
        if self.current_anim is None or not self.current_anim.frames:
            messagebox.showinfo(APP_TITLE, "请先选择一个动画。")
            return
        if not photoshop_available():
            messagebox.showerror(
                APP_TITLE,
                "未检测到可用的 Photoshop（COM：Photoshop.Application），"
                "无法合成 PSD。",
            )
            return
        if self.playing:
            self.pause_playback(update_preview=False)
        anim = self.current_anim
        frame_index = self.current_frame_index
        frame_svg = anim.frames[frame_index]
        label_map: dict[int, str] = {}
        if self.current_job is not None:
            label_map = {
                a.sprite_id: (a.cn_name or a.label)
                for a in self.current_job.animations
            }
        layers_count = len(analyze_frame_layers(frame_svg, label_map))
        if layers_count == 0:
            messagebox.showinfo(APP_TITLE, "这个帧没有拆出可用图层。")
            return
        out_dir = self._export_out_dir() / "PSD"
        dialog = PsdDialog(self, anim, out_dir, layers_count)
        self.wait_window(dialog)
        result = dialog.result
        if not result:
            return
        target = int(result["target"])
        frame_no = frame_svg.stem if frame_svg.stem.isdigit() else str(frame_index + 1)
        out_path = out_dir / f"{anim.file_label}_{anim.sprite_id}_f{int(frame_no):03d}_{target}px.psd"
        if out_path.exists() and not messagebox.askyesno(
            APP_TITLE, f"{out_path.name} 已存在，覆盖吗？"
        ):
            return
        if not self._confirm_disk_space(out_dir, max(800, layers_count * 25), "导出 PSD"):
            return

        mode = self._crop_mode()
        if bool(result.get("crop_to_content", True)):
            crop = self._frame_crop(frame_svg)
        elif mode == "uniform":
            crop = self._uniform_crop(anim)
            if crop is None:
                return
        elif mode == "raw":
            crop = None
        else:
            crop = playback_crop_for(anim, Path(self.cfg.get("cache_dir")))
        self.stop_event = threading.Event()
        self.set_busy(True)
        self.export_progress.configure(maximum=max(1, layers_count), value=0)
        self.log(
            f"开始导出 PSD：{anim.display_name} · 第 {frame_index + 1} 帧 · "
            f"{layers_count} 层 · {target}px → {out_path}"
        )
        self.worker = PsdWorker(
            self, self.tool, anim, frame_svg, out_path, target,
            bool(result["use_filters"]),
            Path(self.cfg.get("cache_dir")) / "preview" / "stripped",
            label_map, self.stop_event, crop=crop,
            fix_seams=bool(result.get("fix_seams", True)),
            classify_layers=bool(result.get("classify_layers", True)),
            main_only=bool(result.get("main_only", False)),
        )
        self.worker.start()

    def export_mov(self) -> None:
        if self.busy:
            return
        if self.current_anim is None or not self.current_anim.frames:
            messagebox.showinfo(APP_TITLE, "请先选择一个动画。")
            return
        if not self.tool.ffmpeg_ok:
            messagebox.showerror(
                APP_TITLE,
                "未找到 ffmpeg，无法导出 MOV。\n"
                "请安装 ffmpeg，或在「设置」里指定 ffmpeg.exe。",
            )
            self.open_settings()
            return
        if self.playing:
            self.pause_playback(update_preview=False)

        anim = self.current_anim
        out_dir = self._export_out_dir() / "视频"
        start, end = self._range()
        frame_count = end - start + 1
        range_enabled = bool(self.range_enabled_var.get())
        range_suffix = f"_f{start + 1:03d}-{end + 1:03d}" if range_enabled else ""
        fps = 24.0
        if self.current_job is not None:
            fps = self.current_job.frame_rate or 24.0
        dialog = MovDialog(
            self, anim, out_dir, fps,
            frame_range=(start, end) if range_enabled else None,
        )
        self.wait_window(dialog)
        result = dialog.result
        if not result:
            return

        target = int(result["target"])
        out_path = out_dir / f"{anim.file_label}_{anim.sprite_id}{range_suffix}_{target}px.mov"
        if out_path.exists() and not messagebox.askyesno(
            APP_TITLE, f"{out_path.name} 已存在，覆盖吗？"
        ):
            return
        if not self._confirm_disk_space(out_dir, max(500, frame_count * 25), "导出 MOV"):
            return

        self.stop_event = threading.Event()
        self.set_busy(True)
        self.export_progress.configure(maximum=max(1, frame_count), value=0)
        range_label = (
            f"区段 {start + 1}–{end + 1}（{frame_count} 帧）"
            if range_enabled else f"{frame_count} 帧"
        )
        self.log(
            f"开始导出 MOV：{anim.display_name} · {range_label} · "
            f"{result['fps']:.0f}fps · {target}px → {out_path}"
        )
        mode = self._crop_mode()
        if mode == "uniform":
            crop = self._uniform_crop(anim)
            if crop is None:
                return
        elif mode == "raw":
            crop = None
        else:
            crop = playback_crop_for(anim, Path(self.cfg.get("cache_dir")))
        self.worker = MovieWorker(
            self, self.tool, anim, out_path, target, result["fps"], result["codec"],
            False, result["use_filters"],
            Path(self.cfg.get("cache_dir")) / "preview" / "stripped",
            self.stop_event, crop=crop,
            bits_per_mb=int(result.get("bits_per_mb", 6000)),
            start_index=start, end_index=end,
        )
        self.worker.start()

    def _dialog_alive(self, dialog) -> bool:
        try:
            return bool(dialog is not None and dialog.winfo_exists())
        except Exception:
            return False

    def open_material_download(self) -> None:
        if self._dialog_alive(self.material_dialog):
            try:
                self.material_dialog.deiconify()
                self.material_dialog.lift()
                self.material_dialog.focus_set()
            except tk.TclError:
                pass
            return
        self.material_dialog = MaterialDownloadDialog(self)

    def export_map(self) -> None:
        if self.busy:
            return
        if not self.tool.ffdec_ok or not self.tool.magick_ok:
            messagebox.showerror(
                APP_TITLE,
                "地图导出需要 FFDec 和 ImageMagick。\n请先在「设置」里指定。",
            )
            self.open_settings()
            return
        if not self.tool.ffmpeg_ok:
            messagebox.showerror(
                APP_TITLE,
                "未找到 ffmpeg，无法导出地图 MOV。\n"
                "请安装 ffmpeg，或在「设置」里指定 ffmpeg.exe。",
            )
            self.open_settings()
            return
        if self.playing:
            self.pause_playback(update_preview=False)

        default_swf = None
        if self.current_job is not None and not is_fla_path(self.current_job.path):
            default_swf = self.current_job.path
        if default_swf is not None:
            if self.source_mode_var.get():
                default_out = default_swf.parent / self._source_subdir()
            else:
                default_out = (
                    Path(self.out_dir_var.get() or EXPORT_DIR)
                    / self._pet_folder_name(self.current_job)
                )
        else:
            default_out = Path(self.out_dir_var.get() or EXPORT_DIR)
        initial_dir = str(self.cfg.get("last_dir") or Path.home())

        dialog = MapExportDialog(
            self, default_swf=default_swf, default_out_dir=default_out,
            initial_dir=initial_dir,
        )
        self.wait_window(dialog)
        result = dialog.result
        if not result:
            return

        swf = Path(result["swf"])
        out_dir = Path(result["out_dir"])
        if result.get("filename"):
            out_path = out_dir / result["filename"]
            if out_path.suffix.lower() != ".mov":
                out_path = out_path.with_suffix(".mov")
            if out_path.exists() and not messagebox.askyesno(
                APP_TITLE, f"{out_path.name} 已存在，覆盖吗？"
            ):
                return
        if not self._confirm_disk_space(out_dir, 1500, "导出地图 MOV"):
            return

        self.stop_event = threading.Event()
        self.set_busy(True)
        self.export_progress.configure(mode="determinate", maximum=100, value=0)
        self.log(
            f"开始地图导出：{swf.name} · 长边 {result['target']}px · "
            f"{result['duration']:g} 秒 · {out_dir}"
        )
        options = MapExportOptions(
            swf=swf,
            out_dir=out_dir,
            filename=result.get("filename", ""),
            target_long_edge=int(result["target"]),
            duration=float(result["duration"]),
            fps=result.get("fps"),
            codec=result.get("codec", "h264"),
            on_log=lambda message: self.post(("log", message)),
            on_progress=lambda fraction, text: self.post(
                ("map_progress", fraction, text)
            ),
            stop_event=self.stop_event,
        )
        self.worker = MapExportWorker(
            self, self.tool, options, Path(self.cfg.get("cache_dir")),
        )
        self.worker.start()

    def export_fla(self) -> None:
        if self.busy:
            return
        if self.current_job is None:
            messagebox.showinfo(APP_TITLE, "请先加载一个 SWF 或 FLA。")
            return
        if is_fla_path(self.current_job.path):
            messagebox.showinfo(
                APP_TITLE,
                "当前队列项本身就是 FLA，不需要再用 FFDec 重建。\n"
                "可直接预览并导出 PNG/MOV/PSD/分层 SVG。",
            )
            return
        if not self.tool.ffdec_ok:
            messagebox.showerror(APP_TITLE, "未找到 FFDec，请先在「设置」里指定 ffdec-cli.exe。")
            self.open_settings()
            return
        selected_mode = False
        if self.current_anim is not None:
            choice = messagebox.askyesnocancel(
                APP_TITLE,
                "导出 FLA 会用 FFDec 重建工程，单只约 1–10 分钟。\n\n"
                "是：只导出当前选中的动画（推荐，主时间轴就是这个动画）\n"
                "否：导出整个 SWF（主场景通常是待机，选中动画在库里的 Symbol）",
            )
            if choice is None:
                return
            selected_mode = bool(choice)
        else:
            if not messagebox.askyesno(
                APP_TITLE,
                "当前没有选中动画，将导出整个 SWF 的 FLA。\n单只约 1–10 分钟，继续吗？",
            ):
                return
        if self.source_mode_var.get():
            out_dir = self.current_job.path.parent / self._source_subdir() / "FLA"
        else:
            out_dir = Path(self.out_dir_var.get()) / "FLA" / self._pet_folder_name()
        if not self._confirm_disk_space(out_dir, 1200, "导出 FLA（含依赖裁剪临时文件）"):
            return
        out_dir.mkdir(parents=True, exist_ok=True)
        self.stop_event = threading.Event()
        self.set_busy(True)
        self.log(f"开始导出 FLA：{self.current_job.path.name} → {out_dir}")
        self.worker = FlaWorker(
            self, self.tool, self.current_job.path, out_dir, self.stop_event,
            animation=self.current_anim if selected_mode else None,
            selected_mode=selected_mode,
        )
        self.worker.start()

    # -- 下载后自动解析 / 快速封面 ------------------------------------

    def _select_queue_job(self, job: SwfJob) -> None:
        key = str(job.path)
        try:
            if key in self.queue_tree.get_children():
                self.queue_tree.selection_set(key)
                self.queue_tree.focus(key)
                self.queue_tree.see(key)
        except Exception:
            pass

    def _after_download_added(self, jobs: list[SwfJob], auto_extract: bool,
                              pipeline: bool) -> None:
        if not jobs:
            return
        if pipeline:
            self.start_cover_pipeline(jobs)
            return
        first = jobs[0]
        self._select_queue_job(first)
        if auto_extract:
            need = [j for j in jobs if not (j.animations or j.is_cached())]
            if need:
                self._auto_locate_after_extract = first
                if self.busy:
                    self._pending_auto_extract = list(jobs)
                    self.log(f"当前有任务在运行，稍后自动解析 {len(need)} 个下载文件…")
                else:
                    self.log(f"下载完成，自动解析 {len(need)} 个文件…")
                    self._start_extract(need, reuse=True, load_after=None)
                return
        if not self.busy and (first.animations or first.is_cached()):
            if self.current_job is not first:
                self.load_job(first)

    def _run_pending_auto_extract(self) -> None:
        pending = self._pending_auto_extract
        self._pending_auto_extract = None
        if not pending or self.busy:
            return
        need = [j for j in pending if not (j.animations or j.is_cached())]
        if not need:
            return
        self._auto_locate_after_extract = pending[0]
        self.log(f"继续自动解析 {len(need)} 个下载文件…")
        self._start_extract(need, reuse=True, load_after=None)

    @staticmethod
    def _pick_idle_animation(anims: list[SpriteAnimation]) -> SpriteAnimation:
        ordered = sorted(anims, key=SpriteAnimation.sort_key)
        for anim in ordered:
            if anim.cn_name == "待机":
                return anim
        return ordered[0]

    def start_cover_pipeline(self, jobs: list[SwfJob]) -> None:
        """快速封面：下载完成后自动解析 → 导出每个文件的「待机」首帧。"""
        jobs = [j for j in jobs if j is not None]
        if not jobs:
            self.log("快速封面：没有下载到可处理的文件")
            return
        self._cover_pipeline = {
            "jobs": jobs, "stage": "downloaded", "outputs": [],
        }
        self.status_var.set(f"快速封面：开始处理 {len(jobs)} 个文件…")
        self.log(f"快速封面：开始处理 {len(jobs)} 个文件（自动解析 → 导出待机首帧）")
        self._advance_cover_pipeline()

    def _advance_cover_pipeline(self) -> None:
        pipe = self._cover_pipeline
        if pipe is None or self.busy:
            return
        if pipe["stage"] == "downloaded":
            need = [
                j for j in pipe["jobs"]
                if j.path.is_file() and not (j.animations or j.is_cached())
            ]
            if need:
                pipe["stage"] = "extracting"
                self.status_var.set(f"快速封面：正在解析 {len(need)} 个文件…")
                self._start_extract(need, reuse=True, load_after=None)
                return
            pipe["stage"] = "extracted"
        if pipe["stage"] == "extracted":
            self._cover_pipeline_export()

    def _cover_pipeline_export(self) -> None:
        pipe = self._cover_pipeline
        if pipe is None:
            return
        try:
            target = self._parse_target(silent=True) or int(
                self.cfg.get("target_size", 4096)
            )
        except Exception:
            target = 4096
        tasks: list[tuple[Path, Path]] = []
        crops: list[tuple[int, int, int, int] | None] = []
        skipped: list[str] = []
        for job in pipe["jobs"]:
            if not job.animations and job.is_cached():
                job.scan()
            if not job.animations:
                skipped.append(job.path.name)
                continue
            anim = self._pick_idle_animation(job.animations)
            if not anim.frames:
                skipped.append(job.path.name)
                continue
            crop = self._uniform_crop(anim)
            if self._crop_mode() == "uniform" and crop is None:
                self._finish_cover_pipeline(canceled=True)
                return
            out_dir = self._export_target_dir(job)
            name = f"{self._pet_folder_name(job)}_封面_{target}px.png"
            tasks.append((anim.frames[0], out_dir / name))
            crops.append(crop)
        if skipped:
            self.log(
                f"快速封面：{len(skipped)} 个文件没有可导出的动画："
                + "、".join(skipped[:5])
            )
        if not tasks:
            self._finish_cover_pipeline(failed=len(skipped))
            return
        pipe["stage"] = "exporting"
        pipe["outputs"] = [out for _, out in tasks]
        self.status_var.set(f"快速封面：正在导出 {len(tasks)} 张封面…")
        self._start_export(
            tasks, target,
            crops=crops if self._crop_mode() == "uniform" else None,
        )

    def _finish_cover_pipeline(self, canceled: bool = False,
                               failed: int = 0) -> None:
        pipe = self._cover_pipeline
        self._cover_pipeline = None
        if pipe is None:
            return
        outputs = [p for p in pipe.get("outputs", []) if p.is_file()]
        jobs = pipe.get("jobs") or []
        if jobs:
            first = jobs[0]
            self._select_queue_job(first)
            if (not self.busy and (first.animations or first.is_cached())
                    and self.current_job is not first):
                self.load_job(first)
        if canceled:
            text = "快速封面已停止"
        else:
            text = f"快速封面完成：导出 {len(outputs)} 张封面"
            if failed:
                text += f"，{failed} 个文件没有可导出的动画"
        self.status_var.set(text)
        self.log(text + (f" → {outputs[0].parent}" if outputs else ""))

        def _restatus(current=text) -> None:
            try:
                if (not self.busy and self._cover_pipeline is None
                        and self.winfo_exists()):
                    self.status_var.set(current)
            except Exception:
                pass

        self.after(900, _restatus)
        if not canceled and outputs:
            self._apply_export_after(outputs, allow_copy=False)

    # -- 导出文件名 / 导出后动作 ----------------------------------------

    def _export_filename(self, anim: SpriteAnimation, frame_no, target: int,
                         suffix: str = "") -> str:
        """按「设置 → 文件名模板」生成导出文件名；模板为空或有误时用默认规则。"""
        frame_no = int(frame_no)
        name = ""
        template = str(self.cfg.get("export_name_template") or "").strip()
        if template:
            base = template[:-4] if template.lower().endswith(".png") else template
            try:
                name = safe_name(base.format(
                    name=anim.display_name, sprite=anim.sprite_id, frame=frame_no,
                    size=target, file=anim.file_label,
                ), 120)
            except Exception:
                name = ""
        if not name:
            name = f"{anim.file_label}_{anim.sprite_id}_f{frame_no:03d}_{target}px"
        return f"{name}{suffix}.png"

    def _apply_export_after(self, outputs: list[Path] | None = None,
                            allow_copy: bool = True) -> None:
        mode = EXPORT_AFTER_VALUES.get(self.export_after_var.get(), "none")
        if mode == "none":
            return
        done = [p for p in (outputs or self._last_export_outputs) if p.is_file()]
        if not done:
            return
        last = done[-1]
        if mode in ("copy", "both") and allow_copy:
            self._copy_png_to_clipboard(last)
            self.status_var.set(f"已导出并复制到剪贴板：{last.name}")
        if mode in ("open", "both"):
            self._open_path(last.parent)

    # -- 忙碌状态 -----------------------------------------------------

    def set_busy(self, busy: bool) -> None:
        self.busy = busy
        if busy and self.playing:
            self.pause_playback(update_preview=False)
        state = "disabled" if busy else "normal"
        for widget in (self.btn_add_swf, self.btn_add_folder, self.btn_batch,
                       self.btn_clear, self.btn_export, self.btn_export_all,
                       self.btn_export_selected, self.btn_mov, self.btn_psd,
                       self.btn_fla, self.btn_fav_add, self.btn_favorites,
                       self.btn_asset_pack, self.btn_map):
            try:
                widget.configure(state=state)
            except Exception:
                pass
        try:
            if busy:
                self.btn_play.configure(state="disabled")
            else:
                self.btn_play.configure(state="normal" if self.play_ready else "disabled")
        except Exception:
            pass
        self.btn_stop.configure(state="normal" if busy else "disabled")
        if not busy:
            self._update_favorite_button()
            self.refresh_queue_summary()
            self._run_pending_auto_extract()
            self._advance_cover_pipeline()

    def on_stop(self) -> None:
        if not self.busy:
            return
        self.stop_event.set()
        self.tool.terminate_current()
        self.log("已请求停止…")

    # -- 设置 / 目录 --------------------------------------------------

    def choose_output_dir(self) -> None:
        if self.source_mode_var.get():
            self.source_mode_var.set(False)
            self._on_output_mode_change()
        folder = filedialog.askdirectory(title="选择自定义导出目录", initialdir=self.out_dir_var.get())
        if folder:
            self.out_dir_var.set(folder)
            self._out_user_edited = True
            self.cfg.set("output_dir", folder)
            self.cfg.save()
            self._update_output_hint()

    def open_output_dir(self) -> None:
        if self.source_mode_var.get():
            if self.current_job is None:
                messagebox.showinfo(APP_TITLE, "请先加载一个 SWF，或取消「输出到资源目录」使用自定义目录。")
                return
            path = self.current_job.path.parent / self._source_subdir()
        else:
            path = Path(self.out_dir_var.get() or EXPORT_DIR)
            if self.current_job is not None:
                path = path / self._pet_folder_name()
        path.mkdir(parents=True, exist_ok=True)
        self._open_path(path)

    def open_cache_dialog(self) -> None:
        CacheDialog(self)

    def open_cache_dir(self) -> None:
        path = Path(self.cfg.get("cache_dir"))
        path.mkdir(parents=True, exist_ok=True)
        self._open_path(path)

    def clear_cache(self) -> None:
        if self.busy:
            messagebox.showinfo(APP_TITLE, "请先停止当前任务。")
            return
        path = Path(self.cfg.get("cache_dir"))
        if not path.exists():
            messagebox.showinfo(APP_TITLE, "缓存目录不存在，无需清空。")
            return
        size = 0
        try:
            for root, _dirs, files in os.walk(path):
                for name in files:
                    try:
                        size += (Path(root) / name).stat().st_size
                    except OSError:
                        pass
        except OSError:
            pass
        if not messagebox.askyesno(
            APP_TITLE, f"确定清空缓存吗？\n{path}\n约 {human_size(size)}，下次使用需要重新解包。"
        ):
            return
        self._reset_playback()
        shutil.rmtree(path, ignore_errors=True)
        path.mkdir(parents=True, exist_ok=True)
        try:
            self.preview_manager.dir.mkdir(parents=True, exist_ok=True)
        except Exception:
            pass
        for job in self.job_order:
            job.animations = []
            job.status = "待解包"
            job.progress = ""
            self.refresh_queue_row(job)
        self.current_job = None
        self.current_anim = None
        self.anim_tree.delete(*self.anim_tree.get_children())
        self.anim_count_var.set("未加载文件")
        self.frame_info_var.set("—")
        self.estimate_var.set("预计尺寸：—")
        self.preview_view.set_message("缓存已清空，请重新解包")
        self.preview_photo = None
        self._update_output_hint()
        self.refresh_queue_summary()
        self.log(f"缓存已清空：{human_size(size)}")

    def _open_path(self, path: Path) -> None:
        try:
            if os.name == "nt":
                os.startfile(str(path))
            else:
                subprocess.Popen(["xdg-open", str(path)])
        except Exception as exc:
            messagebox.showerror(APP_TITLE, f"无法打开目录：{exc}")

    def cleanup_photoshop(self) -> None:
        try:
            proc = subprocess.run(
                ["powershell", "-NoProfile", "-Command",
                 "@(Get-Process Photoshop -ErrorAction SilentlyContinue).Count"],
                capture_output=True, text=True, timeout=20,
                creationflags=CREATE_NO_WINDOW,
            )
            count = int((proc.stdout or "0").strip() or "0")
        except Exception:
            count = 0
        if count <= 0:
            messagebox.showinfo(APP_TITLE, "当前没有正在运行的 Photoshop 进程。")
            return
        if not messagebox.askyesno(
            APP_TITLE,
            f"检测到 {count} 个 Photoshop 进程。\n\n"
            "强制结束会丢失其中未保存的文档。\n"
            "确认结束所有 Photoshop 进程吗？",
        ):
            return
        try:
            subprocess.run(
                ["powershell", "-NoProfile", "-Command",
                 "Stop-Process -Name Photoshop -Force -ErrorAction SilentlyContinue"],
                capture_output=True, text=True, timeout=30,
                creationflags=CREATE_NO_WINDOW,
            )
            self.status_var.set("已结束 Photoshop 进程")
            self.log("已结束后台 Photoshop 进程")
        except Exception as exc:
            messagebox.showerror(APP_TITLE, f"结束 Photoshop 失败：{exc}")


    def open_settings(self) -> None:
        if self.busy:
            return
        SettingsDialog(self)

    def show_help(self) -> None:
        messagebox.showinfo(
            APP_TITLE,
            "1. 点「添加 SWF/FLA」或「添加文件夹」，或直接把 SWF/FLA/XFL 文件或文件夹拖进窗口，加入队列。\n"
            "2. 点「批量解包」，等状态变成完成（约 5–30 秒/只）。\n"
            "3. 单击队列里已解包的文件即可预览；未解包时双击解析（XFL 直接解析；二进制 FLA 用 Animate 导出修改后的帧）。\n"
            "4. 拖动帧滑块选一帧，或点「▶ 播放」连续预览；\n"
            "   动画帧就绪后点「帧总览」可看缩略图网格，单击跳帧。\n"
            "   勾选「仅区段」可只循环/导出起止帧；点「☆ 收藏」收集候选帧。\n"
            "   需要确认发光/阴影时点「精确预览（慢）」。\n"
            "5. 预览区支持棋盘格、滚轮缩放、拖拽平移和洋葱皮；\n"
            "   右上角有 −/＋/适应/1:1，Ctrl+加号/减号也可缩放，\n"
            "   放大稍停会自动从 SVG 重新渲染高清预览。\n"
            "6. 队列下方的「批量素材包」可批量导出代表帧和 manifest.json。\n"
            "7. 需要工程文件时点「导出 FLA」，用 Animate 打开；FLA 源无需重复导出。\n\n"
            "默认保留原始画布，输出到资源目录下的「导出/原始画布」，"
            "按宠物自动分文件夹。",
        )

    def show_shortcuts(self) -> None:
        dialog = ShortcutHelpDialog(self)
        try:
            self.wait_window(dialog)
        except Exception:
            pass

    def show_about(self) -> None:
        messagebox.showinfo(
            APP_TITLE,
            f"{APP_TITLE} v{APP_VERSION}\n\n"
            "SWF / FLA → 逐帧 SVG → ImageMagick 高清透明 PNG\n"
            "用于洛克王国视频封面素材的快速提取。\n\n"
            "依赖：JPEXS FFDec（SWF）、Adobe Animate（二进制 FLA）、ImageMagick、Python 3 / Tkinter",
        )

    # -- 日志 / 状态 --------------------------------------------------

    def log(self, message: str) -> None:
        if not message:
            return
        stamp = time.strftime("%H:%M:%S")
        try:
            self.log_text.configure(state="normal")
            self.log_text.insert("end", f"[{stamp}] {message}\n")
            if int(self.log_text.index("end-1c").split(".")[0]) > 5000:
                self.log_text.delete("1.0", "500.0")
            self.log_text.see("end")
            self.log_text.configure(state="disabled")
        except Exception:
            pass

    # -- 事件循环 -----------------------------------------------------

    def poll_events(self) -> None:
        try:
            for _ in range(200):
                event = self.events.get_nowait()
                self._handle_event(event)
        except queue.Empty:
            pass
        self.after(80, self.poll_events)

    def _handle_event(self, event) -> None:
        kind = event[0]
        if kind == "log":
            self.log(event[1])
        elif kind == "job_state":
            _, job, status, progress = event
            job.status = status
            job.progress = progress
            self.refresh_queue_row(job)
        elif kind == "job_done":
            _, job, ok, msg = event
            self.refresh_queue_row(job)
            self.log(f"{job.path.name}: {msg}")
        elif kind == "batch_progress":
            _, index, total, name = event
            self.queue_progress.configure(maximum=max(1, total), value=index)
            self.status_var.set(f"解包 {index + 1}/{total}：{name}")
        elif kind == "batch_done":
            _, load_after, canceled, done, total = event
            self.set_busy(False)
            self.queue_progress.configure(value=total)
            self.status_var.set("已停止" if canceled else "解包完成")
            self.log(f"批量解包结束：成功 {done}/{total}" + ("（已停止）" if canceled else ""))
            self.refresh_queue_summary()
            if load_after is not None and load_after.animations:
                self.load_job(load_after)
            locate = self._auto_locate_after_extract
            self._auto_locate_after_extract = None
            if (locate is not None and not canceled and locate.animations
                    and not self.busy):
                self._select_queue_job(locate)
                if self.current_job is not locate:
                    self.load_job(locate)
            pipe = self._cover_pipeline
            if pipe is not None and pipe.get("stage") == "extracting":
                if canceled:
                    self._finish_cover_pipeline(canceled=True)
                else:
                    pipe["stage"] = "extracted"
                    self._advance_cover_pipeline()
        elif kind == "preview":
            _, token, path, native, error = event[:5]
            content_native = event[5] if len(event) >= 6 else native
            self._on_preview_ready(token, path, native, error, content_native)
        elif kind == "playback_progress":
            _, anim, done, total = event
            self._on_playback_progress(anim, done, total)
        elif kind == "playback_ready":
            if len(event) >= 4:
                _, anim, paths, requested_edge = event[:4]
            else:
                _, anim, paths = event
                requested_edge = None
            self._on_playback_ready(anim, paths, requested_edge)
        elif kind == "playback_error":
            _, anim, message = event
            self._on_playback_error(anim, message)
        elif kind == "playback_fit_progress":
            _, anim, done, total = event
            if (self.play_requested and not self.playing
                    and self.current_anim is not None
                    and anim.path == self.current_anim.path):
                self.status_var.set(f"正在准备平滑播放帧… {done}/{total}")
        elif kind == "playback_fit_failed":
            _, anim, size, message = event
            self.play_fit_busy_size = None
            if self.current_anim is None or anim.path != self.current_anim.path:
                return
            self.play_fit_failed_size = tuple(size)
            self.log(f"播放平滑帧生成失败，按原尺寸直接播放：{message}")
            if self.play_requested:
                self.start_playback()
        elif kind == "playback_fit_ready":
            _, anim, paths, size = event
            self.play_fit_busy_size = None
            if self.current_anim is None or anim.path != self.current_anim.path:
                return
            try:
                frames = [tk.PhotoImage(file=p) for p in paths]
            except Exception as exc:
                self.log(f"播放平滑帧加载失败：{exc}")
                self.play_fit_failed_size = tuple(size)
                if self.play_requested:
                    self.start_playback()
                return
            self.play_fit_frames = frames
            self.play_fit_paths = paths
            self.play_fit_anim = anim.path
            self.play_fit_size = tuple(size)
            if self.play_requested:
                self.start_playback()
            elif self.playing:
                self._show_play_frame(self.current_frame_index)
            elif (self.current_anim is not None
                  and self.preview_exact_seq != self.preview_token):
                self._show_play_frame(self.current_frame_index)
                self._update_onion()
        elif kind == "onion":
            _, token, path, error = event
            self._on_onion_ready(token, path, error)
        elif kind == "cache_cleaned":
            _, stats, auto = event
            self._on_cache_cleaned(stats, auto)
        elif kind == "overview_scores":
            _, dialog, scores = event
            try:
                if dialog.winfo_exists():
                    dialog.apply_recommendations(scores)
            except tk.TclError:
                pass
        elif kind == "contact_done":
            _, ok, out_path, msg = event
            try:
                self.export_progress.stop()
                self.export_progress.configure(mode="determinate", maximum=1, value=0)
            except Exception:
                pass
            self.set_busy(False)
            if ok:
                self.status_var.set("帧接触表导出完成")
                self.log(f"接触表已导出：{msg or out_path}")
                if messagebox.askyesno(APP_TITLE, "接触表已导出，打开目录吗？"):
                    self._open_path(Path(out_path).parent)
            else:
                self.status_var.set("帧接触表导出失败")
                self.log(f"帧接触表失败：{msg}")
                messagebox.showerror(APP_TITLE, f"帧接触表生成失败：{msg}")
        elif kind == "movie_progress":
            _, index, total, name = event
            self.export_progress.configure(maximum=max(1, total), value=index)
            self.status_var.set(f"渲染视频帧 {index}/{total}：{name}")
        elif kind == "psd_progress":
            _, index, total, name = event
            self.export_progress.configure(maximum=max(1, total), value=index)
            self.status_var.set(f"渲染图层 {index}/{total}：{name}")
        elif kind == "psd_heartbeat":
            self.status_var.set(event[1])
        elif kind == "psd_done":
            _, ok, out_path, count, msg = event
            self.set_busy(False)
            if ok:
                self.status_var.set("PSD 导出完成")
                self.log(f"PSD 已导出：{msg}")
                if messagebox.askyesno(APP_TITLE, "PSD 导出完成，打开输出目录吗？"):
                    self._open_path(Path(out_path).parent)
            else:
                self.status_var.set("PSD 导出失败")
                self.log(f"PSD 导出失败：{msg}")
        elif kind == "map_progress":
            _, fraction, text = event
            try:
                self.export_progress.configure(
                    mode="determinate", maximum=100, value=int(fraction * 100)
                )
            except Exception:
                pass
            self.status_var.set(text)
        elif kind == "map_done":
            _, ok, out_path, msg = event
            self.set_busy(False)
            try:
                self.export_progress.configure(mode="determinate", maximum=100, value=0)
            except Exception:
                pass
            if ok:
                self.status_var.set("地图视频导出完成")
                self.log(f"地图视频已导出：{msg}")
                if messagebox.askyesno(
                    APP_TITLE, "地图循环 MOV 已导出，打开输出目录吗？"
                ):
                    self._open_path(Path(out_path).parent)
            elif msg == "已取消":
                self.status_var.set("地图导出已取消")
                self.log("地图导出已取消")
            else:
                self.status_var.set("地图导出失败")
                self.log(f"地图导出失败：{msg}")
                messagebox.showerror(APP_TITLE, f"地图导出失败：{msg}")
        elif kind == "movie_done":
            _, ok, out_path, msg = event
            self.set_busy(False)
            if ok:
                self.status_var.set("MOV 导出完成")
                self.log(f"MOV 已导出：{msg}")
                if messagebox.askyesno(APP_TITLE, "MOV 导出完成，打开输出目录吗？"):
                    self._open_path(Path(out_path).parent)
            else:
                self.status_var.set("MOV 导出失败")
                self.log(f"MOV 导出失败：{msg}")
        elif kind == "export_progress":
            _, index, total, name = event
            self.export_progress.configure(maximum=max(1, total), value=index)
            self.status_var.set(f"导出 {index + 1}/{total}：{name}")
        elif kind == "export_done":
            _, success, total, canceled = event
            pending_quick = self.pending_quick_action
            self.pending_quick_action = None
            self._write_pending_manifests()
            self.set_busy(False)
            self.export_progress.configure(value=total)
            self.status_var.set("已停止" if canceled else "导出完成")
            self.log(f"导出结束：成功 {success}/{total}" + ("（已停止）" if canceled else ""))
            if pending_quick:
                action, quick_path = pending_quick
                if success > 0 and quick_path.is_file():
                    if action == "copy":
                        self._copy_png_to_clipboard(quick_path)
                    else:
                        self._open_png_in_photoshop(quick_path)
                else:
                    messagebox.showerror(APP_TITLE, "临时导出失败，无法完成复制/打开操作。")
            pipe = self._cover_pipeline
            if pipe is not None and pipe.get("stage") == "exporting":
                self._finish_cover_pipeline(canceled=canceled)
            elif not canceled and success > 0 and not pending_quick:
                self._apply_export_after()
            self.refresh_queue_summary()
        elif kind == "material_progress":
            _, dialog, done, total, text = event
            if self._dialog_alive(dialog):
                dialog.on_progress(done, total, text)
        elif kind == "material_log":
            self.log(event[1])
        elif kind == "material_catalog":
            _, dialog, catalog, source = event
            if self._dialog_alive(dialog):
                dialog.on_catalog(catalog, source)
        elif kind == "material_catalog_error":
            _, dialog, msg = event
            if self._dialog_alive(dialog):
                dialog.on_catalog_error(msg)
        elif kind == "material_npc_catalog":
            _, dialog, npcs, source = event
            if self._dialog_alive(dialog):
                dialog.on_npc_catalog(npcs, source)
        elif kind == "material_npc_error":
            _, dialog, msg = event
            if self._dialog_alive(dialog):
                dialog.on_npc_error(msg)
        elif kind == "material_preview":
            _, dialog, kind_name, token, path, error = event
            if self._dialog_alive(dialog):
                dialog.on_preview(kind_name, token, path, error)
        elif kind == "material_done":
            (_, dialog, ok, canceled, paths, added, failures, total,
             skipped, failed_tasks) = event
            pipeline = bool(getattr(dialog, "_pipeline_mode", False))
            auto_extract = bool(getattr(dialog, "_auto_extract_pending", False))
            added_jobs: list[SwfJob] = []
            for path in added:
                try:
                    path_obj = Path(path)
                    if path_obj.is_file() and path_obj.suffix.lower() == ".swf":
                        self.add_job(path_obj)
                        job = self.jobs.get(str(path_obj.resolve()))
                        if job is not None:
                            added_jobs.append(job)
                except Exception as exc:
                    self.log(f"加入队列失败：{path}：{exc}")
            self.refresh_queue_summary()
            self.log(
                f"在线素材下载结束：成功 {len(paths)}/{total}"
                + (f"，跳过已存在 {len(skipped)}" if skipped else "")
                + ("（已停止）" if canceled else "")
                + (f"，失败 {len(failures)}" if failures else "")
            )
            if self._dialog_alive(dialog):
                dialog.on_done(
                    ok, canceled, paths, added, failures, total,
                    skipped, failed_tasks, pipeline=pipeline,
                )
            if not canceled and added_jobs:
                self._after_download_added(
                    added_jobs, auto_extract=auto_extract, pipeline=pipeline,
                )
        elif kind == "fla_heartbeat":
            self.status_var.set(event[1])
        elif kind == "fla_done":
            _, ok, out_dir, msg = event
            self.set_busy(False)
            if ok:
                self.status_var.set("FLA 导出完成")
                self.log(f"FLA 已导出：{msg}")
                if messagebox.askyesno(APP_TITLE, "FLA 导出完成，打开输出目录吗？"):
                    self._open_path(out_dir)
            else:
                self.status_var.set("FLA 导出失败")
                self.log(f"FLA 导出失败：{msg}")

    # -- 关闭 ---------------------------------------------------------

    def on_close(self) -> None:
        if self.busy and not messagebox.askyesno(APP_TITLE, "还有任务在运行，确定退出吗？"):
            return
        self.stop_event.set()
        self.tool.terminate_current()
        self._reset_playback()
        self._cancel_playback_timers()
        self.cfg.set("output_dir", self.out_dir_var.get())
        self.cfg.set("output_mode", "source" if self.source_mode_var.get() else "custom")
        self.cfg.set("source_subdir", self.source_subdir_var.get().strip() or "导出")
        self.cfg.set("target_size", self._parse_target(silent=True) or self.cfg.get("target_size"))
        self.cfg.set("crop_mode", self._crop_mode())
        try:
            if self.state() == "normal":
                self.cfg.set("window_geometry", self.geometry())
        except Exception:
            pass
        try:
            paned = getattr(self, "paned", None)
            if paned is not None:
                width = paned.winfo_width()
                if width > 100:
                    s0 = max(0, min(width, paned.sashpos(0))) / width
                    s1 = max(0, min(width, paned.sashpos(1))) / width
                    self.cfg.set("paned_sashes", [round(s0, 4), round(s1, 4)])
        except Exception:
            pass
        self.cfg.set("log_collapsed", bool(getattr(self, "_log_collapsed", False)))
        self.cfg.set("window_topmost", bool(self.topmost_var.get()))
        self.cfg.set("compact_mode", bool(self.compact_var.get()))
        self.cfg.set(
            "export_after",
            EXPORT_AFTER_VALUES.get(self.export_after_var.get(), "none"),
        )
        try:
            self.cfg.set("last_queue", [
                str(job.path) for job in self.job_order if job.path.exists()
            ])
        except Exception:
            pass
        self.cfg.save()
        self.destroy()


# ---------------------------------------------------------------------------
# 设置窗口
# ---------------------------------------------------------------------------

class UniformCropWorker(threading.Thread):
    def __init__(self, anim: SpriteAnimation, tool: Toolchain,
                 cache_root: Path, stop_event: threading.Event,
                 out_queue: queue.Queue):
        super().__init__(daemon=True)
        self.anim = anim
        self.tool = tool
        self.cache_root = Path(cache_root)
        self.stop_event = stop_event
        self.out_queue = out_queue

    def run(self) -> None:
        try:
            crop = compute_uniform_crop(
                self.anim, self.tool, self.cache_root,
                stop_event=self.stop_event,
                on_progress=lambda done, total: self.out_queue.put(
                    ("progress", done, total)
                ),
            )
            self.out_queue.put(("done", crop))
        except Exception as exc:
            self.out_queue.put(("error", str(exc)))


class UniformCropDialog(tk.Toplevel):
    def __init__(self, app, anim: SpriteAnimation):
        super().__init__(app)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.app = app
        self.anim = anim
        self.crop = None
        self.cancelled = False
        self.queue: queue.Queue = queue.Queue()
        self.stop_event = threading.Event()
        self.title("计算统一裁剪")
        self.resizable(False, False)
        self.transient(app)
        self.grab_set()

        body = ttk.Frame(self, padding=14)
        body.pack(fill="both", expand=True)
        ttk.Label(
            body, text=f"{anim.display_name} · 正在分析 {len(anim.frames)} 帧的联合内容范围…",
        ).pack(anchor="w")
        self.progress = ttk.Progressbar(
            body, mode="determinate", maximum=max(1, len(anim.frames)),
            value=0, length=360,
        )
        self.progress.pack(fill="x", pady=(8, 6))
        self.text_var = tk.StringVar(value="0 / %d" % len(anim.frames))
        ttk.Label(body, textvariable=self.text_var, foreground="#666").pack(anchor="w")
        ttk.Button(body, text="取消", command=self._cancel).pack(
            side="right", pady=(8, 0)
        )

        self.worker = UniformCropWorker(
            anim, app.tool, Path(app.cfg.get("cache_dir")),
            self.stop_event, self.queue,
        )
        self.worker.start()
        self.after(80, self._poll)
        self.protocol("WM_DELETE_WINDOW", self._cancel)

    def _poll(self) -> None:
        if not self.winfo_exists():
            return
        try:
            while True:
                item = self.queue.get_nowait()
                if item[0] == "progress":
                    done, total = item[1], item[2]
                    self.progress.configure(maximum=max(1, total), value=done)
                    self.text_var.set(f"{done} / {total}")
                elif item[0] == "done":
                    self.crop = item[1]
                    self.destroy()
                    return
                elif item[0] == "error":
                    self.app.log(f"统一裁剪计算失败：{item[1]}")
                    self.destroy()
                    return
        except queue.Empty:
            pass
        self.after(80, self._poll)

    def _cancel(self) -> None:
        self.cancelled = True
        self.stop_event.set()
        self.destroy()


class RecommendationWorker(threading.Thread):
    """用每帧 alpha 覆盖率给出接触表/帧总览的推荐帧。"""

    def __init__(self, app, dialog, paths: list[str]):
        super().__init__(daemon=True)
        self.app = app
        self.dialog = dialog
        self.paths = paths

    def run(self) -> None:
        scores = [0.0] * len(self.paths)

        def score_one(item):
            index, path = item
            try:
                code, out, err = self.app.tool.run_capture([
                    self.app.tool.magick, str(path),
                    "-alpha", "extract", "-format", "%[fx:mean]", "info:",
                ], timeout=30)
                if code == 0 and out.strip():
                    return index, float(out.strip())
            except Exception:
                pass
            return index, 0.0

        try:
            with ThreadPoolExecutor(max_workers=4) as pool:
                for index, value in pool.map(
                    score_one, enumerate(self.paths)
                ):
                    scores[index] = value
        except Exception:
            pass
        try:
            self.app.post(("overview_scores", self.dialog, scores))
        except Exception:
            pass


class FrameOverviewDialog(tk.Toplevel):
    """用缩略图网格浏览整段动画，点击即可跳到对应帧。"""

    THUMB_MAX = 112
    COLUMNS = 8

    def __init__(self, app, anim: SpriteAnimation,
                 frames: list[tk.PhotoImage], current: int,
                 paths: list[str] | None = None):
        super().__init__(app)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.app = app
        self.anim = anim
        self.frames = frames
        self.index = -1
        self.recommended: set[int] = set()
        self.thumbs: list[tk.PhotoImage] = []
        self.labels: list[tk.Label] = []
        self.title(f"帧总览 · {anim.display_name}")
        self.geometry("1040x760")
        self.minsize(960, 520)
        self.transient(app)
        self.configure(bg="#202020")

        header = ttk.Frame(self, padding=(14, 12))
        header.pack(fill="x")
        ttk.Label(
            header, text=f"{anim.display_name} · {len(frames)} 帧",
            font=("Microsoft YaHei UI", 10, "bold"),
        ).pack(side="left")
        self.rec_var = tk.StringVar(value="分析中…")
        ttk.Label(
            header, textvariable=self.rec_var, foreground="#777",
        ).pack(side="left", padx=(12, 0))
        ttk.Button(header, text="关闭", command=self._on_close).pack(side="right")
        ttk.Label(
            header, text="单击跳转 · 双击关闭后看大图",
            foreground="#777",
        ).pack(side="right", padx=(0, 10))

        body = ttk.Frame(self, padding=(10, 0, 10, 10))
        body.pack(fill="both", expand=True)
        body.rowconfigure(0, weight=1)
        body.columnconfigure(0, weight=1)

        self.canvas = tk.Canvas(body, bg="#202020", highlightthickness=0)
        self.canvas.grid(row=0, column=0, sticky="nsew")
        ysb = ttk.Scrollbar(body, orient="vertical", command=self.canvas.yview)
        ysb.grid(row=0, column=1, sticky="ns")
        self.canvas.configure(yscrollcommand=ysb.set)

        self.inner = tk.Frame(self.canvas, bg="#202020")
        self.canvas_window = self.canvas.create_window(
            (0, 0), window=self.inner, anchor="nw"
        )
        self.inner.bind("<Configure>", self._on_inner_configure)
        self.canvas.bind("<Configure>", self._on_canvas_configure)
        self.canvas.bind("<MouseWheel>", self._on_wheel)
        self.inner.bind("<MouseWheel>", self._on_wheel)
        self.bind("<Escape>", lambda _e: self._on_close())
        self.protocol("WM_DELETE_WINDOW", self._on_close)

        self._build()
        self.set_current(current)
        self.after(80, self._scroll_to_current)
        if paths:
            RecommendationWorker(self.app, self, paths).start()

    def _on_inner_configure(self, _event=None) -> None:
        self.canvas.configure(scrollregion=self.canvas.bbox("all"))

    def _on_canvas_configure(self, event) -> None:
        self.canvas.itemconfigure(self.canvas_window, width=event.width)

    def _on_wheel(self, event) -> str:
        if event.delta:
            self.canvas.yview_scroll(-1 if event.delta > 0 else 1, "units")
        return "break"

    def _build(self) -> None:
        if not self.frames:
            return
        max_dim = max(self.frames[0].width(), self.frames[0].height())
        factor = max(1, (max_dim + self.THUMB_MAX - 1) // self.THUMB_MAX)
        for i, frame in enumerate(self.frames):
            thumb = frame.subsample(factor)
            self.thumbs.append(thumb)
            label = tk.Label(
                self.inner, image=thumb, compound="top", text=str(i + 1),
                bg="#202020", fg="#bcbcbc", relief="flat", bd=1,
                font=("Microsoft YaHei UI", 7), padx=2, pady=2,
                cursor="hand2",
            )
            label.grid(
                row=i // self.COLUMNS, column=i % self.COLUMNS,
                padx=2, pady=2,
            )
            label.bind("<Button-1>", lambda _e, index=i: self._choose(index))
            label.bind(
                "<Double-Button-1>",
                lambda _e, index=i: self._choose_and_close(index),
            )
            label.bind("<MouseWheel>", self._on_wheel)
            self.labels.append(label)

    def set_current(self, index: int) -> None:
        if not self.labels:
            return
        index = max(0, min(len(self.labels) - 1, int(index)))
        if self.index == index:
            return
        if 0 <= self.index < len(self.labels):
            self.labels[self.index].configure(
                bg="#202020", fg="#bcbcbc", relief="flat"
            )
        self.index = index
        self.labels[index].configure(
            bg="#3d5a73", fg="#ffffff", relief="solid"
        )

    def _choose(self, index: int) -> None:
        self.set_current(index)
        self.app._set_frame_index(index)

    def _choose_and_close(self, index: int) -> None:
        self._choose(index)
        self._on_close()

    def _scroll_to_current(self) -> None:
        if not self.labels or self.index < 0:
            return
        self.update_idletasks()
        label = self.labels[self.index]
        total = max(1, self.inner.winfo_height())
        y = label.winfo_y()
        self.canvas.yview_moveto(max(0.0, min(1.0, (y - 80) / total)))

    def apply_recommendations(self, scores: list[float]) -> None:
        if not self.labels or not scores:
            return
        n = min(len(self.labels), len(scores))
        if n <= 0:
            return
        best = max(range(n), key=lambda i: scores[i])
        recs = {0, best, n - 1}
        self.recommended = recs
        for i in recs:
            self.labels[i].configure(text=f"★{i + 1}")
        self.labels[best].configure(fg="#ffd166")
        self.rec_var.set(
            f"推荐：首帧 1 · 内容最大 {best + 1} · 末帧 {n}"
        )

    def _on_close(self) -> None:
        if self.app.frame_overview is self:
            self.app.frame_overview = None
        self.destroy()


class AssetPackDialog(tk.Toplevel):
    """批量素材包参数：范围、动画、代表帧和尺寸。"""

    def __init__(self, app, selected_count: int, current_named: int,
                 all_named: int, cached_jobs: int, current_total: int = 0,
                 all_total: int = 0):
        super().__init__(app)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.app = app
        self.result: dict | None = None
        self.title("批量素材包")
        self.resizable(False, False)
        self.transient(app)
        self.grab_set()

        self.scope_var = tk.StringVar(value="current")
        self.anims_var = tk.StringVar(
            value="selected" if selected_count else "named"
        )
        self.frames_var = tk.StringVar(value="trio")
        self.size_var = tk.StringVar(value="2048")
        self.filters_var = tk.BooleanVar(value=False)

        body = ttk.Frame(self, padding=14)
        body.pack(fill="both", expand=True)
        body.columnconfigure(0, weight=1)

        ttk.Label(body, text="范围：").grid(row=0, column=0, sticky="w")
        scope = ttk.Frame(body)
        scope.grid(row=1, column=0, sticky="w", padx=(16, 0), pady=(2, 6))
        ttk.Radiobutton(
            scope, text="当前 SWF", value="current", variable=self.scope_var,
            command=self._update_summary,
        ).pack(side="left")
        ttk.Radiobutton(
            scope, text=f"队列中已解包的 SWF（{cached_jobs}）",
            value="all", variable=self.scope_var,
            command=self._update_summary,
        ).pack(side="left", padx=(12, 0))

        ttk.Label(body, text="动画：").grid(row=2, column=0, sticky="w")
        anims = ttk.Frame(body)
        anims.grid(row=3, column=0, sticky="w", padx=(16, 0), pady=(2, 6))
        ttk.Radiobutton(
            anims, text=f"当前选中的动画（{selected_count}）",
            value="selected", variable=self.anims_var,
            command=self._update_summary,
        ).pack(side="left")
        ttk.Radiobutton(
            anims, text=f"所有命名动画（{current_named}）",
            value="named", variable=self.anims_var,
            command=self._update_summary,
        ).pack(side="left", padx=(12, 0))
        ttk.Radiobutton(
            anims, text="所有动画（含未命名）",
            value="all", variable=self.anims_var,
            command=self._update_summary,
        ).pack(side="left", padx=(12, 0))

        ttk.Label(body, text="每个动画导出的帧：").grid(
            row=4, column=0, sticky="w"
        )
        frames = ttk.Frame(body)
        frames.grid(row=5, column=0, sticky="w", padx=(16, 0), pady=(2, 6))
        ttk.Radiobutton(
            frames, text="首帧", value="first", variable=self.frames_var,
            command=self._update_summary,
        ).pack(side="left")
        ttk.Radiobutton(
            frames, text="首帧 + 中间帧 + 末帧", value="trio",
            variable=self.frames_var, command=self._update_summary,
        ).pack(side="left", padx=(12, 0))

        ttk.Label(body, text="最长边：").grid(row=6, column=0, sticky="w")
        size = ttk.Frame(body)
        size.grid(row=7, column=0, sticky="w", padx=(16, 0), pady=(2, 6))
        ttk.Combobox(
            size, textvariable=self.size_var, width=10, state="readonly",
            values=("1024", "1536", "2048", "3072", "4096"),
        ).pack(side="left")
        ttk.Checkbutton(
            size, text="保留滤镜（慢）", variable=self.filters_var,
        ).pack(side="left", padx=(12, 0))

        self.summary_var = tk.StringVar()
        ttk.Label(
            body, textvariable=self.summary_var, foreground="#555",
            justify="left", wraplength=560,
        ).grid(row=8, column=0, sticky="w", pady=(6, 0))

        buttons = ttk.Frame(body)
        buttons.grid(row=9, column=0, sticky="ew", pady=(10, 0))
        ttk.Button(buttons, text="取消", command=self.destroy).pack(side="right")
        ttk.Button(buttons, text="开始导出", style="Accent.TButton", command=self._ok).pack(
            side="right", padx=6
        )

        self.selected_count = selected_count
        self.current_named = current_named
        self.all_named = all_named
        self.cached_jobs = cached_jobs
        self.current_total = current_total or current_named
        self.all_total = all_total or all_named
        self._update_summary()

    def _estimate_anims(self) -> int:
        if self.scope_var.get() == "current":
            if self.anims_var.get() == "selected":
                return self.selected_count
            if self.anims_var.get() == "named":
                return self.current_named
            return self.current_total
        if self.anims_var.get() == "all":
            return self.all_total
        return self.all_named

    def _update_summary(self) -> None:
        if (self.scope_var.get() == "all"
                and self.anims_var.get() == "selected"):
            self.anims_var.set("named")
        anims = self._estimate_anims()
        per_anim = 3 if self.frames_var.get() == "trio" else 1
        total = max(0, anims * per_anim)
        if self.scope_var.get() == "current":
            out_text = str(self.app._export_out_dir() / "素材包")
        else:
            out_text = "各资源的「导出/素材包」目录"
        self.summary_var.set(
            f"约 {anims} 个动画，预计最多 {total} 张 PNG。\n"
            f"输出：{out_text}\n"
            "每个素材包目录会生成 manifest.json 清单。"
        )

    def _ok(self) -> None:
        if (self.scope_var.get() == "current"
                and self.anims_var.get() == "selected"
                and self.selected_count == 0):
            messagebox.showinfo("批量素材包", "当前没有多选动画，请先在列表里选择，或改成「所有命名动画」。", parent=self)
            return
        self.result = {
            "scope": self.scope_var.get(),
            "anims": self.anims_var.get(),
            "frames": self.frames_var.get(),
            "target": int(self.size_var.get()),
            "use_filters": bool(self.filters_var.get()),
        }
        self.destroy()


class GlobalSearchDialog(tk.Toplevel):
    """跨队列 SWF 搜索动画名称/类名/Sprite ID。"""

    def __init__(self, app):
        super().__init__(app)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.app = app
        self.records: dict[str, dict] = {}
        self.index = app.load_or_build_search_index()
        self.title("全局动画搜索")
        self.geometry("980x640")
        self.minsize(760, 460)
        self.transient(app)

        top = ttk.Frame(self, padding=(14, 12))
        top.pack(fill="x")
        ttk.Label(top, text="搜索：").pack(side="left")
        self.query_var = tk.StringVar()
        entry = ttk.Entry(top, textvariable=self.query_var)
        entry.pack(side="left", fill="x", expand=True, padx=(0, 6))
        entry.bind("<Return>", lambda _e: self.refresh())
        ttk.Button(top, text="搜索", command=self.refresh).pack(side="left")
        ttk.Button(top, text="重建索引", command=self._rebuild).pack(
            side="left", padx=(4, 0)
        )
        self.count_var = tk.StringVar()
        ttk.Label(
            top, textvariable=self.count_var, foreground="#666",
        ).pack(side="right", padx=(8, 0))

        body = ttk.Frame(self, padding=(14, 0, 14, 10))
        body.pack(fill="both", expand=True)
        body.rowconfigure(0, weight=1)
        body.columnconfigure(0, weight=1)
        self.tree = ttk.Treeview(
            body, columns=("pet", "anim", "sprite", "frames"),
            show="headings", selectmode="browse",
        )
        for key, text, width in (
            ("pet", "资源", 220),
            ("anim", "动画", 260),
            ("sprite", "Sprite ID", 90),
            ("frames", "帧数", 70),
        ):
            self.tree.heading(key, text=text)
            self.tree.column(
                key, width=width, anchor="w",
                stretch=(key in ("pet", "anim")),
            )
        self.tree.grid(row=0, column=0, sticky="nsew")
        ysb = ttk.Scrollbar(body, orient="vertical", command=self.tree.yview)
        ysb.grid(row=0, column=1, sticky="ns")
        self.tree.configure(yscrollcommand=ysb.set)
        self.tree.bind("<Double-1>", lambda _e: self._jump())
        self.tree.bind("<Return>", lambda _e: self._jump())

        buttons = ttk.Frame(self, padding=(14, 0, 14, 12))
        buttons.pack(fill="x")
        ttk.Button(buttons, text="关闭", command=self.destroy).pack(side="right")
        ttk.Button(
            buttons, text="跳到选中动画", style="Accent.TButton", command=self._jump,
        ).pack(side="right", padx=6)

        self.refresh()
        entry.focus_set()

    @staticmethod
    def _fuzzy(query: str, text: str) -> bool:
        if query in text:
            return True
        pos = 0
        for ch in text:
            if pos < len(query) and ch == query[pos]:
                pos += 1
                if pos == len(query):
                    return True
        return False

    def _rebuild(self) -> None:
        self.index = self.app.load_or_build_search_index(force=True)
        self.refresh()

    def refresh(self) -> None:
        self.tree.delete(*self.tree.get_children())
        self.records = {}
        query = self.query_var.get().strip().lower()
        results = [r for r in self.index if isinstance(r, dict)]
        if query:
            tokens = [t for t in query.split() if t]
            filtered = []
            for record in results:
                hay = " ".join((
                    str(record.get("pet", "")),
                    Path(str(record.get("swf", ""))).name,
                    str(record.get("label", "")),
                    str(record.get("cn", "")),
                    str(record.get("display", "")),
                    str(record.get("sprite_id", "")),
                    ANIMATION_PINYIN.get(str(record.get("cn", "")), ""),
                    ANIMATION_PINYIN.get(str(record.get("display", "")), ""),
                )).lower()
                if all(t in hay for t in tokens) or self._fuzzy(query, hay):
                    filtered.append(record)
            results = filtered
        results.sort(key=lambda r: (
            0 if r.get("label") else 1,
            str(r.get("pet", "")).lower(),
            str(r.get("display", "")).lower(),
            int(r.get("sprite_id", 0)),
        ))
        total = len(results)
        for i, record in enumerate(results[:500]):
            iid = str(i)
            self.tree.insert(
                "", "end", iid=iid,
                values=(
                    record.get("pet", ""),
                    record.get("display", ""),
                    record.get("sprite_id", ""),
                    record.get("frames", ""),
                ),
            )
            self.records[iid] = record
        suffix = f"（显示前 500 / 共 {total}）" if total > 500 else ""
        self.count_var.set(f"{total} 个动画{suffix}")

    def _jump(self) -> None:
        selection = self.tree.selection()
        if not selection:
            return
        record = self.records.get(selection[0])
        if record is None:
            return
        swf = Path(str(record.get("swf", "")))
        job = self.app._find_job_for_swf(str(swf))
        if job is None and swf.is_file():
            self.app.add_job(swf)
            job = self.app._find_job_for_swf(str(swf))
        if job is None:
            messagebox.showinfo("全局搜索", "这个 SWF 不在队列里或文件不存在。", parent=self)
            return
        if not job.animations and job.is_cached():
            job.scan()
        anim_path = str(record.get("anim", ""))
        anim = next(
            (a for a in job.animations if str(a.path) == anim_path), None
        )
        if anim is None:
            try:
                sprite_id = int(record.get("sprite_id", -1))
            except Exception:
                sprite_id = -1
            anim = next(
                (a for a in job.animations if a.sprite_id == sprite_id), None
            )
        if anim is None:
            messagebox.showinfo("全局搜索", "找不到对应动画，请重建索引。", parent=self)
            return
        if self.app.jump_to_global_animation(job, anim):
            self.destroy()


class FavoritesDialog(tk.Toplevel):
    """收藏帧列表：跳转、移除或一次性导出。"""

    def __init__(self, app):
        super().__init__(app)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.app = app
        self.records: dict[str, dict] = {}
        self.title(f"收藏夹 · {len(app.favorites)} 帧")
        self.geometry("1040x640")
        self.minsize(840, 480)
        self.transient(app)
        self.grab_set()

        header = ttk.Frame(self, padding=(14, 12))
        header.pack(fill="x")
        ttk.Label(
            header, text="单击选中 · 双击跳转；导出的收藏帧会放在各资源的「收藏帧」目录。",
            foreground="#666",
        ).pack(side="left")

        body = ttk.Frame(self, padding=(14, 0, 14, 10))
        body.pack(fill="both", expand=True)
        body.rowconfigure(0, weight=1)
        body.columnconfigure(0, weight=1)
        self.tree = ttk.Treeview(
            body, columns=("anim", "frame", "pet", "file"),
            show="headings", selectmode="extended",
        )
        for key, text, width in (
            ("anim", "动画", 180),
            ("frame", "帧", 60),
            ("pet", "资源", 180),
            ("file", "缓存文件", 420),
        ):
            self.tree.heading(key, text=text)
            self.tree.column(key, width=width, anchor="w",
                             stretch=(key in ("anim", "pet", "file")))
        self.tree.grid(row=0, column=0, sticky="nsew")
        ysb = ttk.Scrollbar(body, orient="vertical", command=self.tree.yview)
        ysb.grid(row=0, column=1, sticky="ns")
        self.tree.configure(yscrollcommand=ysb.set)
        self.tree.bind("<Double-1>", lambda _e: self._jump())

        buttons = ttk.Frame(self, padding=(14, 0, 14, 12))
        buttons.pack(fill="x")
        ttk.Button(buttons, text="关闭", command=self.destroy).pack(side="right")
        ttk.Button(
            buttons, text="导出全部收藏帧", style="Accent.TButton", command=self._export_all,
        ).pack(side="right", padx=6)
        ttk.Button(buttons, text="移除选中", command=self._remove).pack(
            side="left", padx=(0, 6)
        )
        ttk.Button(buttons, text="跳到选中帧", command=self._jump).pack(side="left")
        self.refresh()

    def refresh(self) -> None:
        self.tree.delete(*self.tree.get_children())
        self.records = {}
        for i, record in enumerate(self.app.favorites):
            iid = str(i)
            swwf = Path(str(record.get("swf", "")))
            pet = swwf.parent.name or swwf.stem
            display = str(record.get("display", "")) or Path(
                str(record.get("anim", ""))
            ).name
            self.tree.insert(
                "", "end", iid=iid,
                values=(
                    display,
                    record.get("frame_no", ""),
                    pet,
                    Path(str(record.get("anim", ""))) / str(record.get("frame", "")),
                ),
            )
            self.records[iid] = record
        self.title(f"收藏夹 · {len(self.app.favorites)} 帧")

    def _selected_records(self) -> list[dict]:
        return [
            self.records[iid] for iid in self.tree.selection()
            if iid in self.records
        ]

    def _jump(self) -> None:
        records = self._selected_records()
        if not records:
            return
        if len(records) > 1:
            messagebox.showinfo("收藏夹", "跳转只能选一个收藏帧。", parent=self)
            return
        if self.app.jump_to_favorite(records[0]):
            self.destroy()

    def _remove(self) -> None:
        records = self._selected_records()
        if not records:
            return
        if not messagebox.askyesno(
            "收藏夹", f"移除 {len(records)} 个收藏记录？", parent=self
        ):
            return
        self.app.remove_favorites(records)
        self.refresh()

    def _export_all(self) -> None:
        self.app.export_favorites()
        self.destroy()


class LayeredVectorDialog(tk.Toplevel):
    """选择当前帧分层 SVG 或当前动画 FLA。"""

    def __init__(self, app, anim: SpriteAnimation):
        super().__init__(app)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.app = app
        self.result: str | None = None
        self.title("导出分层矢量")
        self.resizable(False, False)
        self.transient(app)
        self.grab_set()
        self.choice = tk.StringVar(value="svg")

        body = ttk.Frame(self, padding=14)
        body.pack(fill="both", expand=True)
        body.columnconfigure(0, weight=1)
        ttk.Label(
            body, text=f"{anim.display_name} · 第 {app.current_frame_index + 1} 帧",
            font=("Microsoft YaHei UI", 10, "bold"),
        ).grid(row=0, column=0, sticky="w", pady=(0, 8))
        ttk.Radiobutton(
            body, text="当前帧 → 分层 SVG（每个部件一个组）",
            value="svg", variable=self.choice,
        ).grid(row=1, column=0, sticky="w")
        ttk.Label(
            body, text="单文件、矢量、画布裁到内容；Illustrator / Inkscape 按组编辑。",
            foreground="#666",
        ).grid(row=2, column=0, sticky="w", padx=(22, 0), pady=(0, 8))
        ttk.Radiobutton(
            body, text="当前动画 → FLA（整段时间轴，Animate 可编辑）",
            value="fla", variable=self.choice,
        ).grid(row=3, column=0, sticky="w")
        ttk.Label(
            body, text="由 FFDec 重建工程并裁剪依赖，单只约 20 秒–2 分钟；包含整段动画帧。",
            foreground="#666",
        ).grid(row=4, column=0, sticky="w", padx=(22, 0))
        buttons = ttk.Frame(body)
        buttons.grid(row=5, column=0, sticky="ew", pady=(12, 0))
        ttk.Button(buttons, text="取消", command=self.destroy).pack(side="right")
        ttk.Button(buttons, text="继续", style="Accent.TButton", command=self._ok).pack(
            side="right", padx=6
        )

    def _ok(self) -> None:
        self.result = self.choice.get()
        self.destroy()


class ContactSheetDialog(tk.Toplevel):
    """帧接触表参数窗口。"""

    BACKGROUNDS = (
        ("透明", "none"),
        ("白色", "white"),
        ("深灰", "#202020"),
        ("黑色", "black"),
    )

    def __init__(self, app, anim: SpriteAnimation, count: int,
                 out_dir: Path, range_text: str):
        super().__init__(app)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.app = app
        self.result: dict | None = None
        self.title("导出帧接触表")
        self.resizable(False, False)
        self.transient(app)
        self.grab_set()

        self.columns_var = tk.StringVar(value="8")
        self.cell_var = tk.StringVar(value="240")
        self.bg_var = tk.StringVar(value=self.BACKGROUNDS[0][0])
        self.labels_var = tk.BooleanVar(value=True)

        body = ttk.Frame(self, padding=14)
        body.pack(fill="both", expand=True)
        body.columnconfigure(1, weight=1)

        ttk.Label(body, text="内容：").grid(row=0, column=0, sticky="w")
        ttk.Label(
            body, text=f"{anim.display_name} · {range_text} · {count} 帧",
            foreground="#555",
        ).grid(row=0, column=1, columnspan=3, sticky="w")

        ttk.Label(body, text="每行列数：").grid(row=1, column=0, sticky="w", pady=4)
        ttk.Combobox(
            body, textvariable=self.columns_var, width=8, state="readonly",
            values=("4", "6", "8", "10", "12"),
        ).grid(row=1, column=1, sticky="w")

        ttk.Label(body, text="单格大小：").grid(row=2, column=0, sticky="w", pady=4)
        ttk.Combobox(
            body, textvariable=self.cell_var, width=8, state="readonly",
            values=("160", "240", "320", "400"),
        ).grid(row=2, column=1, sticky="w")
        ttk.Label(body, text="px", foreground="#666").grid(
            row=2, column=2, sticky="w", padx=(4, 0)
        )

        ttk.Label(body, text="背景：").grid(row=3, column=0, sticky="w", pady=4)
        ttk.Combobox(
            body, textvariable=self.bg_var, width=8, state="readonly",
            values=[x[0] for x in self.BACKGROUNDS],
        ).grid(row=3, column=1, sticky="w")

        ttk.Checkbutton(
            body, text="每格显示帧号", variable=self.labels_var,
        ).grid(row=4, column=1, columnspan=2, sticky="w", pady=(4, 0))

        ttk.Label(body, text="输出目录：").grid(row=5, column=0, sticky="w", pady=(8, 0))
        ttk.Label(body, text=str(out_dir), foreground="#555").grid(
            row=5, column=1, columnspan=2, sticky="w", pady=(8, 0)
        )

        buttons = ttk.Frame(body)
        buttons.grid(row=6, column=0, columnspan=3, sticky="ew", pady=(12, 0))
        ttk.Button(buttons, text="取消", command=self.destroy).pack(side="right")
        ttk.Button(buttons, text="开始导出", style="Accent.TButton", command=self._ok).pack(
            side="right", padx=6
        )

    def _ok(self) -> None:
        self.result = {
            "columns": int(self.columns_var.get()),
            "cell": int(self.cell_var.get()),
            "background": dict(self.BACKGROUNDS).get(self.bg_var.get(), "none"),
            "labels": bool(self.labels_var.get()),
        }
        self.destroy()


class PsdDialog(tk.Toplevel):
    """当前帧导出多图层 PSD 的参数窗口。"""

    def __init__(self, app, anim: SpriteAnimation, out_dir: Path,
                 layer_count: int):
        super().__init__(app)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.app = app
        self.result: dict | None = None
        self.title("导出多图层 PSD")
        self.resizable(False, False)
        self.transient(app)
        self.grab_set()

        self.size_var = tk.StringVar(value="2048")
        self.filters_var = tk.BooleanVar(value=False)
        self.seams_var = tk.BooleanVar(value=True)
        self.classify_var = tk.BooleanVar(value=True)
        self.main_only_var = tk.BooleanVar(value=False)
        self.crop_to_content_var = tk.BooleanVar(value=True)

        body = ttk.Frame(self, padding=14)
        body.pack(fill="both", expand=True)
        body.columnconfigure(1, weight=1)

        ttk.Label(body, text="输出目录：").grid(row=0, column=0, sticky="w", pady=4)
        ttk.Label(body, text=str(out_dir), foreground="#555").grid(
            row=0, column=1, columnspan=2, sticky="w"
        )

        ttk.Label(body, text="最长边：").grid(row=1, column=0, sticky="w", pady=4)
        ttk.Combobox(
            body, textvariable=self.size_var, width=12, state="readonly",
            values=("1024", "1536", "2048", "3072", "4096"),
        ).grid(row=1, column=1, sticky="w")

        ttk.Checkbutton(
            body, text="保留滤镜（慢，但保留发光/阴影）", variable=self.filters_var,
        ).grid(row=2, column=1, columnspan=2, sticky="w", pady=(6, 0))
        ttk.Checkbutton(
            body, text="修复图层接缝（推荐，增加约 10–60 秒）",
            variable=self.seams_var,
        ).grid(row=3, column=1, columnspan=2, sticky="w", pady=(2, 0))
        ttk.Checkbutton(
            body, text="整理图层：按覆盖率标记主体层 / 细节层",
            variable=self.classify_var,
        ).grid(row=4, column=1, columnspan=2, sticky="w", pady=(2, 0))
        ttk.Checkbutton(
            body, text="只导出主体层（过滤小特效/细节）",
            variable=self.main_only_var,
        ).grid(row=5, column=1, columnspan=2, sticky="w", pady=(2, 0))
        ttk.Checkbutton(
            body, text="裁剪到当前帧内容（推荐，避免空白舞台）",
            variable=self.crop_to_content_var,
        ).grid(row=6, column=1, columnspan=2, sticky="w", pady=(2, 0))

        ttk.Label(
            body,
            text=f"当前帧可拆出约 {layer_count} 个图层；合成由 Photoshop 完成。",
            foreground="#666",
        ).grid(row=7, column=0, columnspan=3, sticky="w", pady=(6, 0))

        buttons = ttk.Frame(body)
        buttons.grid(row=8, column=0, columnspan=3, sticky="ew", pady=(10, 0))
        ttk.Button(buttons, text="取消", command=self.destroy).pack(side="right")
        ttk.Button(buttons, text="开始导出", style="Accent.TButton", command=self._ok).pack(side="right", padx=6)

    def _ok(self) -> None:
        try:
            target = int(self.size_var.get())
        except Exception:
            messagebox.showerror("导出 PSD", "尺寸无效。", parent=self)
            return
        self.result = {
            "target": target,
            "use_filters": bool(self.filters_var.get()),
            "fix_seams": bool(self.seams_var.get()),
            "classify_layers": bool(self.classify_var.get()),
            "main_only": bool(self.main_only_var.get()),
            "crop_to_content": bool(self.crop_to_content_var.get()),
        }
        self.destroy()


class MovDialog(tk.Toplevel):
    """MOV 导出参数窗口。"""

    CODECS = (
        ("ProRes 4444（透明，推荐）", "prores4444"),
        ("QuickTime RLE（透明，无损大文件）", "qtrle"),
        ("H.264（不透明，高画质）", "h264"),
    )
    QUALITIES = (
        ("小体积", 1500),
        ("标准", 3000),
        ("高画质", 6000),
    )

    def __init__(self, app, anim: SpriteAnimation, out_dir: Path,
                 default_fps: float, frame_range: tuple[int, int] | None = None):
        super().__init__(app)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.app = app
        self.anim = anim
        self.out_dir = Path(out_dir)
        self.frame_range = frame_range
        self.result: dict | None = None
        self.title("导出 MOV")
        self.resizable(False, False)
        self.transient(app)
        self.grab_set()

        self.size_var = tk.StringVar(value="1920")
        self.fps_var = tk.StringVar(value=f"{default_fps:.0f}")
        self.codec_var = tk.StringVar(value=self.CODECS[0][0])
        self.quality_var = tk.StringVar(value=self.QUALITIES[2][0])
        self.filters_var = tk.BooleanVar(value=True)

        body = ttk.Frame(self, padding=14)
        body.pack(fill="both", expand=True)
        body.columnconfigure(1, weight=1)

        ttk.Label(body, text="输出目录：").grid(row=0, column=0, sticky="w", pady=4)
        ttk.Label(body, text=str(self.out_dir), foreground="#555").grid(
            row=0, column=1, columnspan=2, sticky="w"
        )

        ttk.Label(body, text="最长边：").grid(row=1, column=0, sticky="w", pady=4)
        ttk.Combobox(
            body, textvariable=self.size_var, width=12, state="readonly",
            values=("1280", "1920", "2560", "3840"),
        ).grid(row=1, column=1, sticky="w")

        ttk.Label(body, text="帧率：").grid(row=2, column=0, sticky="w", pady=4)
        ttk.Spinbox(
            body, from_=1, to=60, width=8, textvariable=self.fps_var,
        ).grid(row=2, column=1, sticky="w")
        ttk.Label(body, text=f"（源 {default_fps:.0f}fps）", foreground="#666").grid(
            row=2, column=2, sticky="w", padx=(6, 0)
        )

        ttk.Label(body, text="编码：").grid(row=3, column=0, sticky="w", pady=4)
        ttk.Combobox(
            body, textvariable=self.codec_var, width=34, state="readonly",
            values=[text for text, _ in self.CODECS],
        ).grid(row=3, column=1, columnspan=2, sticky="w")

        ttk.Label(body, text="ProRes 码率：").grid(row=4, column=0, sticky="w", pady=4)
        ttk.Combobox(
            body, textvariable=self.quality_var, width=20, state="readonly",
            values=[text for text, _ in self.QUALITIES],
        ).grid(row=4, column=1, sticky="w")

        ttk.Checkbutton(
            body, text="保留滤镜（慢，但保留发光/阴影）", variable=self.filters_var,
        ).grid(row=5, column=1, columnspan=2, sticky="w", pady=(6, 0))

        if frame_range is not None:
            start, end = frame_range
            frame_count = end - start + 1
            range_text = (
                f"导出区段第 {start + 1}–{end + 1} 帧（{frame_count} 帧），"
                f"时长约 {frame_count / max(1.0, default_fps):.1f} 秒；"
            )
        else:
            frame_count = len(anim.frames)
            range_text = (
                f"帧数 {frame_count}，时长约 "
                f"{frame_count / max(1.0, default_fps):.1f} 秒；"
            )
        ttk.Label(
            body, text=range_text + "所有帧使用同一舞台画布，不会抖。",
            foreground="#666",
        ).grid(row=6, column=0, columnspan=3, sticky="w", pady=(6, 0))

        buttons = ttk.Frame(body)
        buttons.grid(row=7, column=0, columnspan=3, sticky="ew", pady=(10, 0))
        ttk.Button(buttons, text="取消", command=self.destroy).pack(side="right")
        ttk.Button(buttons, text="开始导出", style="Accent.TButton", command=self._ok).pack(side="right", padx=6)

    def _ok(self) -> None:
        try:
            target = int(self.size_var.get())
            fps = max(1.0, min(60.0, float(self.fps_var.get())))
        except Exception:
            messagebox.showerror("导出 MOV", "帧率/尺寸无效。", parent=self)
            return
        codec_text = self.codec_var.get()
        codec = dict(self.CODECS).get(codec_text, "prores4444")
        self.result = {
            "target": target,
            "fps": fps,
            "codec": codec,
            "use_filters": bool(self.filters_var.get()),
            "bits_per_mb": dict(self.QUALITIES).get(self.quality_var.get(), 3000),
        }
        self.destroy()


class MapExportWorker(threading.Thread):
    """后台执行地图 SWF → 循环 MOV 导出。"""

    def __init__(self, app, tool: Toolchain, options: MapExportOptions,
                 cache_root: Path):
        super().__init__(daemon=True)
        self.app = app
        self.tool = tool
        self.options = options
        self.cache_root = Path(cache_root)

    def run(self) -> None:
        try:
            exporter = MapExporter(self.tool, self.cache_root)
            out_path = exporter.export(self.options)
            detail = str(out_path)
            self.app.post(("map_done", True, out_path, detail))
        except MapExportError as exc:
            message = str(exc)
            self.app.post((
                "map_done", False, None, message,
            ))
        except Exception as exc:
            self.app.post(("map_done", False, None, str(exc)))


class MapExportDialog(tk.Toplevel):
    """地图循环 MOV 导出参数窗口。"""

    RESOLUTIONS = (
        ("4096（4K）", 4096),
        ("3840（4K UHD）", 3840),
        ("2560（2K）", 2560),
        ("1920（1080p）", 1920),
        ("自定义", None),
    )
    CODECS = (
        ("H.264（高画质，推荐）", "h264"),
        ("ProRes 422 HQ（高码率，适合剪辑）", "prores"),
    )

    def __init__(self, app, default_swf: Path | None = None,
                 default_out_dir: Path | None = None,
                 initial_dir: str | None = None):
        super().__init__(app)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.app = app
        self.initial_dir = initial_dir or str(Path.home())
        self._auto_out_dir = str(default_out_dir) if default_out_dir else ""
        self._out_user_edited = False
        self.result: dict | None = None
        self.title("导出地图循环视频")
        self.resizable(False, False)
        self.transient(app)
        self.grab_set()

        self.swf_var = tk.StringVar(value=str(default_swf) if default_swf else "")
        self.out_dir_var = tk.StringVar(
            value=str(default_out_dir) if default_out_dir else ""
        )
        self.filename_var = tk.StringVar(value="")
        default_target = 4096
        try:
            configured = int(app.cfg.get("target_size", 4096))
            if 256 <= configured <= 8192:
                default_target = configured
        except Exception:
            pass
        labels = [text for text, _ in self.RESOLUTIONS]
        matched = None
        for text, value in self.RESOLUTIONS:
            if value == default_target:
                matched = text
                break
        self.size_var = tk.StringVar(value=matched or "自定义")
        self.custom_size_var = tk.StringVar(value=str(default_target))
        self.fps_var = tk.StringVar(value="")
        self.duration_var = tk.StringVar(value="10")
        self.codec_var = tk.StringVar(value=self.CODECS[0][0])
        self.hint_var = tk.StringVar(value="")

        body = ttk.Frame(self, padding=14)
        body.pack(fill="both", expand=True)
        body.columnconfigure(1, weight=1)

        ttk.Label(body, text="地图 SWF：").grid(row=0, column=0, sticky="w", pady=4)
        ttk.Entry(body, textvariable=self.swf_var, width=52).grid(
            row=0, column=1, sticky="ew", padx=(4, 4)
        )
        ttk.Button(body, text="选择…", command=self._browse_swf).grid(
            row=0, column=2, sticky="w"
        )

        ttk.Label(body, text="输出目录：").grid(row=1, column=0, sticky="w", pady=4)
        ttk.Entry(body, textvariable=self.out_dir_var, width=52).grid(
            row=1, column=1, sticky="ew", padx=(4, 4)
        )
        ttk.Button(body, text="选择…", command=self._browse_out).grid(
            row=1, column=2, sticky="w"
        )

        ttk.Label(body, text="文件名：").grid(row=2, column=0, sticky="w", pady=4)
        ttk.Entry(body, textvariable=self.filename_var, width=52).grid(
            row=2, column=1, columnspan=2, sticky="ew", padx=(4, 0)
        )
        ttk.Label(
            body, text="留空自动命名：场景名_4K_loop.mov",
            foreground="#666",
        ).grid(row=3, column=1, columnspan=2, sticky="w", padx=(4, 0))

        ttk.Label(body, text="分辨率：").grid(row=4, column=0, sticky="w", pady=4)
        size_box = ttk.Frame(body)
        size_box.grid(row=4, column=1, columnspan=2, sticky="w", padx=(4, 0))
        self.size_combo = ttk.Combobox(
            size_box, textvariable=self.size_var, width=18, state="readonly",
            values=labels,
        )
        self.size_combo.pack(side="left")
        self.size_combo.bind("<<ComboboxSelected>>", self._on_size_change)
        self.custom_spin = ttk.Spinbox(
            size_box, from_=256, to=8192, increment=128, width=8,
            textvariable=self.custom_size_var,
        )
        self.custom_spin.pack(side="left", padx=(8, 0))
        ttk.Label(size_box, text="px（长边）", foreground="#666").pack(
            side="left", padx=(4, 0)
        )

        ttk.Label(body, text="帧率：").grid(row=5, column=0, sticky="w", pady=4)
        fps_box = ttk.Frame(body)
        fps_box.grid(row=5, column=1, columnspan=2, sticky="w", padx=(4, 0))
        ttk.Entry(fps_box, textvariable=self.fps_var, width=8).pack(side="left")
        ttk.Label(
            fps_box, text="留空使用地图源帧率", foreground="#666"
        ).pack(side="left", padx=(6, 0))

        ttk.Label(body, text="导出时长：").grid(row=6, column=0, sticky="w", pady=4)
        dur_box = ttk.Frame(body)
        dur_box.grid(row=6, column=1, columnspan=2, sticky="w", padx=(4, 0))
        ttk.Spinbox(
            dur_box, from_=1, to=120, increment=1, width=8,
            textvariable=self.duration_var,
        ).pack(side="left")
        ttk.Label(
            dur_box, text="秒（按完整循环向上取整）", foreground="#666"
        ).pack(side="left", padx=(6, 0))

        ttk.Label(body, text="编码：").grid(row=7, column=0, sticky="w", pady=4)
        ttk.Combobox(
            body, textvariable=self.codec_var, width=38, state="readonly",
            values=[text for text, _ in self.CODECS],
        ).grid(row=7, column=1, columnspan=2, sticky="w", padx=(4, 0))

        ttk.Label(
            body,
            text=(
                "自动识别背景图、构造函数里的隐藏/移除/初始帧，以及所有自动循环播放的\n"
                "Sprite；按最小公倍数合成无缝循环，奇数尺寸会自动裁掉 1px 以满足编码要求。"
            ),
            foreground="#555", justify="left",
        ).grid(row=8, column=0, columnspan=3, sticky="w", pady=(10, 0))

        self.hint_label = ttk.Label(body, textvariable=self.hint_var, foreground="#a33")
        self.hint_label.grid(row=9, column=0, columnspan=3, sticky="w", pady=(4, 0))
        self._on_size_change()

        buttons = ttk.Frame(body)
        buttons.grid(row=10, column=0, columnspan=3, sticky="ew", pady=(12, 0))
        ttk.Button(buttons, text="取消", command=self.destroy).pack(side="right")
        ttk.Button(buttons, text="开始导出", style="Accent.TButton", command=self._ok).pack(side="right", padx=6)

    def _on_size_change(self, _event=None):
        custom = self.size_var.get() == "自定义"
        try:
            self.custom_spin.configure(state="normal" if custom else "disabled")
        except Exception:
            pass

    def _browse_swf(self):
        path = filedialog.askopenfilename(
            parent=self,
            title="选择地图 scene.swf",
            initialdir=self.initial_dir,
            filetypes=[("Flash 场景 SWF", "*.swf"), ("所有文件", "*.*")],
        )
        if not path:
            return
        self.swf_var.set(path)
        self.initial_dir = str(Path(path).parent)
        if self.app.source_mode_var.get() and not self._out_user_edited:
            new_out = str(Path(path).parent / self.app._source_subdir())
            self.out_dir_var.set(new_out)
            self._auto_out_dir = new_out

    def _browse_out(self):
        folder = filedialog.askdirectory(
            parent=self,
            title="选择地图视频输出目录",
            initialdir=self.out_dir_var.get() or self.initial_dir,
        )
        if folder:
            self.out_dir_var.set(folder)
            self._out_user_edited = True

    def _ok(self):
        swf_text = self.swf_var.get().strip().strip('"')
        if not swf_text:
            messagebox.showerror("导出地图", "请选择地图 SWF 文件。", parent=self)
            return
        swf = Path(swf_text)
        if not swf.is_file():
            messagebox.showerror("导出地图", f"找不到文件：\n{swf}", parent=self)
            return
        out_text = self.out_dir_var.get().strip().strip('"')
        if not out_text:
            messagebox.showerror("导出地图", "请选择输出目录。", parent=self)
            return
        if self.size_var.get() == "自定义":
            try:
                target = int(self.custom_size_var.get())
            except Exception:
                messagebox.showerror("导出地图", "自定义分辨率无效。", parent=self)
                return
        else:
            target = dict(self.RESOLUTIONS).get(self.size_var.get()) or 4096
        if not (256 <= target <= 8192):
            messagebox.showerror("导出地图", "分辨率需在 256–8192 之间。", parent=self)
            return
        fps_text = self.fps_var.get().strip()
        fps = None
        if fps_text:
            try:
                fps = float(fps_text)
            except Exception:
                messagebox.showerror("导出地图", "帧率无效。", parent=self)
                return
            if not (1.0 <= fps <= 60.0):
                messagebox.showerror("导出地图", "帧率需在 1–60 之间。", parent=self)
                return
        try:
            duration = float(self.duration_var.get())
        except Exception:
            messagebox.showerror("导出地图", "导出时长无效。", parent=self)
            return
        if not (1.0 <= duration <= 120.0):
            messagebox.showerror("导出地图", "导出时长需在 1–120 秒之间。", parent=self)
            return
        filename = self.filename_var.get().strip().strip('"')
        if filename:
            filename = safe_name(Path(filename).name, 120)
            if not filename.lower().endswith(".mov"):
                filename += ".mov"
        codec = dict(self.CODECS).get(self.codec_var.get(), "h264")
        self.result = {
            "swf": str(swf),
            "out_dir": out_text,
            "filename": filename,
            "target": target,
            "fps": fps,
            "duration": duration,
            "codec": codec,
        }
        self.destroy()


class MaterialDownloadDialog(tk.Toplevel):
    """在线素材下载：官方 CDN 的宠物动作 / 待机 SWF、图标、地图场景、NPC。"""

    MAX_LIST_ROWS = 400
    CONFIRM_DOWNLOAD_THRESHOLD = 20
    PREVIEW_W = 260
    PREVIEW_H = 230
    RECENT_LIMIT = 200
    RECENT_TYPE_LABELS = {
        "pet": "宠物", "skin": "皮肤", "skill": "技能", "map": "地图",
        "npc": "NPC", "talent": "天赋", "equipment": "装备", "weather": "天气",
    }
    TAB_KINDS = ("pet", "skin", "skill", "map", "npc", "other", "recent")
    SORT_LABELS = {
        "recent": {"time": "时间", "type": "类型", "name": "名称", "id": "编号"},
        "pet": {
            "id": "编号", "name": "名称", "skins": "皮肤",
            "src": "动作 SWF", "icon": "图标 PNG",
        },
        "skin": {
            "id": "皮肤编号", "name": "皮肤名称", "pet": "对应宠物",
            "src": "动作 SWF", "icon": "图标 PNG",
        },
        "skill": {
            "id": "技能编号", "name": "技能名称", "property": "属性",
            "power": "威力", "pp": "PP", "type": "类型", "src": "特效文件",
        },
        "map": {"id": "地图编号", "name": "场景名称", "bgm": "背景音乐"},
        "npc": {"id": "NPC 编号", "name": "名称", "remark": "备注"},
        "other": {"id": "编号", "name": "名称", "meta": "类型", "desc": "说明"},
    }

    def __init__(self, app):
        super().__init__(app)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.app = app
        self.pets: list[dict] = []
        self.pets_by_id: dict[str, dict] = {}
        self.skins: list[dict] = []
        self.skins_by_id: dict[str, dict] = {}
        self.skins_by_pet: dict[str, list[dict]] = {}
        self.npcs: list[dict] = []
        self.npcs_by_id: dict[str, dict] = {}
        self.maps: list[dict] = []
        self.maps_by_id: dict[str, dict] = {}
        self.skills: list[dict] = []
        self.skills_by_id: dict[str, dict] = {}
        self.talents: list[dict] = []
        self.equipment: list[dict] = []
        self.weather: list[dict] = []
        self.other_items: list[dict] = []
        self.other_by_id: dict[str, dict] = {}
        self._pending_map_tasks: list[DownloadTask] = []
        self._last_root: Path | None = None
        self._last_failed_tasks: list[DownloadTask] = []
        self._result_dialog: DownloadResultDialog | None = None
        self._catalog_snapshot: dict | None = None
        self._auto_extract_pending = False
        self._pipeline_mode = False
        self._drag_state: dict | None = None
        self._recent_search_after = None
        self.worker: MaterialDownloadWorker | None = None
        self.catalog_worker: threading.Thread | None = None
        self.npc_worker: threading.Thread | None = None
        self.stop_event = threading.Event()
        self.running = False
        self._search_after = None
        self._skin_search_after = None
        self._npc_search_after = None
        self._manual_npc_after = None
        self._skill_search_after = None
        self._map_search_after = None
        self._other_search_after = None
        self._auto_refresh_after = None

        self._preview_panels: dict[str, dict] = {}
        self._preview_after: str | None = None
        self._preview_debounce_after: str | None = None
        self._preview_inflight: dict[str, int] = {}

        self.title("在线素材下载")
        self.configure(bg=UI_BG)
        self.geometry("1240x800")
        self.minsize(1080, 680)
        self.transient(app)
        try:
            self.update_idletasks()
            sw = self.winfo_screenwidth()
            sh = self.winfo_screenheight()
            w = min(1240, max(1080, sw - 100))
            h = min(800, max(680, sh - 110))
            x = max(0, app.winfo_rootx() + (app.winfo_width() - w) // 2)
            y = max(0, app.winfo_rooty() + (app.winfo_height() - h) // 2)
            x = min(x, max(0, sw - w))
            y = min(y, max(0, sh - h))
            self.geometry(f"{w}x{h}+{x}+{y}")
        except Exception:
            pass

        self.download_dir_var = tk.StringVar(
            value=str(app.cfg.get("download_dir") or default_material_dir())
        )
        opts = app.cfg.get("download_options") or {}
        if not isinstance(opts, dict):
            opts = {}

        def _opt(name: str, default: bool) -> bool:
            value = opts.get(name)
            return bool(value) if isinstance(value, bool) else default

        self.auto_queue_var = tk.BooleanVar(value=_opt("auto_queue", True))
        self.skip_existing_var = tk.BooleanVar(value=_opt("skip_existing", True))
        self.auto_extract_var = tk.BooleanVar(
            value=bool(app.cfg.get("auto_extract_after_download", True))
        )
        self.pet_action_var = tk.BooleanVar(value=_opt("pet_action", True))
        self.pet_preview_var = tk.BooleanVar(value=_opt("pet_preview", True))
        self.pet_icon_var = tk.BooleanVar(value=_opt("pet_icon", False))
        self.pet_skins_var = tk.BooleanVar(value=_opt("pet_skins", False))
        self.npc_preview_var = tk.BooleanVar(value=_opt("npc_preview", True))
        self.map_npc_var = tk.BooleanVar(value=_opt("map_npc", False))
        self.map_bgm_var = tk.BooleanVar(value=_opt("map_bgm", False))
        history = app.cfg.get("search_history") or {}
        self._search_history: dict[str, list[str]] = {}
        if isinstance(history, dict):
            for key, values in history.items():
                if isinstance(values, list):
                    self._search_history[str(key)] = [
                        str(v) for v in values if isinstance(v, str)
                    ]
        self._hist_pos: dict[str, int] = {}
        self._hist_typed: dict[str, str] = {}
        recent_raw = app.cfg.get("recent_downloads") or []
        self._recent_downloads: list[dict] = []
        if isinstance(recent_raw, list):
            for record in recent_raw:
                if isinstance(record, dict) and record.get("kind") and str(record.get("id") or ""):
                    self._recent_downloads.append(dict(record))
        self._recent_filtered: list[dict] = []
        self.recent_search_var = tk.StringVar()
        self.recent_count_var = tk.StringVar(value="最近下载 0 条")
        self.search_var = tk.StringVar()
        self.skin_search_var = tk.StringVar()
        self.skill_search_var = tk.StringVar()
        self.map_search_var = tk.StringVar()
        self.npc_search_var = tk.StringVar()
        self.other_search_var = tk.StringVar()
        other_type = str(opts.get("other_type") or "天赋素材")
        self.other_type_var = tk.StringVar(
            value=other_type if other_type in ("天赋素材", "装备图标", "天气特效") else "天赋素材"
        )
        self.map_ids_var = tk.StringVar()
        self.npc_ids_var = tk.StringVar()
        self.pet_quick_var = tk.StringVar(value="all")
        self.skill_quick_var = tk.StringVar(value="all")
        self.map_quick_var = tk.StringVar(value="all")
        self.npc_quick_var = tk.StringVar(value="all")
        self._sort_state: dict[str, tuple[str, bool]] = {}
        self._sort_state["recent"] = ("time", False)
        self.count_var = tk.StringVar(value="宠物列表加载中…")
        self.skin_count_var = tk.StringVar(value="皮肤列表加载中…")
        self.skill_count_var = tk.StringVar(value="技能列表加载中…")
        self.map_count_var = tk.StringVar(value="地图列表加载中…")
        self.npc_count_var = tk.StringVar(value="NPC列表加载中…")
        self.other_count_var = tk.StringVar(value="素材列表加载中…")
        self.other_hint_var = tk.StringVar(value="")
        self.status_var = tk.StringVar(value="就绪")

        self._build_ui()
        try:
            last_tab = int(getattr(app, "_material_last_tab", 0) or 0)
            if 0 < last_tab < len(self.notebook.tabs()):
                self.notebook.select(last_tab)
                self._update_nav_style()
                self._update_nav_counts()
        except Exception:
            pass
        self.notebook.bind("<<NotebookTabChanged>>", self._on_tab_changed)
        self.search_var.trace_add("write", self._on_search_changed)
        self.skin_search_var.trace_add("write", self._on_skin_search_changed)
        self.skill_search_var.trace_add("write", self._on_skill_search_changed)
        self.map_search_var.trace_add("write", self._on_map_search_changed)
        self.npc_search_var.trace_add("write", self._on_npc_search_changed)
        self.other_search_var.trace_add("write", self._on_other_search_changed)
        self.npc_ids_var.trace_add("write", self._on_manual_npc_changed)
        self.map_ids_var.trace_add("write", self._on_manual_map_changed)
        self.pet_skins_var.trace_add("write", lambda *_: self._update_start_button())
        self.protocol("WM_DELETE_WINDOW", self._on_close)
        self.bind("<Control-f>", self._focus_current_search)
        self.bind("<F5>", lambda _e: self.refresh_all_lists())
        self.bind("<Return>", self._on_enter_key)
        self.bind("<KP_Enter>", self._on_enter_key)
        self.recent_search_var.trace_add("write", self._on_recent_search_changed)
        self._refresh_recent_list()
        self._load_catalog(force=False)
        self._load_npc_catalog(force=False)
        self._schedule_auto_refresh()

    # -- 界面 ---------------------------------------------------------

    def _build_ui(self) -> None:
        outer = ttk.Frame(self, padding=12)
        outer.pack(fill="both", expand=True)
        outer.rowconfigure(1, weight=1)
        outer.columnconfigure(0, weight=1)

        header = ttk.Frame(outer, style="Header.TFrame", padding=(18, 12))
        header.grid(row=0, column=0, sticky="ew", pady=(0, 10))
        header.columnconfigure(0, weight=1)
        titles = ttk.Frame(header, style="Header.TFrame")
        titles.grid(row=0, column=0, sticky="w")
        ttk.Label(
            titles, text="在线素材下载", style="HeaderTitle.TLabel",
        ).pack(anchor="w")
        ttk.Label(
            titles,
            text="洛克王国官方 CDN · 列表自动爬取并缓存 · 单击任意行可预览",
            style="HeaderSub.TLabel",
        ).pack(anchor="w", pady=(3, 0))
        self.refresh_catalog_btn = ttk.Button(
            header, text="刷新素材列表", command=self.refresh_all_lists,
        )
        self.refresh_catalog_btn.grid(row=0, column=1, sticky="e")
        ToolTip(self.refresh_catalog_btn, "立即向官方配置检查宠物、皮肤、技能、地图等素材更新（NPC 列表同时刷新）")

        body = ttk.Frame(outer)
        body.grid(row=1, column=0, sticky="nsew")
        body.rowconfigure(0, weight=1)
        body.columnconfigure(1, weight=1)

        sidebar = tk.Frame(body, bg=UI_SIDEBAR, width=170)
        sidebar.grid(row=0, column=0, sticky="ns")
        sidebar.grid_propagate(False)
        tk.Label(
            sidebar, text="素材分类", bg=UI_SIDEBAR, fg=UI_MUTED,
            font=("Microsoft YaHei UI", 8, "bold"), anchor="w", padx=16, pady=10,
        ).pack(fill="x")
        self._nav_rows: dict[int, dict] = {}
        nav_labels = (
            "宠物素材", "宠物皮肤", "技能特效", "地图场景", "NPC 人物", "其他素材", "最近下载",
        )
        for idx, label in enumerate(nav_labels):
            row = tk.Frame(sidebar, bg=UI_SIDEBAR, cursor="hand2")
            row.pack(fill="x", padx=8, pady=1)
            bar = tk.Frame(row, width=3, bg=UI_SIDEBAR)
            bar.pack(side="left", fill="y", pady=5)
            name = tk.Label(
                row, text=label, bg=UI_SIDEBAR, fg="#475569",
                font=("Microsoft YaHei UI", 10), anchor="w",
                padx=10, pady=9, cursor="hand2",
            )
            name.pack(side="left", fill="x", expand=True)
            count = tk.Label(
                row, text="—", bg=UI_SIDEBAR, fg=UI_FAINT,
                font=("Microsoft YaHei UI", 8), anchor="e", padx=8,
                cursor="hand2",
            )
            count.pack(side="right")
            for widget in (row, bar, name, count):
                widget.bind("<Button-1>", lambda _e, i=idx: self._select_nav(i))
            self._nav_rows[idx] = {
                "row": row, "bar": bar, "name": name, "count": count,
            }
        tips = tk.Frame(sidebar, bg=UI_SIDEBAR)
        tips.pack(side="bottom", fill="x", padx=16, pady=14)
        tk.Label(
            tips, text="单击预览 · 双击 / 回车下载", bg=UI_SIDEBAR, fg=UI_FAINT,
            font=("Microsoft YaHei UI", 8), anchor="w",
        ).pack(anchor="w")
        tk.Label(
            tips, text="Ctrl / Shift 多选 · Ctrl+A 全选", bg=UI_SIDEBAR,
            fg=UI_FAINT, font=("Microsoft YaHei UI", 8), anchor="w",
        ).pack(anchor="w", pady=(2, 0))

        self.notebook = ttk.Notebook(body, style="Sidebar.TNotebook")
        self.notebook.grid(row=0, column=1, sticky="nsew")
        self._build_pet_tab(self.notebook)
        self._build_skin_tab(self.notebook)
        self._build_skill_tab(self.notebook)
        self._build_map_tab(self.notebook)
        self._build_npc_tab(self.notebook)
        self._build_other_tab(self.notebook)
        self._build_recent_tab(self.notebook)
        for tree in (
            self.pet_tree, self.skin_tree, self.skill_tree,
            self.map_tree, self.npc_tree, self.other_tree, self.recent_tree,
        ):
            tree.bind("<Button-3>", lambda e, t=tree: self._show_list_menu(e, t))
            tree.bind("<ButtonPress-1>", self._on_tree_press, add="+")
            tree.bind("<B1-Motion>", self._on_tree_drag, add="+")
            tree.bind("<ButtonRelease-1>", self._on_tree_release, add="+")
        self._build_bottom(outer)
        self._update_nav_style()
        self._update_nav_counts()
        self._update_start_button()

    def _focus_current_search(self, _event=None):
        try:
            tab = self.nametowidget(self.notebook.select())
        except Exception:
            return "break"

        def find(widget) -> bool:
            for child in widget.winfo_children():
                if isinstance(child, ttk.Entry):
                    child.focus_set()
                    try:
                        child.selection_range(0, "end")
                    except Exception:
                        pass
                    return True
                if find(child):
                    return True
            return False

        find(tab)
        return "break"

    def _select_nav(self, index: int) -> None:
        try:
            self.notebook.select(index)
        except Exception:
            pass

    def _update_nav_style(self) -> None:
        rows = getattr(self, "_nav_rows", {})
        if not rows:
            return
        try:
            current = self.notebook.index(self.notebook.select())
        except Exception:
            current = 0
        for idx, widgets in rows.items():
            selected = idx == current
            row_bg = UI_SURFACE if selected else UI_SIDEBAR
            widgets["row"].configure(bg=row_bg)
            widgets["bar"].configure(bg=UI_ACCENT if selected else UI_SIDEBAR)
            widgets["name"].configure(
                bg=row_bg, fg=UI_TEXT if selected else "#475569",
                font=("Microsoft YaHei UI", 10, "bold") if selected else ("Microsoft YaHei UI", 10),
            )
            widgets["count"].configure(
                bg=row_bg, fg=UI_ACCENT_TEXT if selected else UI_FAINT,
                font=("Microsoft YaHei UI", 8, "bold") if selected else ("Microsoft YaHei UI", 8),
            )

    def _other_nav_count(self) -> int:
        kind = self._other_type_kind()
        if kind == "equipment":
            return len(self.equipment)
        if kind == "weather":
            return len(self.weather)
        return len(self.talents)

    def _update_nav_counts(self) -> None:
        rows = getattr(self, "_nav_rows", {})
        if not rows:
            return
        counts = (
            len(self.pets), len(self.skins), len(self.skills),
            len(self.maps), len(self.npcs), self._other_nav_count(),
            len(self._recent_downloads),
        )
        for idx, count in enumerate(counts):
            widgets = rows.get(idx)
            if widgets is None:
                continue
            try:
                widgets["count"].configure(text=str(count) if count else "—")
            except Exception:
                pass

    def refresh_all_lists(self) -> None:
        self._load_catalog(force=True)
        self._load_npc_catalog(force=True)

    def _show_list_menu(self, event, tree) -> None:
        iid = tree.identify_row(event.y)
        if iid and iid not in tree.selection():
            tree.selection_set(iid)
            tree.focus(iid)
        menu = tk.Menu(self, tearoff=0)
        menu.add_command(label="下载所选", command=self.start_download)
        menu.add_command(
            label="全选当前列表", command=lambda t=tree: self._select_all_tree(t),
        )
        menu.add_command(
            label="取消选择",
            command=lambda t=tree: self._clear_tree_selection(t),
        )
        try:
            menu.tk_popup(event.x_root, event.y_root)
        finally:
            menu.grab_release()

    @staticmethod
    def _clear_tree_selection(tree) -> None:
        for iid in tree.selection():
            tree.selection_remove(iid)

    def _add_search_control(self, parent, var, width: int = 26,
                            kind: str | None = None):
        entry = ttk.Entry(parent, textvariable=var, width=width)
        entry.pack(side="left", padx=(4, 2))
        clear_btn = ttk.Button(
            parent, text="×", width=2, style="Link.TButton",
            command=lambda v=var: v.set(""),
        )
        clear_btn.pack(side="left", padx=(0, 8))
        ToolTip(clear_btn, "清空搜索")
        if kind:
            entry.bind("<Up>", lambda _e: self._on_search_arrow(kind, var, -1))
            entry.bind("<Down>", lambda _e: self._on_search_arrow(kind, var, 1))
            ToolTip(entry, "回车：结果只有一条时直接选中并下载；↑ / ↓ 调出最近搜索")
        return entry

    def _record_search(self, kind: str, text: str) -> None:
        text = (text or "").strip()
        if not text:
            return
        history = self._search_history.setdefault(kind, [])
        if history and history[0] == text:
            return
        if text in history:
            history.remove(text)
        history.insert(0, text)
        del history[20:]
        self._hist_pos.pop(kind, None)
        try:
            self.app.cfg.set("search_history", self._search_history)
            self.app.cfg.save()
        except Exception:
            pass

    def _record_search_for_current_tab(self) -> None:
        kind = self._current_kind()
        if kind in (None, "recent"):
            return
        var = {
            "pet": self.search_var, "skin": self.skin_search_var,
            "skill": self.skill_search_var, "map": self.map_search_var,
            "npc": self.npc_search_var, "other": self.other_search_var,
        }.get(kind)
        if var is not None:
            self._record_search(kind, var.get())

    def _on_search_arrow(self, kind: str, var, direction: int):
        history = self._search_history.get(kind) or []
        if not history:
            return None
        position = self._hist_pos.get(kind)
        current = var.get()
        if position is None:
            if direction < 0:
                if current.strip() and current not in history:
                    self._hist_typed[kind] = current
                    position = 0
                else:
                    position = (history.index(current) + 1) if current in history else 0
            else:
                return None
        else:
            position += -direction
        if position < 0 or position >= len(history):
            self._hist_pos.pop(kind, None)
            typed = self._hist_typed.pop(kind, "")
            if typed and typed != current:
                var.set(typed)
            return "break"
        self._hist_pos[kind] = position
        var.set(history[position])
        return "break"

    def _add_select_controls(self, parent, tree) -> None:
        ttk.Button(
            parent, text="取消选择", style="Link.TButton",
            command=lambda t=tree: self._clear_tree_selection(t),
        ).pack(side="right")
        ttk.Button(
            parent, text="全选当前", style="Link.TButton",
            command=lambda t=tree: self._select_all_tree(t),
        ).pack(side="right", padx=(0, 6))

    @staticmethod
    def _num_key(value):
        try:
            return (0, float(value))
        except Exception:
            return (1, str(value or "").casefold())

    @staticmethod
    def _text_key(value):
        return str(value or "").casefold()

    def _tree_for_kind(self, kind: str):
        return {
            "pet": getattr(self, "pet_tree", None),
            "skin": getattr(self, "skin_tree", None),
            "skill": getattr(self, "skill_tree", None),
            "map": getattr(self, "map_tree", None),
            "npc": getattr(self, "npc_tree", None),
            "other": getattr(self, "other_tree", None),
            "recent": getattr(self, "recent_tree", None),
        }.get(kind)

    def _refresh_for_kind(self, kind: str) -> None:
        {
            "pet": self._refresh_pet_list,
            "skin": self._refresh_skin_list,
            "skill": self._refresh_skill_list,
            "map": self._refresh_map_list,
            "npc": self._refresh_npc_list,
            "other": self._refresh_other_list,
            "recent": self._refresh_recent_list,
        }[kind]()

    def _current_kind(self) -> str | None:
        try:
            index = self.notebook.index(self.notebook.select())
        except Exception:
            return None
        if 0 <= index < len(self.TAB_KINDS):
            return self.TAB_KINDS[index]
        return None

    def _current_tree(self):
        return self._tree_for_kind(self._current_kind() or "")

    def _on_enter_key(self, _event=None):
        """回车：唯一结果自动选中，然后下载当前分类所选。"""
        if self.running:
            return "break"
        try:
            widget = self.focus_get()
        except Exception:
            widget = None
        if isinstance(widget, ttk.Combobox):
            return None
        tree = self._current_tree()
        if tree is not None:
            rows = tree.get_children()
            if len(rows) == 1 and not tree.selection():
                tree.selection_set(rows[0])
                tree.focus(rows[0])
                tree.see(rows[0])
        self._record_search_for_current_tab()
        self.start_download()
        return "break"

    # -- 拖拽到主窗口队列 ----------------------------------------------

    def _on_tree_press(self, event) -> None:
        self._drag_state = {
            "x": event.x_root, "y": event.y_root,
            "active": False, "sel": None,
        }
        tree = event.widget
        try:
            self.after_idle(
                lambda t=tree: self._drag_state is not None
                and self._drag_state.__setitem__("sel", list(t.selection()))
            )
        except Exception:
            pass

    def _on_tree_drag(self, event) -> None:
        state = self._drag_state
        if state is None:
            return
        tree = event.widget
        inside = (0 <= event.x < tree.winfo_width()
                  and 0 <= event.y < tree.winfo_height())
        if not state["active"]:
            if inside:
                return
            if abs(event.x_root - state["x"]) + abs(event.y_root - state["y"]) < 14:
                return
            selection = state["sel"] or list(tree.selection())
            if not selection:
                return
            state["active"] = True
            try:
                tree.selection_set(selection)
                tree.focus(selection[0])
            except Exception:
                pass
            try:
                tree.configure(cursor="fleur")
            except Exception:
                pass
            self.status_var.set("拖动中：松开到主窗口即可下载所选素材（松回本窗口取消）")
        if state["active"]:
            snapshot = state["sel"] or []
            if snapshot and set(tree.selection()) != set(snapshot):
                try:
                    tree.selection_set(snapshot)
                except Exception:
                    pass
            over = self._pointer_over_main_window(event.x_root, event.y_root)
            self.status_var.set(
                "松开鼠标：下载所选到主窗口队列" if over
                else "拖动中：松开到主窗口即可下载所选素材"
            )

    def _on_tree_release(self, event) -> None:
        state = self._drag_state
        self._drag_state = None
        if not state or not state["active"]:
            return
        tree = event.widget
        try:
            tree.configure(cursor="")
        except Exception:
            pass
        self._update_selection_status()
        if self.running:
            return
        if self._pointer_over_main_window(event.x_root, event.y_root):
            self._record_search_for_current_tab()
            self.start_download()

    def _pointer_over_main_window(self, x: int, y: int) -> bool:
        try:
            app = self.app
            ax, ay = app.winfo_rootx(), app.winfo_rooty()
            aw, ah = app.winfo_width(), app.winfo_height()
            dx, dy = self.winfo_rootx(), self.winfo_rooty()
            dw, dh = self.winfo_width(), self.winfo_height()
        except Exception:
            return False
        over_app = ax <= x < ax + aw and ay <= y < ay + ah
        over_dialog = dx <= x < dx + dw and dy <= y < dy + dh
        return over_app and not over_dialog

    def _sort_key_for(self, kind: str, column: str, item: dict):
        if kind == "recent":
            if column == "id":
                return self._num_key(item.get("id"))
            if column == "name":
                return self._text_key(item.get("name"))
            if column == "type":
                return self._text_key(
                    self.RECENT_TYPE_LABELS.get(item.get("kind") or item.get("sub"), "")
                )
            return self._text_key(item.get("time"))
        if kind == "pet":
            if column == "id":
                return self._num_key(item.get("id"))
            if column == "name":
                return self._text_key(item.get("name"))
            if column == "skins":
                return (len(self._pet_skins(str(item.get("id") or ""))),
                        self._num_key(item.get("id")))
            return self._text_key(item.get(column))
        if kind == "skin":
            if column == "id":
                return self._num_key(item.get("id"))
            if column == "name":
                return self._text_key(item.get("name"))
            if column == "pet":
                pet = self.pets_by_id.get(str(item.get("pet_id") or ""), {})
                return self._text_key(pet.get("name"))
            return self._text_key(item.get(column))
        if kind == "skill":
            if column == "id":
                return self._num_key(item.get("id"))
            if column in ("power", "pp"):
                try:
                    return (0, float(item.get(column)))
                except Exception:
                    return (1, 0.0)
            return self._text_key(item.get(column))
        if kind == "map":
            if column == "id":
                return self._num_key(item.get("id"))
            if column == "name":
                return self._text_key(item.get("name"))
            return self._text_key(item.get("bgm_text"))
        if kind == "npc":
            if column == "id":
                return self._num_key(item.get("id"))
            if column == "name":
                return self._text_key(item.get("name") or "（未命名）")
            return self._text_key(item.get("remark"))
        if kind == "other":
            if column == "id":
                return self._num_key(item.get("id"))
            if column == "name":
                return self._text_key(item.get("name"))
            if column == "meta":
                sub = item.get("kind")
                if sub == "equipment":
                    return self._text_key(item.get("type_label"))
                if sub == "weather":
                    return self._text_key("天气")
                return self._text_key("天赋")
            return self._text_key(item.get("description"))
        return ""

    def _apply_list_sort(self, kind: str, items: list[dict]) -> list[dict]:
        state = self._sort_state.get(kind)
        if not state or not items:
            return items
        column, reverse = state
        try:
            return sorted(
                items,
                key=lambda item: self._sort_key_for(kind, column, item),
                reverse=reverse,
            )
        except TypeError:
            return items

    def _update_sort_headings(self, kind: str) -> None:
        tree = self._tree_for_kind(kind)
        if tree is None:
            return
        state = self._sort_state.get(kind)
        for col, base in self.SORT_LABELS.get(kind, {}).items():
            suffix = ""
            if state and state[0] == col:
                suffix = " ▼" if state[1] else " ▲"
            try:
                tree.heading(col, text=base + suffix)
            except tk.TclError:
                pass

    def _sort_list_by(self, kind: str, column: str) -> None:
        previous = self._sort_state.get(kind)
        if previous and previous[0] == column:
            reverse = not previous[1]
        else:
            reverse = False
        self._sort_state[kind] = (column, reverse)
        self._update_sort_headings(kind)
        self._refresh_for_kind(kind)

    def _on_manual_map_changed(self, *_args) -> None:
        self._update_selection_status()

    def _build_pet_tab(self, notebook) -> None:
        tab = ttk.Frame(notebook, padding=(16, 12))
        notebook.add(tab, text="宠物素材")
        tab.rowconfigure(1, weight=1)
        tab.columnconfigure(0, weight=1)

        top = ttk.Frame(tab)
        top.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, 6))
        ttk.Label(top, text="搜索：").pack(side="left")
        self._add_search_control(top, self.search_var, 26, "pet")
        ttk.Label(
            top, text="单击预览 · Ctrl / Shift 多选 · Ctrl+A 全选",
            foreground="#666",
        ).pack(side="left")

        body = ttk.Frame(tab)
        body.grid(row=1, column=0, columnspan=2, sticky="nsew")
        body.rowconfigure(0, weight=1)
        body.columnconfigure(0, weight=1)
        self.pet_tree = ttk.Treeview(
            body,
            columns=("id", "name", "skins", "src", "icon"),
            show="headings",
            selectmode="extended",
            height=14,
        )
        for key, text, width, anchor in (
            ("id", "编号", 64, "center"),
            ("name", "名称", 190, "w"),
            ("skins", "皮肤", 44, "center"),
            ("src", "动作 SWF", 132, "w"),
            ("icon", "图标 PNG", 132, "w"),
        ):
            self.pet_tree.heading(key, text=text, command=lambda k=key: self._sort_list_by("pet", k))
            self.pet_tree.column(
                key, width=width, anchor=anchor, stretch=(key == "name")
            )
        self.pet_tree.grid(row=0, column=0, sticky="nsew")
        ysb = ttk.Scrollbar(body, orient="vertical", command=self.pet_tree.yview)
        ysb.grid(row=0, column=1, sticky="ns")
        self.pet_tree.configure(yscrollcommand=ysb.set)
        self.pet_tree.bind("<Double-1>", lambda _e: self.start_download())
        self.pet_tree.bind("<<TreeviewSelect>>", self._on_pet_select)
        self.pet_tree.bind(
            "<Control-a>", lambda _e, t=self.pet_tree: self._select_all_tree(t)
        )
        self._build_preview_panel(body, "pet")
        self._add_select_controls(top, self.pet_tree)

        opts = ttk.Frame(tab)
        opts.grid(row=2, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Label(opts, text="下载内容：").pack(side="left")
        ttk.Checkbutton(
            opts, text="动作 SWF（战斗等全部动作）", variable=self.pet_action_var
        ).pack(side="left", padx=(4, 10))
        ttk.Checkbutton(
            opts, text="待机预览 SWF", variable=self.pet_preview_var
        ).pack(side="left", padx=(0, 10))
        ttk.Checkbutton(
            opts, text="图标 PNG", variable=self.pet_icon_var
        ).pack(side="left", padx=(0, 10))
        ttk.Checkbutton(
            opts, text="同时下载对应皮肤（若有）", variable=self.pet_skins_var
        ).pack(side="left")
        pipeline_btn = ttk.Button(
            opts, text="⚡ 快速封面", style="Soft.TButton",
            command=self.start_cover_pipeline,
        )
        pipeline_btn.pack(side="right")
        ToolTip(
            pipeline_btn,
            "一键完成：下载动作 SWF → 自动解析 → 导出「待机」首帧\n"
            "适合批量出封面，中途不再弹窗",
        )
        quick = ttk.Frame(tab)
        quick.grid(row=3, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Label(quick, text="快速筛选：", style="Muted.TLabel").pack(side="left")
        for text, value in (("全部", "all"), ("有皮肤", "skins"), ("有图标", "icon")):
            ttk.Radiobutton(
                quick, text=text, variable=self.pet_quick_var, value=value,
                command=self._refresh_pet_list,
            ).pack(side="left", padx=(4, 0))
        ttk.Label(
            quick, textvariable=self.count_var, foreground="#666",
        ).pack(side="right")

    def _build_skin_tab(self, notebook) -> None:
        tab = ttk.Frame(notebook, padding=(16, 12))
        notebook.add(tab, text="宠物皮肤")
        tab.rowconfigure(1, weight=1)
        tab.columnconfigure(0, weight=1)

        top = ttk.Frame(tab)
        top.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, 6))
        ttk.Label(top, text="搜索：").pack(side="left")
        self._add_search_control(top, self.skin_search_var, 26, "skin")
        ttk.Label(
            top, text="单击预览 · 按皮肤名 / 宠物名 / 编号搜索 · Ctrl+A 全选",
            foreground="#666",
        ).pack(side="left")

        body = ttk.Frame(tab)
        body.grid(row=1, column=0, columnspan=2, sticky="nsew")
        body.rowconfigure(0, weight=1)
        body.columnconfigure(0, weight=1)
        self.skin_tree = ttk.Treeview(
            body,
            columns=("id", "name", "pet", "src", "icon"),
            show="headings",
            selectmode="extended",
            height=14,
        )
        for key, text, width, anchor in (
            ("id", "皮肤编号", 76, "center"),
            ("name", "皮肤名称", 200, "w"),
            ("pet", "对应宠物", 130, "w"),
            ("src", "动作 SWF", 130, "w"),
            ("icon", "图标 PNG", 130, "w"),
        ):
            self.skin_tree.heading(key, text=text, command=lambda k=key: self._sort_list_by("skin", k))
            self.skin_tree.column(
                key, width=width, anchor=anchor, stretch=(key == "name")
            )
        self.skin_tree.grid(row=0, column=0, sticky="nsew")
        ysb = ttk.Scrollbar(body, orient="vertical", command=self.skin_tree.yview)
        ysb.grid(row=0, column=1, sticky="ns")
        self.skin_tree.configure(yscrollcommand=ysb.set)
        self.skin_tree.bind("<Double-1>", lambda _e: self.start_download())
        self.skin_tree.bind("<<TreeviewSelect>>", self._on_skin_select)
        self.skin_tree.bind(
            "<Control-a>", lambda _e, t=self.skin_tree: self._select_all_tree(t)
        )
        self._build_preview_panel(body, "skin")
        self._add_select_controls(top, self.skin_tree)

        opts = ttk.Frame(tab)
        opts.grid(row=2, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Label(opts, text="下载内容：").pack(side="left")
        ttk.Checkbutton(
            opts, text="动作 SWF（战斗等全部动作）", variable=self.pet_action_var
        ).pack(side="left", padx=(4, 10))
        ttk.Checkbutton(
            opts, text="待机预览 SWF", variable=self.pet_preview_var
        ).pack(side="left", padx=(0, 10))
        ttk.Checkbutton(
            opts, text="图标 PNG", variable=self.pet_icon_var
        ).pack(side="left")
        pipeline_btn = ttk.Button(
            opts, text="⚡ 快速封面", style="Soft.TButton",
            command=self.start_cover_pipeline,
        )
        pipeline_btn.pack(side="right")
        ToolTip(
            pipeline_btn,
            "一键完成：下载动作 SWF → 自动解析 → 导出「待机」首帧\n"
            "适合批量出封面，中途不再弹窗",
        )
        ttk.Label(opts, textvariable=self.skin_count_var, foreground="#666").pack(
            side="right"
        )

    # -- 单击预览 -----------------------------------------------------

    @staticmethod
    def _select_all_tree(tree) -> str:
        children = tree.get_children()
        if children:
            tree.selection_set(children)
            tree.focus(children[0])
        return "break"

    def _build_preview_panel(self, parent, kind: str) -> None:
        frame = ttk.LabelFrame(parent, text="预览", padding=(10, 8, 10, 10))
        frame.grid(row=0, column=2, sticky="ns", padx=(10, 0))
        canvas = tk.Canvas(
            frame, width=self.PREVIEW_W, height=self.PREVIEW_H,
            bg=UI_SURFACE_ALT, highlightthickness=1,
            highlightbackground=UI_BORDER,
        )
        canvas.pack()
        canvas.create_text(
            self.PREVIEW_W // 2, self.PREVIEW_H // 2,
            text="单击列表项\n加载预览", fill=UI_FAINT,
            font=("Microsoft YaHei UI", 10), justify="center", tags="msg",
        )
        info_var = tk.StringVar(value="")
        ttk.Label(
            frame, textvariable=info_var, foreground=UI_MUTED,
            wraplength=self.PREVIEW_W - 4, justify="left",
        ).pack(fill="x", pady=(8, 0))
        self._preview_panels[kind] = {
            "canvas": canvas, "info_var": info_var,
            "photo": None, "token": 0, "entity": None,
        }

    @staticmethod
    def _preview_cache_name(kind: str, entity: dict) -> str:
        if kind == "other":
            return f"other_{entity.get('kind', '')}_{entity.get('id', '')}.png"
        return f"{kind}_{entity.get('id', '')}.png"

    @staticmethod
    def _preview_url(kind: str, entity: dict) -> str:
        if kind == "npc":
            return f"{RESOURCE_BASE}/res/npc/{entity['id']}/preview.png"
        if kind == "other":
            sub = entity.get("kind")
            if sub == "talent":
                return f"{RESOURCE_BASE}/res/talent/{entity['id']}_big.png"
            if sub == "equipment":
                return (
                    f"{RESOURCE_BASE}/res/combat/equipments/"
                    f"{entity.get('type', '0')}_{entity['id']}.png"
                )
            return ""
        if kind in ("skill", "map"):
            return ""
        icon = str(entity.get("iconSrc") or "")
        if not icon:
            return ""
        return f"{RESOURCE_BASE}/res/combat/icons/{quote(Path(icon).name)}"

    def _preview_info_text(self, kind: str, entity: dict) -> str:
        name = str(entity.get("name") or "（未命名）")
        if kind == "npc":
            lines = [f"NPC 编号：{entity.get('id', '')}", f"名称：{name}"]
            remark = str(entity.get("remark") or "").strip()
            if remark:
                lines.append(f"备注：{remark}")
            return "\n".join(lines)
        if kind == "skill":
            lines = [
                f"技能编号：{entity.get('id', '')}",
                f"技能名称：{name}",
                f"属性：{entity.get('property', '')} · "
                f"{entity.get('attack_type', '')}",
                f"威力：{entity.get('power', '')} · PP：{entity.get('pp', '')}",
                f"特效文件：{entity.get('src', '')}",
            ]
            desc = str(entity.get("description") or "").strip()
            if desc:
                lines.append(f"说明：{desc}")
            return "\n".join(lines)
        if kind == "map":
            lines = [
                f"地图编号：{entity.get('id', '')}",
                f"场景名称：{name}",
            ]
            bgm = str(entity.get("bgm_text") or "").strip()
            if bgm:
                lines.append(f"背景音乐：{bgm}")
            lines.append(
                f"场景文件：res/scene/{entity.get('id', '')}/scene.swf"
            )
            return "\n".join(lines)
        if kind == "other":
            sub = str(entity.get("kind") or "")
            if sub == "talent":
                lines = [
                    f"天赋编号：{entity.get('id', '')}", f"名称：{name}",
                ]
                desc = str(entity.get("description") or "").strip()
                if desc:
                    lines.append(f"效果：{desc}")
                return "\n".join(lines)
            if sub == "equipment":
                lines = [
                    f"装备编号：{entity.get('id', '')}", f"名称：{name}",
                    f"类型：{entity.get('type_label', '')}",
                ]
                if entity.get("level"):
                    lines.append(f"等级：{entity.get('level')}")
                if entity.get("get_from"):
                    lines.append(f"获取途径：{entity.get('get_from')}")
                return "\n".join(lines)
            lines = [
                f"天气编号：{entity.get('id', '')}", f"名称：{name}",
            ]
            desc = str(entity.get("description") or "").strip()
            if desc:
                lines.append(f"说明：{desc}")
            return "\n".join(lines)
        if kind == "skin":
            pet = self.pets_by_id.get(str(entity.get("pet_id") or ""), {})
            pet_label = (
                f"{pet.get('name')}（{pet.get('id')}）" if pet else ""
            )
            lines = [
                f"皮肤编号：{entity.get('id', '')}", f"名称：{name}",
            ]
            if pet_label:
                lines.append(f"对应宠物：{pet_label}")
            lines.append(f"动作：{entity.get('src', '')}")
            return "\n".join(lines)
        skins = self._pet_skins(str(entity.get("id") or ""))
        lines = [
            f"宠物编号：{entity.get('id', '')}", f"名称：{name}",
            f"动作：{entity.get('src', '')}",
            f"待机：{entity.get('previewSrc', '')}",
            f"图标：{entity.get('iconSrc', '')}",
        ]
        if skins:
            lines.append(
                "皮肤：" + "、".join(str(s.get("name") or "") for s in skins[:4])
            )
        return "\n".join(lines)

    def _set_preview_message(self, kind: str, token: int, text: str) -> None:
        panel = self._preview_panels.get(kind)
        if not panel or panel["token"] != token:
            return
        canvas = panel["canvas"]
        canvas.delete("all")
        panel["photo"] = None
        canvas.create_text(
            self.PREVIEW_W // 2, self.PREVIEW_H // 2,
            text=text, fill=UI_FAINT,
            font=("Microsoft YaHei UI", 10), justify="center", tags="msg",
        )

    def _display_preview_image(self, kind: str, token: int, path: Path) -> None:
        panel = self._preview_panels.get(kind)
        if not panel or panel["token"] != token:
            return
        try:
            img = tk.PhotoImage(file=str(path))
        except Exception as exc:
            self._set_preview_message(kind, token, f"无法显示预览\n{exc}")
            return
        width, height = img.width(), img.height()
        limit = self.PREVIEW_W - 24
        if max(width, height) > limit:
            factor = max(1, math.ceil(max(width, height) / limit))
            img = img.subsample(factor, factor)
        elif max(width, height) > 0 and max(width, height) <= 100:
            img = img.zoom(2, 2)
        panel["photo"] = img
        canvas = panel["canvas"]
        canvas.delete("all")
        canvas.create_image(
            self.PREVIEW_W // 2, self.PREVIEW_H // 2, image=img,
        )

    @staticmethod
    def _focused_iid(tree, selection) -> str:
        """返回当前焦点行（最后单击/方向键所在行），避免多选时预览到别的行。"""
        focus = tree.focus()
        if focus and focus in selection:
            return str(focus)
        return str(selection[0]) if selection else ""

    def _multi_note(self, count: int) -> str:
        return f"已选 {count} 项，当前预览焦点项" if count > 1 else ""

    def _on_pet_select(self, _event=None) -> None:
        selection = self.pet_tree.selection()
        if not selection:
            self._clear_preview("pet")
            return
        iid = self._focused_iid(self.pet_tree, selection)
        pet = self.pets_by_id.get(iid)
        if pet is not None:
            self._request_preview("pet", pet, self._multi_note(len(selection)))
        self._update_selection_status()

    def _on_skin_select(self, _event=None) -> None:
        selection = self.skin_tree.selection()
        if not selection:
            self._clear_preview("skin")
            return
        iid = self._focused_iid(self.skin_tree, selection)
        skin = self.skins_by_id.get(iid)
        if skin is not None:
            self._request_preview("skin", skin, self._multi_note(len(selection)))
        self._update_selection_status()

    def _on_npc_select(self, _event=None) -> None:
        selection = self.npc_tree.selection()
        if not selection:
            self._clear_preview("npc")
            return
        iid = self._focused_iid(self.npc_tree, selection)
        npc = self.npcs_by_id.get(iid)
        if npc is not None:
            self._request_preview("npc", npc, self._multi_note(len(selection)))
        self._update_selection_status()

    def _on_skill_select(self, _event=None) -> None:
        selection = self.skill_tree.selection()
        if not selection:
            self._clear_preview("skill")
            return
        iid = self._focused_iid(self.skill_tree, selection)
        skill = self.skills_by_id.get(iid)
        if skill is not None:
            self._request_preview("skill", skill, self._multi_note(len(selection)))
        self._update_selection_status()

    def _on_map_select(self, _event=None) -> None:
        selection = self.map_tree.selection()
        if not selection:
            self._clear_preview("map")
            return
        iid = self._focused_iid(self.map_tree, selection)
        item = self.maps_by_id.get(iid)
        if item is not None:
            self._request_preview("map", item, self._multi_note(len(selection)))
        self._update_selection_status()

    def _on_other_select(self, _event=None) -> None:
        selection = self.other_tree.selection()
        if not selection:
            self._clear_preview("other")
            return
        iid = self._focused_iid(self.other_tree, selection)
        item = self.other_by_id.get(iid)
        if item is not None:
            self._request_preview("other", item, self._multi_note(len(selection)))
        self._update_selection_status()

    def _on_manual_npc_changed(self, *_args) -> None:
        self._update_start_button()
        if self._manual_npc_after is not None:
            try:
                self.after_cancel(self._manual_npc_after)
            except Exception:
                pass
        self._manual_npc_after = self.after(350, self._refresh_manual_npc_preview)

    def _refresh_manual_npc_preview(self) -> None:
        self._manual_npc_after = None
        ids = self._parse_ids(self.npc_ids_var.get())
        if ids:
            nid = ids[0]
            npc = self.npcs_by_id.get(nid)
            if npc is None:
                npc = {"id": nid, "name": "", "remark": ""}
            note = "手动编号预览" if len(ids) == 1 else f"手动编号共 {len(ids)} 个，当前预览第一个"
            self._request_preview("npc", npc, note)
        else:
            self._on_npc_select()
        self._update_selection_status()

    def _clear_preview(self, kind: str) -> None:
        panel = self._preview_panels.get(kind)
        if not panel:
            return
        panel["token"] += 1
        panel["entity"] = None
        panel["info_var"].set("")
        self._set_preview_message(kind, panel["token"], "单击列表项\n加载预览")
        self._update_selection_status()

    def _request_preview(self, kind: str, entity: dict, note: str = "") -> None:
        panel = self._preview_panels.get(kind)
        if not panel:
            return
        panel["token"] += 1
        token = panel["token"]
        panel["entity"] = entity
        info = self._preview_info_text(kind, entity)
        if note:
            info += f"\n\n{note}"
        panel["info_var"].set(info)
        cache_dir = Path(self.app.cfg.get("cache_dir")) / "thumbs"
        cache_path = cache_dir / self._preview_cache_name(kind, entity)
        url = self._preview_url(kind, entity)
        if url and cache_path.is_file() and cache_path.stat().st_size > 0:
            self._display_preview_image(kind, token, cache_path)
            self._update_selection_status()
            return
        if not url:
            if kind == "skill":
                msg = "技能特效 SWF\n无静态预览"
            elif kind == "map":
                msg = "地图场景 SWF\n无静态预览"
            elif kind == "other" and entity.get("kind") == "weather":
                msg = "天气特效 SWF\n无静态预览"
            else:
                msg = "暂无预览"
            self._set_preview_message(kind, token, msg)
            self._update_selection_status()
            return
        self._set_preview_message(kind, token, "加载预览中…")
        if self._preview_debounce_after is not None:
            try:
                self.after_cancel(self._preview_debounce_after)
            except Exception:
                pass
            self._preview_debounce_after = None
        try:
            self._preview_debounce_after = self.after(
                150,
                lambda k=kind, t=token, p=cache_path, u=url:
                    self._start_preview_fetch(k, t, p, u),
            )
        except tk.TclError:
            self._preview_debounce_after = None
        self._update_selection_status()

    def _start_preview_fetch(self, kind: str, token: int,
                             cache_path: Path, url: str) -> None:
        self._preview_debounce_after = None
        panel = self._preview_panels.get(kind)
        if not panel or panel["token"] != token:
            return
        if cache_path.is_file() and cache_path.stat().st_size > 0:
            self._display_preview_image(kind, token, cache_path)
            return
        key = str(cache_path)
        if key in self._preview_inflight:
            self._preview_inflight[key] = token
            return
        self._preview_inflight[key] = token

        def work() -> None:
            try:
                with urllib.request.urlopen(resource_request(url), timeout=15) as resp:
                    data = resp.read()
                if not data:
                    raise ValueError("空文件")
                cache_path.parent.mkdir(parents=True, exist_ok=True)
                tmp = cache_path.with_name(cache_path.name + ".part")
                tmp.write_bytes(data)
                tmp.replace(cache_path)
                latest_token = self._preview_inflight.pop(key, token)
                self.app.post((
                    "material_preview", self, kind, latest_token,
                    str(cache_path), None,
                ))
            except Exception as exc:
                latest_token = self._preview_inflight.pop(key, token)
                self.app.post((
                    "material_preview", self, kind, latest_token, None, str(exc),
                ))

        threading.Thread(target=work, daemon=True).start()

    def on_preview(self, kind: str, token: int, path: str | None,
                   error: str | None) -> None:
        panel = self._preview_panels.get(kind)
        if not panel or panel["token"] != token:
            return
        if error or not path:
            self._set_preview_message(kind, token, "预览加载失败")
            return
        self._display_preview_image(kind, token, Path(path))

    def _on_tab_changed(self, _event=None) -> None:
        self._update_nav_style()
        self._update_nav_counts()
        try:
            self.app._material_last_tab = self.notebook.index(self.notebook.select())
        except Exception:
            pass
        if not self.running:
            self.status_var.set("就绪")
        self._update_selection_status()

    def _update_selection_status(self) -> None:
        self._update_start_button()
        if self.running:
            return
        try:
            tab_index = self.notebook.index(self.notebook.select())
        except tk.TclError:
            return
        if tab_index == 0:
            count = len(self.pet_tree.selection())
            skins = 0
            for iid in self.pet_tree.selection():
                skins += len(self._pet_skins(str(iid)))
            if count:
                extra = f"（含皮肤 {skins} 个）" if self.pet_skins_var.get() and skins else ""
                self.status_var.set(f"已选 {count} 只宠物{extra}")
            else:
                self.status_var.set("单击列表项预览，Ctrl / Shift 多选")
        elif tab_index == 1:
            count = len(self.skin_tree.selection())
            self.status_var.set(
                f"已选 {count} 个皮肤" if count else "单击列表项预览，Ctrl / Shift 多选"
            )
        elif tab_index == 2:
            count = len(self.skill_tree.selection())
            self.status_var.set(
                f"已选 {count} 个技能" if count else "单击列表项预览技能说明，Ctrl / Shift 多选"
            )
        elif tab_index == 3:
            count = len(self.map_tree.selection())
            manual = len(self._parse_ids(self.map_ids_var.get()))
            if count or manual:
                self.status_var.set(f"已选 {count} 张地图，手动编号 {manual} 个")
            else:
                self.status_var.set("单击列表项预览地图信息，可手动输入编号")
        elif tab_index == 4:
            count = len(self.npc_tree.selection())
            manual = len(self._parse_ids(self.npc_ids_var.get()))
            if count or manual:
                self.status_var.set(f"已选 {count} 个 NPC，手动编号 {manual} 个")
            else:
                self.status_var.set("单击列表项预览，可手动输入编号")
        elif tab_index == 5:
            count = len(self.other_tree.selection())
            self.status_var.set(
                f"已选 {count} 个素材" if count else "单击列表项预览，Ctrl / Shift 多选"
            )
        elif tab_index == 6:
            count = len(self.recent_tree.selection())
            self.status_var.set(
                f"已选 {count} 条记录，回车或「开始下载」重新下载"
                if count else "选择记录后可一键重新下载"
            )

    def _build_recent_tab(self, notebook) -> None:
        tab = ttk.Frame(notebook, padding=(16, 12))
        notebook.add(tab, text="最近下载")
        tab.rowconfigure(1, weight=1)
        tab.columnconfigure(0, weight=1)

        top = ttk.Frame(tab)
        top.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, 6))
        ttk.Label(top, text="搜索：").pack(side="left")
        self._add_search_control(top, self.recent_search_var, 26, "recent")
        ttk.Label(
            top, text="记录最近下载过的素材，选中后一键重新下载",
            foreground="#666",
        ).pack(side="left")

        body = ttk.Frame(tab)
        body.grid(row=1, column=0, columnspan=2, sticky="nsew")
        body.rowconfigure(0, weight=1)
        body.columnconfigure(0, weight=1)
        self.recent_tree = ttk.Treeview(
            body,
            columns=("time", "type", "name", "id"),
            show="headings",
            selectmode="extended",
            height=14,
        )
        for key, text, width, anchor in (
            ("time", "时间", 120, "center"),
            ("type", "类型", 60, "center"),
            ("name", "名称", 220, "w"),
            ("id", "编号", 100, "center"),
        ):
            self.recent_tree.heading(
                key, text=text, command=lambda k=key: self._sort_list_by("recent", k)
            )
            self.recent_tree.column(
                key, width=width, anchor=anchor, stretch=(key == "name")
            )
        self.recent_tree.grid(row=0, column=0, sticky="nsew")
        ysb = ttk.Scrollbar(body, orient="vertical", command=self.recent_tree.yview)
        ysb.grid(row=0, column=1, sticky="ns")
        self.recent_tree.configure(yscrollcommand=ysb.set)
        self.recent_tree.bind("<Double-1>", lambda _e: self.start_download())
        self.recent_tree.bind(
            "<<TreeviewSelect>>", lambda _e: self._update_selection_status()
        )
        self.recent_tree.bind(
            "<Control-a>", lambda _e, t=self.recent_tree: self._select_all_tree(t)
        )
        self._add_select_controls(top, self.recent_tree)

        opts = ttk.Frame(tab)
        opts.grid(row=2, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Button(
            opts, text="↻ 重新下载所选", command=self.start_download,
        ).pack(side="left")
        ttk.Button(
            opts, text="移除所选记录", command=self._remove_recent_selected,
        ).pack(side="left", padx=(6, 0))
        ttk.Button(
            opts, text="清空记录", command=self._clear_recent,
        ).pack(side="left", padx=(6, 0))
        ttk.Label(
            opts, textvariable=self.recent_count_var, foreground="#666",
        ).pack(side="right")

    def _on_recent_search_changed(self, *_args) -> None:
        if self._recent_search_after is not None:
            try:
                self.after_cancel(self._recent_search_after)
            except Exception:
                pass
        self._recent_search_after = self.after(180, self._refresh_recent_list)

    def _refresh_recent_list(self) -> None:
        self._recent_search_after = None
        query = self.recent_search_var.get().strip().lower()
        items = self._recent_downloads
        if query:
            items = [
                r for r in items
                if query in str(r.get("name") or "").lower()
                or query in str(r.get("id") or "").lower()
                or query in self.RECENT_TYPE_LABELS.get(r.get("kind") or "", "").lower()
            ]
        items = self._apply_list_sort("recent", list(items))
        self._recent_filtered = items
        try:
            self.recent_tree.delete(*self.recent_tree.get_children())
        except tk.TclError:
            pass
        for record in items:
            type_label = self.RECENT_TYPE_LABELS.get(
                record.get("kind") or "", ""
            ) or self.RECENT_TYPE_LABELS.get(record.get("sub") or "", "?")
            iid = self._recent_iid(record)
            try:
                self.recent_tree.insert(
                    "", "end", iid=iid,
                    values=(
                        record.get("time", ""), type_label,
                        record.get("name", ""), record.get("id", ""),
                    ),
                )
            except tk.TclError:
                pass
        if query:
            self.recent_count_var.set(
                f"匹配 {len(items)} 条 · 共 {len(self._recent_downloads)} 条记录"
            )
        else:
            self.recent_count_var.set(f"最近下载 {len(items)} 条记录")
        self._update_nav_counts()
        self._update_start_button()

    @staticmethod
    def _recent_iid(record: dict) -> str:
        return f"{record.get('kind', '')}|{record.get('sub') or ''}|{record.get('id', '')}"

    def _recent_selected(self) -> list[dict]:
        selected = set(self.recent_tree.selection())
        return [r for r in self._recent_filtered if self._recent_iid(r) in selected]

    def _remove_recent_selected(self) -> None:
        selected = {self._recent_iid(r) for r in self._recent_selected()}
        if not selected:
            return
        self._recent_downloads = [
            r for r in self._recent_downloads
            if self._recent_iid(r) not in selected
        ]
        self._refresh_recent_list()
        self._save_download_options()

    def _clear_recent(self) -> None:
        if not self._recent_downloads:
            return
        if not messagebox.askyesno(
            "最近下载", "清空全部最近下载记录？（不会删除已下载的文件）", parent=self
        ):
            return
        self._recent_downloads = []
        self._refresh_recent_list()
        self._save_download_options()

    def _record_recent(self, items: list[tuple[str, str, str, str]]) -> None:
        if not items:
            return
        fresh: list[dict] = []
        seen: set[str] = set()
        stamp = time.strftime("%m-%d %H:%M")
        for kind, sub, item_id, name in items:
            record = {
                "kind": kind, "sub": sub or "", "id": str(item_id),
                "name": str(name or item_id), "time": stamp,
            }
            key = self._recent_iid(record)
            if key in seen:
                continue
            seen.add(key)
            fresh.append(record)
        old_keys = {self._recent_iid(r) for r in fresh}
        self._recent_downloads = fresh + [
            r for r in self._recent_downloads
            if self._recent_iid(r) not in old_keys
        ]
        del self._recent_downloads[self.RECENT_LIMIT:]
        try:
            self._refresh_recent_list()
        except Exception:
            pass
        self._save_download_options()

    def _save_download_options(self) -> None:
        try:
            self.app.cfg.set("download_options", {
                "auto_queue": bool(self.auto_queue_var.get()),
                "skip_existing": bool(self.skip_existing_var.get()),
                "auto_extract": bool(self.auto_extract_var.get()),
                "pet_action": bool(self.pet_action_var.get()),
                "pet_preview": bool(self.pet_preview_var.get()),
                "pet_icon": bool(self.pet_icon_var.get()),
                "pet_skins": bool(self.pet_skins_var.get()),
                "npc_preview": bool(self.npc_preview_var.get()),
                "map_npc": bool(self.map_npc_var.get()),
                "map_bgm": bool(self.map_bgm_var.get()),
                "other_type": self.other_type_var.get(),
            })
            self.app.cfg.set(
                "auto_extract_after_download", bool(self.auto_extract_var.get())
            )
            self.app.cfg.set("search_history", self._search_history)
            self.app.cfg.set(
                "recent_downloads", self._recent_downloads[: self.RECENT_LIMIT]
            )
            self.app.cfg.save()
        except Exception:
            pass

    def _build_skill_tab(self, notebook) -> None:
        tab = ttk.Frame(notebook, padding=(16, 12))
        notebook.add(tab, text="技能特效")
        tab.rowconfigure(1, weight=1)
        tab.columnconfigure(0, weight=1)

        top = ttk.Frame(tab)
        top.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, 6))
        ttk.Label(top, text="搜索：").pack(side="left")
        self._add_search_control(top, self.skill_search_var, 26, "skill")
        ttk.Label(
            top, text="按技能名 / 编号 / 说明 / 特效文件搜索 · Ctrl+A 全选",
            foreground="#666",
        ).pack(side="left")

        body = ttk.Frame(tab)
        body.grid(row=1, column=0, columnspan=2, sticky="nsew")
        body.rowconfigure(0, weight=1)
        body.columnconfigure(0, weight=1)
        self.skill_tree = ttk.Treeview(
            body,
            columns=("id", "name", "property", "power", "pp", "type", "src"),
            show="headings",
            selectmode="extended",
            height=14,
        )
        for key, text, width, anchor in (
            ("id", "技能编号", 70, "center"),
            ("name", "技能名称", 150, "w"),
            ("property", "属性", 55, "center"),
            ("power", "威力", 55, "center"),
            ("pp", "PP", 45, "center"),
            ("type", "类型", 55, "center"),
            ("src", "特效文件", 120, "w"),
        ):
            self.skill_tree.heading(key, text=text, command=lambda k=key: self._sort_list_by("skill", k))
            self.skill_tree.column(
                key, width=width, anchor=anchor, stretch=(key == "name")
            )
        self.skill_tree.grid(row=0, column=0, sticky="nsew")
        ysb = ttk.Scrollbar(body, orient="vertical", command=self.skill_tree.yview)
        ysb.grid(row=0, column=1, sticky="ns")
        self.skill_tree.configure(yscrollcommand=ysb.set)
        self.skill_tree.bind("<Double-1>", lambda _e: self.start_download())
        self.skill_tree.bind("<<TreeviewSelect>>", self._on_skill_select)
        self.skill_tree.bind(
            "<Control-a>", lambda _e, t=self.skill_tree: self._select_all_tree(t)
        )
        self._build_preview_panel(body, "skill")
        self._add_select_controls(top, self.skill_tree)

        opts = ttk.Frame(tab)
        opts.grid(row=2, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Button(
            opts, text="下载全部技能特效（去重）",
            command=self.download_all_skill_effects,
        ).pack(side="left")
        ttk.Label(
            opts, text="技能特效保存到 保存目录/技能特效/<特效文件>",
            foreground="#666",
        ).pack(side="left", padx=(10, 0))
        quick = ttk.Frame(tab)
        quick.grid(row=3, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Label(quick, text="快速筛选：", style="Muted.TLabel").pack(side="left")
        for text, value in (
            ("全部", "all"), ("有特效文件", "effect"),
            ("物理", "physical"), ("魔法", "magic"),
        ):
            ttk.Radiobutton(
                quick, text=text, variable=self.skill_quick_var, value=value,
                command=self._refresh_skill_list,
            ).pack(side="left", padx=(4, 0))
        ttk.Label(
            quick, textvariable=self.skill_count_var, foreground="#666",
        ).pack(side="right")

    def _build_map_tab(self, notebook) -> None:
        tab = ttk.Frame(notebook, padding=(16, 12))
        notebook.add(tab, text="地图场景")
        tab.rowconfigure(1, weight=1)
        tab.columnconfigure(0, weight=1)

        top = ttk.Frame(tab)
        top.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, 6))
        ttk.Label(top, text="搜索：").pack(side="left")
        self._add_search_control(top, self.map_search_var, 26, "map")
        ttk.Label(
            top, text="按地图编号 / 场景名称搜索 · Ctrl+A 全选",
            foreground="#666",
        ).pack(side="left")

        body = ttk.Frame(tab)
        body.grid(row=1, column=0, columnspan=2, sticky="nsew")
        body.rowconfigure(0, weight=1)
        body.columnconfigure(0, weight=1)
        self.map_tree = ttk.Treeview(
            body,
            columns=("id", "name", "bgm"),
            show="headings",
            selectmode="extended",
            height=14,
        )
        for key, text, width, anchor in (
            ("id", "地图编号", 80, "center"),
            ("name", "场景名称", 220, "w"),
            ("bgm", "背景音乐", 260, "w"),
        ):
            self.map_tree.heading(key, text=text, command=lambda k=key: self._sort_list_by("map", k))
            self.map_tree.column(
                key, width=width, anchor=anchor, stretch=(key == "name")
            )
        self.map_tree.grid(row=0, column=0, sticky="nsew")
        ysb = ttk.Scrollbar(body, orient="vertical", command=self.map_tree.yview)
        ysb.grid(row=0, column=1, sticky="ns")
        self.map_tree.configure(yscrollcommand=ysb.set)
        self.map_tree.bind("<Double-1>", lambda _e: self.start_download())
        self.map_tree.bind("<<TreeviewSelect>>", self._on_map_select)
        self.map_tree.bind(
            "<Control-a>", lambda _e, t=self.map_tree: self._select_all_tree(t)
        )
        self._build_preview_panel(body, "map")
        self._add_select_controls(top, self.map_tree)

        opts = ttk.Frame(tab)
        opts.grid(row=2, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Label(opts, text="手动编号（可选）：").pack(side="left")
        ttk.Entry(opts, textvariable=self.map_ids_var, width=18).pack(
            side="left", padx=(4, 8)
        )
        ttk.Checkbutton(
            opts, text="同时下载 npc.xml（若有）", variable=self.map_npc_var
        ).pack(side="left", padx=(0, 8))
        ttk.Checkbutton(
            opts, text="同时下载背景音乐", variable=self.map_bgm_var
        ).pack(side="left")
        quick = ttk.Frame(tab)
        quick.grid(row=3, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Label(quick, text="快速筛选：", style="Muted.TLabel").pack(side="left")
        for text, value in (("全部", "all"), ("有 BGM", "bgm"), ("无 BGM", "nobgm")):
            ttk.Radiobutton(
                quick, text=text, variable=self.map_quick_var, value=value,
                command=self._refresh_map_list,
            ).pack(side="left", padx=(6, 0))
        ttk.Label(
            quick, textvariable=self.map_count_var, foreground="#666",
        ).pack(side="right")
        ttk.Label(
            tab,
            text=(
                "场景 SWF 保存到 保存目录/地图/<编号>/scene.swf；"
                "背景音乐保存到同目录；npc.xml 仅在官方存在时下载，缺失自动跳过。"
            ),
            foreground="#666",
            justify="left",
        ).grid(row=4, column=0, columnspan=2, sticky="w", pady=(2, 0))

    def _build_other_tab(self, notebook) -> None:
        tab = ttk.Frame(notebook, padding=(16, 12))
        notebook.add(tab, text="其他素材")
        tab.rowconfigure(1, weight=1)
        tab.columnconfigure(0, weight=1)

        top = ttk.Frame(tab)
        top.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, 6))
        ttk.Label(top, text="类型：").pack(side="left")
        type_box = ttk.Combobox(
            top, textvariable=self.other_type_var, width=10, state="readonly",
            values=("天赋素材", "装备图标", "天气特效"),
        )
        type_box.pack(side="left", padx=(4, 8))
        type_box.bind("<<ComboboxSelected>>", self._on_other_type_changed)
        ttk.Label(top, text="搜索：").pack(side="left")
        self._add_search_control(top, self.other_search_var, 20, "other")
        ttk.Label(
            top, text="单击预览 · Ctrl/Shift 多选 · Ctrl+A 全选",
            foreground="#666",
        ).pack(side="left")

        body = ttk.Frame(tab)
        body.grid(row=1, column=0, columnspan=2, sticky="nsew")
        body.rowconfigure(0, weight=1)
        body.columnconfigure(0, weight=1)
        self.other_tree = ttk.Treeview(
            body,
            columns=("id", "name", "meta", "desc"),
            show="headings",
            selectmode="extended",
            height=14,
        )
        for key, text, width, anchor in (
            ("id", "编号", 64, "center"),
            ("name", "名称", 150, "w"),
            ("meta", "类型", 70, "center"),
            ("desc", "说明", 300, "w"),
        ):
            self.other_tree.heading(key, text=text, command=lambda k=key: self._sort_list_by("other", k))
            self.other_tree.column(
                key, width=width, anchor=anchor, stretch=(key == "desc")
            )
        self.other_tree.grid(row=0, column=0, sticky="nsew")
        ysb = ttk.Scrollbar(body, orient="vertical", command=self.other_tree.yview)
        ysb.grid(row=0, column=1, sticky="ns")
        self.other_tree.configure(yscrollcommand=ysb.set)
        self.other_tree.bind("<Double-1>", lambda _e: self.start_download())
        self.other_tree.bind("<<TreeviewSelect>>", self._on_other_select)
        self.other_tree.bind(
            "<Control-a>", lambda _e, t=self.other_tree: self._select_all_tree(t)
        )
        self._build_preview_panel(body, "other")
        self._add_select_controls(top, self.other_tree)

        opts = ttk.Frame(tab)
        opts.grid(row=2, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Label(opts, textvariable=self.other_hint_var, foreground="#666").pack(
            side="left"
        )
        ttk.Label(opts, textvariable=self.other_count_var, foreground="#666").pack(
            side="right"
        )

    def _build_npc_tab(self, notebook) -> None:
        tab = ttk.Frame(notebook, padding=(16, 12))
        notebook.add(tab, text="NPC 人物")
        tab.rowconfigure(1, weight=1)
        tab.columnconfigure(0, weight=1)

        top = ttk.Frame(tab)
        top.grid(row=0, column=0, columnspan=2, sticky="ew", pady=(0, 6))
        ttk.Label(top, text="搜索：").pack(side="left")
        self._add_search_control(top, self.npc_search_var, 26, "npc")
        ttk.Label(
            top, text="单击预览 · 按编号 / 名称 / 备注搜索 · Ctrl+A 全选",
            foreground="#666",
        ).pack(side="left")
        self.refresh_npc_btn = ttk.Button(
            top, text="刷新 NPC", command=lambda: self._load_npc_catalog(force=True)
        )
        self.refresh_npc_btn.pack(side="right")
        ToolTip(self.refresh_npc_btn, "重新爬取官方 NPC 列表（公共列表、场景 npc.xml、任务脚本）")

        body = ttk.Frame(tab)
        body.grid(row=1, column=0, columnspan=2, sticky="nsew")
        body.rowconfigure(0, weight=1)
        body.columnconfigure(0, weight=1)
        self.npc_tree = ttk.Treeview(
            body,
            columns=("id", "name", "remark"),
            show="headings",
            selectmode="extended",
            height=13,
        )
        for key, text, width, anchor in (
            ("id", "NPC 编号", 84, "center"),
            ("name", "名称", 200, "w"),
            ("remark", "备注", 380, "w"),
        ):
            self.npc_tree.heading(key, text=text, command=lambda k=key: self._sort_list_by("npc", k))
            self.npc_tree.column(
                key, width=width, anchor=anchor, stretch=(key == "remark")
            )
        self.npc_tree.grid(row=0, column=0, sticky="nsew")
        ysb = ttk.Scrollbar(body, orient="vertical", command=self.npc_tree.yview)
        ysb.grid(row=0, column=1, sticky="ns")
        self.npc_tree.configure(yscrollcommand=ysb.set)
        self.npc_tree.bind("<Double-1>", lambda _e: self.start_download())
        self.npc_tree.bind("<<TreeviewSelect>>", self._on_npc_select)
        self.npc_tree.bind(
            "<Control-a>", lambda _e, t=self.npc_tree: self._select_all_tree(t)
        )
        self._build_preview_panel(body, "npc")
        self._add_select_controls(top, self.npc_tree)

        opts = ttk.Frame(tab)
        opts.grid(row=2, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Label(opts, text="手动编号（可选）：").pack(side="left")
        ttk.Entry(opts, textvariable=self.npc_ids_var, width=26).pack(
            side="left", padx=(4, 10)
        )
        ttk.Checkbutton(
            opts, text="同时下载预览图 preview.png", variable=self.npc_preview_var
        ).pack(side="left")
        quick = ttk.Frame(tab)
        quick.grid(row=3, column=0, columnspan=2, sticky="ew", pady=(6, 0))
        ttk.Label(quick, text="快速筛选：", style="Muted.TLabel").pack(side="left")
        for text, value in (("全部", "all"), ("有名称", "named"), ("未命名", "unnamed")):
            ttk.Radiobutton(
                quick, text=text, variable=self.npc_quick_var, value=value,
                command=self._refresh_npc_list,
            ).pack(side="left", padx=(4, 0))
        ttk.Label(
            quick, textvariable=self.npc_count_var, foreground="#666",
        ).pack(side="right")

        ttk.Label(
            tab,
            text=(
                "示例：145100 = 熙铭将军。将下载 res/npc/<编号>/<编号>.swf 和 preview.png，"
                "保存到  保存目录/NPC/<编号>/。"
            ),
            foreground="#666",
            justify="left",
        ).grid(row=4, column=0, columnspan=2, sticky="w", pady=(6, 0))

    def _build_bottom(self, outer) -> None:
        box = ttk.LabelFrame(outer, text="下载设置", padding=(12, 4, 12, 10))
        box.grid(row=2, column=0, sticky="ew", pady=(10, 0))
        box.columnconfigure(1, weight=1)

        ttk.Label(box, text="保存目录", style="Muted.TLabel").grid(
            row=0, column=0, sticky="w", padx=(0, 8), pady=3
        )
        ttk.Entry(box, textvariable=self.download_dir_var).grid(
            row=0, column=1, sticky="ew", padx=(0, 6)
        )
        ttk.Button(box, text="选择…", command=self._choose_dir).grid(
            row=0, column=2, padx=(0, 4)
        )
        ttk.Button(box, text="打开", command=self._open_dir).grid(row=0, column=3)

        row1 = ttk.Frame(box)
        row1.grid(row=1, column=0, columnspan=4, sticky="ew", pady=(4, 2))
        ttk.Checkbutton(
            row1, text="下载完成后把 SWF 加入队列", variable=self.auto_queue_var
        ).pack(side="left")
        skip_chk = ttk.Checkbutton(
            row1, text="跳过已存在文件", variable=self.skip_existing_var,
        )
        skip_chk.pack(side="left", padx=(14, 0))
        ToolTip(skip_chk, "目标文件已存在且非空时不重复下载（取消勾选则覆盖重新下载）")
        auto_extract_chk = ttk.Checkbutton(
            row1, text="下载完成后自动解析", variable=self.auto_extract_var,
        )
        auto_extract_chk.pack(side="left", padx=(14, 0))
        ToolTip(
            auto_extract_chk,
            "下载的 SWF 加入队列后立即自动解包，并自动选中第一个文件\n"
            "（需同时勾选「下载完成后把 SWF 加入队列」）",
        )
        ttk.Label(
            row1, text="官方 CDN：res.17roco.qq.com", style="Faint.TLabel",
        ).pack(side="right")

        self.progress = ttk.Progressbar(box, mode="determinate", maximum=1, value=0)
        self.progress.grid(row=2, column=0, columnspan=4, sticky="ew", pady=(6, 2))

        actions = ttk.Frame(box)
        actions.grid(row=3, column=0, columnspan=4, sticky="ew", pady=(6, 0))
        ttk.Label(
            actions, textvariable=self.status_var, style="Muted.TLabel",
        ).pack(side="left")
        ttk.Button(
            actions, text="关闭", command=self._on_close,
        ).pack(side="right")
        self.start_btn = ttk.Button(
            actions, text="开始下载", style="Accent.TButton",
            command=self.start_download,
        )
        self.start_btn.pack(side="right", padx=(0, 8))
        self.stop_btn = ttk.Button(
            actions, text="停止", style="Danger.TButton",
            command=self.stop_download, state="disabled",
        )
        self.stop_btn.pack(side="right", padx=(0, 6))
        ToolTip(self.start_btn, "下载当前列表中选中的素材（也可以双击列表项直接下载）")
        ToolTip(self.stop_btn, "停止当前下载任务，已完成的文件会保留")

    # -- 宠物列表 -----------------------------------------------------

    def _schedule_auto_refresh(self) -> None:
        try:
            self._auto_refresh_after = self.after(
                CATALOG_AUTO_REFRESH_MS, self._auto_refresh_catalog
            )
        except tk.TclError:
            self._auto_refresh_after = None

    def _auto_refresh_catalog(self) -> None:
        self._auto_refresh_after = None
        try:
            if not self.winfo_exists():
                return
        except tk.TclError:
            return
        if not self.running:
            self._load_catalog(force=False)
            self._load_npc_catalog(force=False)
        self._schedule_auto_refresh()

    def _set_catalog_data(self, catalog: dict) -> None:
        self.pets = list(catalog.get("pets") or [])
        self.pets_by_id = {str(p["id"]): p for p in self.pets}
        self.skins = list(catalog.get("skins") or [])
        self.skins_by_id = {str(s["id"]): s for s in self.skins}
        self.skins_by_pet = {}
        for skin in self.skins:
            key = str(skin.get("pet_id") or "")
            if key:
                self.skins_by_pet.setdefault(key, []).append(skin)
        self.maps = list(catalog.get("maps") or [])
        self.maps_by_id = {str(m["id"]): m for m in self.maps}
        self.skills = list(catalog.get("skills") or [])
        self.skills_by_id = {str(k["id"]): k for k in self.skills}
        self.talents = list(catalog.get("talents") or [])
        self.equipment = list(catalog.get("equipment") or [])
        self.weather = list(catalog.get("weather") or [])

    def _refresh_all_catalog_lists(self) -> None:
        self._refresh_pet_list()
        self._refresh_skin_list()
        self._refresh_skill_list()
        self._refresh_map_list()
        self._refresh_other_list()
        self._update_nav_counts()

    def _load_catalog(self, force: bool = False) -> None:
        if self.catalog_worker is not None and self.catalog_worker.is_alive():
            return
        cache_dir = Path(self.app.cfg.get("cache_dir"))
        if not force and not self.pets:
            cached = load_cached_catalog(cache_dir)
            if cached:
                catalog, _meta = cached
                self._set_catalog_data(catalog)
                self._catalog_snapshot = catalog
                self._refresh_all_catalog_lists()
        if not self.pets:
            self.count_var.set("宠物列表加载中…")
            self.skin_count_var.set("皮肤列表加载中…")
            self.skill_count_var.set("技能列表加载中…")
            self.map_count_var.set("地图列表加载中…")
            self.other_count_var.set("素材列表加载中…")
        try:
            self.refresh_catalog_btn.configure(state="disabled")
        except tk.TclError:
            pass

        def work() -> None:
            try:
                catalog, source = fetch_pet_catalog(cache_dir, force=force)
            except Exception as exc:
                self.app.post(("material_catalog_error", self, str(exc)))
                return
            self.app.post(("material_catalog", self, catalog, source))

        self.catalog_worker = threading.Thread(target=work, daemon=True)
        self.catalog_worker.start()

    def on_catalog(self, catalog: dict, source: str) -> None:
        catalog = {
            key: list(catalog.get(key) or []) for key in CATALOG_KEYS
        }
        changed = self._catalog_snapshot != catalog
        self._set_catalog_data(catalog)
        self._catalog_snapshot = catalog
        try:
            self.refresh_catalog_btn.configure(state="normal")
        except tk.TclError:
            pass
        if changed:
            self._refresh_all_catalog_lists()
            self.app.log(
                f"素材列表已自动更新：宠物 {len(self.pets)}、皮肤 {len(self.skins)}、"
                f"技能 {len(self.skills)}、地图 {len(self.maps)}、"
                f"天赋 {len(self.talents)}、装备 {len(self.equipment)}、天气 {len(self.weather)}（{source}）"
            )
        else:
            self.app.log(
                f"素材列表已是最新：宠物 {len(self.pets)}、皮肤 {len(self.skins)}、"
                f"技能 {len(self.skills)}、地图 {len(self.maps)}（{source}）"
            )

    def on_catalog_error(self, msg: str) -> None:
        try:
            self.refresh_catalog_btn.configure(state="normal")
        except tk.TclError:
            pass
        if self.pets:
            self.count_var.set(f"刷新失败，继续使用已加载的 {len(self.pets)} 只宠物")
            if not self.skins:
                self.skin_count_var.set("皮肤列表加载失败")
            if not self.skills:
                self.skill_count_var.set("技能列表加载失败")
            if not self.maps:
                self.map_count_var.set("地图列表加载失败")
            if not self.other_items:
                self.other_count_var.set("素材列表加载失败")
            self.app.log(f"素材列表刷新失败：{msg}")
        else:
            self.count_var.set("宠物列表加载失败")
            self.skin_count_var.set("皮肤列表加载失败")
            self.skill_count_var.set("技能列表加载失败")
            self.map_count_var.set("地图列表加载失败")
            self.other_count_var.set("素材列表加载失败")
            messagebox.showerror(
                "在线素材下载", f"无法获取素材列表：\n{msg}", parent=self
            )

    def _on_search_changed(self, *_args) -> None:
        if self._search_after is not None:
            try:
                self.after_cancel(self._search_after)
            except Exception:
                pass
        self._search_after = self.after(180, self._refresh_pet_list)

    def _on_skin_search_changed(self, *_args) -> None:
        if self._skin_search_after is not None:
            try:
                self.after_cancel(self._skin_search_after)
            except Exception:
                pass
        self._skin_search_after = self.after(180, self._refresh_skin_list)

    def _pet_skins(self, pet_id: str) -> list[dict]:
        return self.skins_by_pet.get(str(pet_id), [])

    def _refresh_pet_list(self) -> None:
        self._search_after = None
        query = self.search_var.get().strip().lower()
        if not query:
            matches = self.pets
        else:
            matches = [
                p for p in self.pets
                if query in str(p["id"])
                or query in str(p["name"]).lower()
                or query in str(p["src"]).lower()
                or query in str(p.get("previewSrc", "")).lower()
                or query in " ".join(
                    str(s.get("name") or "") for s in self._pet_skins(p["id"])
                ).lower()
            ]
        quick = self.pet_quick_var.get()
        if quick == "skins":
            matches = [p for p in matches if self._pet_skins(p["id"])]
        elif quick == "icon":
            matches = [p for p in matches if str(p.get("iconSrc") or "").strip()]
        matches = self._apply_list_sort("pet", matches)
        total = len(matches)
        try:
            self.pet_tree.delete(*self.pet_tree.get_children())
        except tk.TclError:
            pass
        for pet in matches:
            skin_count = len(self._pet_skins(pet["id"]))
            try:
                self.pet_tree.insert(
                    "", "end", iid=str(pet["id"]),
                    values=(
                        pet["id"], pet["name"], skin_count or "",
                        pet["src"], pet["iconSrc"],
                    ),
                )
            except tk.TclError:
                pass
        if query or quick != "all":
            self.count_var.set(f"匹配 {total} 只 · 共 {len(self.pets)} 只")
        else:
            self.count_var.set(f"共 {total} 只宠物")
        self._update_start_button()

    def _refresh_skin_list(self) -> None:
        self._skin_search_after = None
        query = self.skin_search_var.get().strip().lower()
        if not query:
            matches = self.skins
        else:
            matches = []
            for skin in self.skins:
                pet = self.pets_by_id.get(str(skin.get("pet_id") or ""), {})
                blob = " ".join((
                    str(skin.get("id") or ""),
                    str(skin.get("name") or ""),
                    str(pet.get("id") or ""),
                    str(pet.get("name") or ""),
                )).lower()
                if query in blob:
                    matches.append(skin)
        matches = self._apply_list_sort("skin", matches)
        try:
            self.skin_tree.delete(*self.skin_tree.get_children())
        except tk.TclError:
            pass
        for skin in matches:
            pet = self.pets_by_id.get(str(skin.get("pet_id") or ""), {})
            pet_label = (
                f"{pet.get('name')}（{pet.get('id')}）" if pet else ""
            )
            try:
                self.skin_tree.insert(
                    "", "end", iid=str(skin["id"]),
                    values=(
                        skin["id"], skin["name"], pet_label,
                        skin["src"], skin["iconSrc"],
                    ),
                )
            except tk.TclError:
                pass
        if query:
            self.skin_count_var.set(f"匹配 {len(matches)} 个 · 共 {len(self.skins)} 个皮肤")
        else:
            self.skin_count_var.set(f"共 {len(self.skins)} 个皮肤")
        self._update_start_button()

    # -- 技能特效 / 地图 / 其他素材列表 -------------------------------

    def _on_skill_search_changed(self, *_args) -> None:
        if self._skill_search_after is not None:
            try:
                self.after_cancel(self._skill_search_after)
            except Exception:
                pass
        self._skill_search_after = self.after(180, self._refresh_skill_list)

    def _refresh_skill_list(self) -> None:
        self._skill_search_after = None
        query = self.skill_search_var.get().strip().lower()
        if not query:
            matches = self.skills
        else:
            matches = [
                k for k in self.skills
                if query in str(k.get("id") or "").lower()
                or query in str(k.get("name") or "").lower()
                or query in str(k.get("property") or "").lower()
                or query in str(k.get("description") or "").lower()
                or query in str(k.get("src") or "").lower()
            ]
        quick = self.skill_quick_var.get()
        if quick == "effect":
            matches = [k for k in matches if str(k.get("src") or "").strip()]
        elif quick == "physical":
            matches = [k for k in matches if str(k.get("attack_type") or "") == "物理"]
        elif quick == "magic":
            matches = [k for k in matches if str(k.get("attack_type") or "") == "魔法"]
        matches = self._apply_list_sort("skill", matches)
        total = len(matches)
        try:
            self.skill_tree.delete(*self.skill_tree.get_children())
        except tk.TclError:
            pass
        for skill in matches:
            try:
                self.skill_tree.insert(
                    "", "end", iid=str(skill["id"]),
                    values=(
                        skill["id"], skill["name"], skill.get("property", ""),
                        skill.get("power", ""), skill.get("pp", ""),
                        skill.get("attack_type", ""), skill.get("src", ""),
                    ),
                )
            except tk.TclError:
                pass
        if query or quick != "all":
            self.skill_count_var.set(f"匹配 {total} 个 · 共 {len(self.skills)} 个技能")
        else:
            self.skill_count_var.set(f"共 {total} 个技能")
        self._update_start_button()

    def _on_map_search_changed(self, *_args) -> None:
        if self._map_search_after is not None:
            try:
                self.after_cancel(self._map_search_after)
            except Exception:
                pass
        self._map_search_after = self.after(180, self._refresh_map_list)

    def _refresh_map_list(self) -> None:
        self._map_search_after = None
        query = self.map_search_var.get().strip().lower()
        if not query:
            matches = self.maps
        else:
            matches = [
                m for m in self.maps
                if query in str(m.get("id") or "").lower()
                or query in str(m.get("name") or "").lower()
                or query in str(m.get("bgm_text") or "").lower()
            ]
        quick = self.map_quick_var.get()
        if quick == "bgm":
            matches = [m for m in matches if m.get("bgm")]
        elif quick == "nobgm":
            matches = [m for m in matches if not m.get("bgm")]
        matches = self._apply_list_sort("map", matches)
        try:
            self.map_tree.delete(*self.map_tree.get_children())
        except tk.TclError:
            pass
        for item in matches:
            try:
                self.map_tree.insert(
                    "", "end", iid=str(item["id"]),
                    values=(item["id"], item["name"], item.get("bgm_text", "")),
                )
            except tk.TclError:
                pass
        if query or quick != "all":
            self.map_count_var.set(f"匹配 {len(matches)} 张 · 共 {len(self.maps)} 张地图")
        else:
            self.map_count_var.set(f"共 {len(self.maps)} 张地图")
        self._update_start_button()

    def _other_type_kind(self) -> str:
        return {
            "天赋素材": "talent",
            "装备图标": "equipment",
            "天气特效": "weather",
        }.get(self.other_type_var.get(), "talent")

    def _on_other_type_changed(self, _event=None) -> None:
        self.other_search_var.set("")
        if self._other_search_after is not None:
            try:
                self.after_cancel(self._other_search_after)
            except Exception:
                pass
            self._other_search_after = None
        self._refresh_other_list()
        self._update_nav_counts()
        self._clear_preview("other")

    def _on_other_search_changed(self, *_args) -> None:
        if self._other_search_after is not None:
            try:
                self.after_cancel(self._other_search_after)
            except Exception:
                pass
        self._other_search_after = self.after(180, self._refresh_other_list)

    def _refresh_other_list(self) -> None:
        self._other_search_after = None
        kind = self._other_type_kind()
        if kind == "talent":
            items = [dict(t, kind="talent") for t in self.talents]
            self.other_hint_var.set(
                "将下载天赋大图/小图 PNG 和描述 SWF（若有），保存到 保存目录/天赋/<编号><名称>/。"
            )
        elif kind == "equipment":
            items = [dict(e, kind="equipment") for e in self.equipment]
            self.other_hint_var.set(
                "将下载装备图标 <类型>_<编号>.png，保存到 保存目录/装备图标/。"
            )
        else:
            items = [dict(w, kind="weather") for w in self.weather]
            self.other_hint_var.set(
                "将下载天气特效 res/combat/weather/<编号>.swf，保存到 保存目录/战斗特效/weather/。"
            )
        query = self.other_search_var.get().strip().lower()
        if query:
            items = [
                x for x in items
                if query in str(x.get("id") or "").lower()
                or query in str(x.get("name") or "").lower()
                or query in str(x.get("description") or "").lower()
                or query in str(x.get("type_label") or "").lower()
            ]
        items = self._apply_list_sort("other", items)
        self.other_items = items
        self.other_by_id = {str(x["id"]): x for x in items}
        try:
            self.other_tree.delete(*self.other_tree.get_children())
        except tk.TclError:
            pass
        for item in items:
            iid = str(item["id"])
            if kind == "talent":
                values = (
                    item["id"], item["name"], "天赋",
                    item.get("description", ""),
                )
            elif kind == "equipment":
                meta = f"Lv.{item.get('level', '')} · {item.get('get_from', '')}"
                values = (
                    item["id"], item["name"], item.get("type_label", ""), meta,
                )
            else:
                values = (
                    item["id"], item["name"], "天气",
                    item.get("description", ""),
                )
            try:
                self.other_tree.insert("", "end", iid=iid, values=values)
            except tk.TclError:
                pass
        if kind == "talent":
            total_label = f"{len(self.talents)} 个天赋"
        elif kind == "equipment":
            total_label = f"{len(self.equipment)} 件装备"
        else:
            total_label = f"{len(self.weather)} 个天气"
        if query:
            self.other_count_var.set(f"匹配 {len(items)} 个 · 共 {total_label}")
        else:
            self.other_count_var.set(f"共 {total_label}")
        self._update_start_button()

    # -- NPC 列表 -----------------------------------------------------

    def _load_npc_catalog(self, force: bool = False) -> None:
        if self.npc_worker is not None and self.npc_worker.is_alive():
            return
        cache_dir = Path(self.app.cfg.get("cache_dir"))
        if not force and not self.npcs:
            cached = load_cached_npc_catalog(cache_dir)
            if cached:
                npcs, _meta = cached
                self._set_npc_data(npcs)
                self._refresh_npc_list()
                self._update_nav_counts()
        if not self.npcs:
            self.npc_count_var.set("NPC列表加载中…")
        try:
            self.refresh_npc_btn.configure(state="disabled")
        except tk.TclError:
            pass

        def work() -> None:
            try:
                npcs, source = fetch_npc_catalog(cache_dir, force=force)
            except Exception as exc:
                self.app.post(("material_npc_error", self, str(exc)))
                return
            self.app.post(("material_npc_catalog", self, npcs, source))

        self.npc_worker = threading.Thread(target=work, daemon=True)
        self.npc_worker.start()

    def _set_npc_data(self, npcs: list[dict]) -> None:
        self.npcs = list(npcs)
        self.npcs_by_id = {str(n["id"]): n for n in self.npcs}

    def on_npc_catalog(self, npcs: list[dict], source: str) -> None:
        npcs = list(npcs or [])
        changed = npcs != self.npcs
        self._set_npc_data(npcs)
        try:
            self.refresh_npc_btn.configure(state="normal")
        except tk.TclError:
            pass
        if changed:
            self._refresh_npc_list()
            self._update_nav_counts()
            self.app.log(f"NPC 列表已自动更新：{len(self.npcs)} 个（{source}）")
        else:
            self.app.log(f"NPC 列表已是最新：{len(self.npcs)} 个（{source}）")

    def on_npc_error(self, msg: str) -> None:
        try:
            self.refresh_npc_btn.configure(state="normal")
        except tk.TclError:
            pass
        if self.npcs:
            self.app.log(
                f"NPC 列表刷新失败，继续使用已加载的 {len(self.npcs)} 个：{msg}"
            )
        else:
            self.npc_count_var.set("NPC列表加载失败，可手动输入编号")
            self.app.log(f"NPC 列表加载失败：{msg}")

    def _on_npc_search_changed(self, *_args) -> None:
        if self._npc_search_after is not None:
            try:
                self.after_cancel(self._npc_search_after)
            except Exception:
                pass
        self._npc_search_after = self.after(180, self._refresh_npc_list)

    def _refresh_npc_list(self) -> None:
        self._npc_search_after = None
        query = self.npc_search_var.get().strip().lower()
        if not query:
            matches = self.npcs
        else:
            matches = [
                n for n in self.npcs
                if query in str(n.get("id") or "").lower()
                or query in str(n.get("name") or "（未命名）").lower()
                or query in str(n.get("remark") or "").lower()
            ]
        quick = self.npc_quick_var.get()
        if quick == "named":
            matches = [n for n in matches if str(n.get("name") or "").strip()]
        elif quick == "unnamed":
            matches = [n for n in matches if not str(n.get("name") or "").strip()]
        matches = self._apply_list_sort("npc", matches)
        try:
            self.npc_tree.delete(*self.npc_tree.get_children())
        except tk.TclError:
            pass
        for npc in matches:
            display_name = str(npc.get("name") or "（未命名）")
            try:
                self.npc_tree.insert(
                    "", "end", iid=str(npc["id"]),
                    values=(npc["id"], display_name, npc.get("remark") or ""),
                )
            except tk.TclError:
                pass
        if query or quick != "all":
            self.npc_count_var.set(f"匹配 {len(matches)} 个 · 共 {len(self.npcs)} 个 NPC")
        else:
            self.npc_count_var.set(f"共 {len(self.npcs)} 个 NPC")
        self._update_start_button()

    # -- 下载 ---------------------------------------------------------

    @staticmethod
    def _parse_ids(text: str) -> list[str]:
        out: list[str] = []
        for token in re.findall(r"\d+", text or ""):
            if token not in out:
                out.append(token)
        return out

    @staticmethod
    def _asset_folder_name(entity: dict) -> str:
        num = entity.get("num") or 0
        label = safe_name(entity.get("name") or entity.get("id") or "")
        return f"{num:04d}{label}" if num else label

    def _append_asset_tasks(self, tasks: list[DownloadTask], entity: dict,
                            folder: Path, label: str, add_queue: bool) -> None:
        if self.pet_action_var.get() and entity.get("src"):
            name = Path(entity["src"]).name
            tasks.append(DownloadTask(
                f"{RESOURCE_BASE}/res/combat/spirits/{quote(name)}",
                folder / name, f"{label} 动作 SWF", add_queue,
            ))
        if self.pet_preview_var.get() and entity.get("previewSrc"):
            name = Path(entity["previewSrc"]).name
            tasks.append(DownloadTask(
                f"{RESOURCE_BASE}/res/combat/previews/{quote(name)}",
                folder / name, f"{label} 待机 SWF", add_queue,
            ))
        if self.pet_icon_var.get() and entity.get("iconSrc"):
            name = Path(entity["iconSrc"]).name
            tasks.append(DownloadTask(
                f"{RESOURCE_BASE}/res/combat/icons/{quote(name)}",
                folder / name, f"{label} 图标 PNG", False,
            ))

    def _prepare_root(self) -> Path | None:
        root_text = self.download_dir_var.get().strip().strip('"')
        if not root_text:
            messagebox.showinfo("在线素材下载", "请先选择保存目录。", parent=self)
            return None
        root = Path(root_text)
        try:
            root.mkdir(parents=True, exist_ok=True)
        except Exception as exc:
            messagebox.showerror(
                "在线素材下载", f"无法创建保存目录：\n{root}\n{exc}", parent=self
            )
            return None
        self.app.cfg.set("download_dir", str(root))
        self.app.cfg.save()
        return root

    def _launch_download(self, tasks: list[DownloadTask], root: Path,
                         skip_existing: bool | None = None,
                         recent: list[tuple[str, str, str, str]] | None = None,
                         pipeline: bool = False) -> None:
        if not tasks:
            messagebox.showinfo("在线素材下载", "没有可下载的素材。", parent=self)
            return
        self._last_root = root
        self._pipeline_mode = bool(pipeline)
        self._auto_extract_pending = bool(
            self.auto_extract_var.get() and self.auto_queue_var.get()
        )
        self._record_recent(recent or [])
        self._save_download_options()
        self.running = True
        self.stop_event = threading.Event()
        self.progress.configure(maximum=max(1, len(tasks)), value=0)
        self.status_var.set(
            f"开始下载 {len(tasks)} 个文件"
            + ("（快速封面模式）" if pipeline else "") + "…"
        )
        self.start_btn.configure(state="disabled", text="下载中…")
        self.stop_btn.configure(state="normal")
        if skip_existing is None:
            skip_existing = bool(self.skip_existing_var.get())
        self.app.log(
            f"开始在线素材下载：{len(tasks)} 个文件 → {root}"
            + ("（跳过已存在）" if skip_existing else "")
            + ("（快速封面：下载后自动解析并导出待机首帧）" if pipeline else "")
        )
        self.worker = MaterialDownloadWorker(
            self.app, self, tasks, self.stop_event,
            skip_existing=skip_existing,
        )
        self.worker.start()

    def _map_tasks(self, ids: list[str], root: Path, add_queue: bool) -> None:
        for mid in ids:
            item = self.maps_by_id.get(str(mid), {})
            map_name = item.get("name") or f"地图 {mid}"
            folder = root / "地图" / mid
            tasks_scene = DownloadTask(
                f"{RESOURCE_BASE}/res/scene/{mid}/scene.swf",
                folder / "scene.swf",
                f"{map_name} scene.swf", add_queue,
            )
            self._pending_map_tasks.append(tasks_scene)
            if self.map_npc_var.get():
                self._pending_map_tasks.append(DownloadTask(
                    f"{RESOURCE_BASE}/res/scene/{mid}/npc.xml",
                    folder / "npc.xml",
                    f"{map_name} npc.xml", False, optional=True,
                ))
            if self.map_bgm_var.get():
                for bgm in item.get("bgm") or []:
                    self._pending_map_tasks.append(DownloadTask(
                        f"{RESOURCE_BASE}/res/music/{quote(bgm)}",
                        folder / bgm,
                        f"{map_name} 背景音乐 {bgm}", False, optional=True,
                    ))

    def download_all_skill_effects(self) -> None:
        if self.running:
            return
        if not self.skills:
            messagebox.showinfo("在线素材下载", "技能列表尚未加载。", parent=self)
            return
        root = self._prepare_root()
        if root is None:
            return
        srcs: list[str] = []
        labels: dict[str, str] = {}
        for skill in self.skills:
            src = str(skill.get("src") or "").strip()
            if not src:
                continue
            if src not in labels:
                srcs.append(src)
                labels[src] = str(skill.get("name") or "")
        if not srcs:
            messagebox.showinfo("在线素材下载", "技能列表里没有可下载的特效文件。", parent=self)
            return
        if not messagebox.askyesno(
            "在线素材下载",
            f"将下载全部 {len(srcs)} 个技能特效 SWF（已按特效文件去重）到：\n"
            f"{root / '技能特效'}\n继续吗？",
            parent=self,
        ):
            return
        add_queue = bool(self.auto_queue_var.get())
        tasks = [
            DownloadTask(
                f"{RESOURCE_BASE}/res/combat/effects/{quote(src)}",
                root / "技能特效" / src,
                f"技能特效 {src}（{labels.get(src, '')}）",
                add_queue, optional=True,
            )
            for src in srcs
        ]
        self._launch_download(tasks, root)

    def _tasks_for_pets(self, ids, root: Path, add_queue: bool,
                        recent: list) -> list[DownloadTask]:
        tasks: list[DownloadTask] = []
        for pid in ids:
            pet = self.pets_by_id.get(str(pid))
            if pet is None:
                continue
            folder = root / self._asset_folder_name(pet)
            self._append_asset_tasks(tasks, pet, folder, pet["name"], add_queue)
            recent.append(("pet", "", str(pid), pet.get("name")))
            if self.pet_skins_var.get():
                for skin in self._pet_skins(pid):
                    skin_folder = root / self._asset_folder_name(skin)
                    self._append_asset_tasks(
                        tasks, skin, skin_folder, skin["name"], add_queue
                    )
                    recent.append(("skin", "", skin["id"], skin.get("name")))
        return tasks

    def _tasks_for_skins(self, ids, root: Path, add_queue: bool,
                         recent: list) -> list[DownloadTask]:
        tasks: list[DownloadTask] = []
        for sid in ids:
            skin = self.skins_by_id.get(str(sid))
            if skin is None:
                continue
            folder = root / self._asset_folder_name(skin)
            self._append_asset_tasks(tasks, skin, folder, skin["name"], add_queue)
            recent.append(("skin", "", str(sid), skin.get("name")))
        return tasks

    def _tasks_for_skills(self, ids, root: Path, add_queue: bool,
                          recent: list) -> list[DownloadTask]:
        tasks: list[DownloadTask] = []
        seen_src: set[str] = set()
        for sid in ids:
            skill = self.skills_by_id.get(str(sid))
            if skill is None:
                continue
            src = str(skill.get("src") or "").strip()
            if not src or src in seen_src:
                continue
            seen_src.add(src)
            tasks.append(DownloadTask(
                f"{RESOURCE_BASE}/res/combat/effects/{quote(src)}",
                root / "技能特效" / src,
                f"{skill['name']} 技能特效 SWF", add_queue,
                optional=True,
            ))
            recent.append(("skill", "", str(sid), skill.get("name")))
        return tasks

    def _tasks_for_maps(self, ids, root: Path, add_queue: bool,
                        recent: list) -> list[DownloadTask]:
        self._pending_map_tasks = []
        self._map_tasks(ids, root, add_queue)
        for mid in ids:
            item = self.maps_by_id.get(str(mid), {})
            recent.append(("map", "", str(mid), item.get("name") or f"地图 {mid}"))
        return list(self._pending_map_tasks)

    def _tasks_for_npcs(self, ids, root: Path, add_queue: bool,
                        recent: list) -> list[DownloadTask]:
        tasks: list[DownloadTask] = []
        for nid in ids:
            npc_name = self.npcs_by_id.get(str(nid), {}).get("name") or f"NPC {nid}"
            tasks.append(DownloadTask(
                f"{RESOURCE_BASE}/res/npc/{nid}/{nid}.swf",
                root / "NPC" / nid / f"{nid}.swf",
                f"{npc_name} 动作 SWF", add_queue,
            ))
            if self.npc_preview_var.get():
                tasks.append(DownloadTask(
                    f"{RESOURCE_BASE}/res/npc/{nid}/preview.png",
                    root / "NPC" / nid / "preview.png",
                    f"{npc_name} 预览 PNG", False,
                ))
            recent.append(("npc", "", str(nid), npc_name))
        return tasks

    def _tasks_for_others(self, sub: str, ids, root: Path, add_queue: bool,
                          recent: list) -> list[DownloadTask]:
        source = {
            "talent": self.talents, "equipment": self.equipment,
            "weather": self.weather,
        }.get(sub) or []
        lookup = {str(x.get("id")): x for x in source}
        tasks: list[DownloadTask] = []
        for oid in ids:
            item = lookup.get(str(oid))
            if item is None:
                continue
            name = item.get("name") or oid
            if sub == "talent":
                folder = root / "天赋" / f"{int(oid):03d}{safe_name(str(name))}"
                for suffix, label, keep in (
                    ("_big.png", "大图 PNG", False),
                    ("_small.png", "小图 PNG", False),
                    ("_des.swf", "描述 SWF", add_queue),
                ):
                    fname = f"{oid}{suffix}"
                    tasks.append(DownloadTask(
                        f"{RESOURCE_BASE}/res/talent/{fname}",
                        folder / fname,
                        f"{name} 天赋{label}", keep,
                        optional=(suffix == "_des.swf"),
                    ))
            elif sub == "equipment":
                fname = f"{item.get('type', '0')}_{oid}.png"
                tasks.append(DownloadTask(
                    f"{RESOURCE_BASE}/res/combat/equipments/{fname}",
                    root / "装备图标" / fname,
                    f"{name} 装备图标 PNG", False,
                ))
            else:
                src = str(item.get("src") or f"{oid}.swf")
                tasks.append(DownloadTask(
                    f"{RESOURCE_BASE}/res/combat/weather/{quote(src)}",
                    root / "战斗特效" / "weather" / src,
                    f"{name} 天气特效 SWF", add_queue,
                    optional=True,
                ))
            recent.append((sub, sub, str(oid), name))
        return tasks

    def _tasks_for_recent(self, root: Path, add_queue: bool, recent: list):
        records = self._recent_selected()
        if not records:
            messagebox.showinfo(
                "在线素材下载", "请先在最近下载列表里选择记录。", parent=self
            )
            return None
        groups: dict[str, list[str]] = {}
        for record in records:
            kind = str(record.get("kind") or "")
            groups.setdefault(kind, []).append(str(record.get("id")))
        tasks: list[DownloadTask] = []
        builders = {
            "pet": self._tasks_for_pets, "skin": self._tasks_for_skins,
            "skill": self._tasks_for_skills, "map": self._tasks_for_maps,
            "npc": self._tasks_for_npcs,
        }
        for kind, ids in groups.items():
            builder = builders.get(kind)
            if builder is not None:
                tasks.extend(builder(ids, root, add_queue, recent))
            elif kind in ("talent", "equipment", "weather"):
                tasks.extend(
                    self._tasks_for_others(kind, ids, root, add_queue, recent)
                )
        if not tasks:
            messagebox.showinfo(
                "在线素材下载", "所选记录对应的素材已不在官方列表中。", parent=self
            )
        return tasks

    def _collect_tasks(self, root: Path):
        """按当前分类的选择生成下载任务；返回 None 表示已经提示过用户。"""
        tab_index = self.notebook.index(self.notebook.select())
        add_queue = bool(self.auto_queue_var.get())
        recent: list[tuple[str, str, str, str]] = []
        tasks: list[DownloadTask] = []

        if tab_index == 0:
            ids = [
                iid for iid in self.pet_tree.selection()
                if str(iid) in self.pets_by_id
            ]
            if not ids:
                messagebox.showinfo(
                    "在线素材下载", "请先在列表里选择至少一只宠物。", parent=self
                )
                return None
            if not (
                self.pet_action_var.get()
                or self.pet_preview_var.get()
                or self.pet_icon_var.get()
            ):
                messagebox.showinfo(
                    "在线素材下载", "请至少勾选一种下载内容。", parent=self
                )
                return None
            tasks = self._tasks_for_pets(ids, root, add_queue, recent)
        elif tab_index == 1:
            ids = [
                iid for iid in self.skin_tree.selection()
                if str(iid) in self.skins_by_id
            ]
            if not ids:
                messagebox.showinfo(
                    "在线素材下载", "请先在皮肤列表里选择至少一个皮肤。", parent=self
                )
                return None
            if not (
                self.pet_action_var.get()
                or self.pet_preview_var.get()
                or self.pet_icon_var.get()
            ):
                messagebox.showinfo(
                    "在线素材下载", "请至少勾选一种下载内容。", parent=self
                )
                return None
            tasks = self._tasks_for_skins(ids, root, add_queue, recent)
        elif tab_index == 2:
            ids = [
                iid for iid in self.skill_tree.selection()
                if str(iid) in self.skills_by_id
            ]
            if not ids:
                messagebox.showinfo(
                    "在线素材下载", "请先在技能列表里选择至少一个技能。", parent=self
                )
                return None
            tasks = self._tasks_for_skills(ids, root, add_queue, recent)
        elif tab_index == 3:
            ids = [
                str(iid) for iid in self.map_tree.selection()
                if str(iid) in self.maps_by_id
            ]
            for extra in self._parse_ids(self.map_ids_var.get()):
                if extra not in ids:
                    ids.append(extra)
            if not ids:
                messagebox.showinfo(
                    "在线素材下载",
                    "请在列表里选择地图，或手动输入地图编号（例如 103）。",
                    parent=self,
                )
                return None
            tasks = self._tasks_for_maps(ids, root, add_queue, recent)
        elif tab_index == 4:
            ids = [
                str(iid) for iid in self.npc_tree.selection()
                if str(iid) in self.npcs_by_id
            ]
            for extra in self._parse_ids(self.npc_ids_var.get()):
                if extra not in ids:
                    ids.append(extra)
            if not ids:
                messagebox.showinfo(
                    "在线素材下载",
                    "请在列表里选择 NPC，或手动输入 NPC 编号（例如 145100）。",
                    parent=self,
                )
                return None
            tasks = self._tasks_for_npcs(ids, root, add_queue, recent)
        elif tab_index == 5:
            ids = [
                iid for iid in self.other_tree.selection()
                if str(iid) in self.other_by_id
            ]
            if not ids:
                messagebox.showinfo(
                    "在线素材下载", "请先在列表里选择至少一个素材。", parent=self
                )
                return None
            tasks = self._tasks_for_others(
                self._other_type_kind(), ids, root, add_queue, recent
            )
        else:
            tasks = self._tasks_for_recent(root, add_queue, recent)
            if tasks is None:
                return None
        return tasks, recent

    def start_download(self, *_args) -> None:
        if self.running:
            return
        root = self._prepare_root()
        if root is None:
            return
        result = self._collect_tasks(root)
        if result is None:
            return
        tasks, recent = result
        if not tasks:
            messagebox.showinfo("在线素材下载", "没有可下载的素材。", parent=self)
            return
        if len(tasks) > self.CONFIRM_DOWNLOAD_THRESHOLD:
            if not messagebox.askyesno(
                "确认下载",
                f"即将下载 {len(tasks)} 个文件：\n{root}\n\n"
                "数量较多，下载可能需要一些时间，确定继续吗？",
                parent=self,
            ):
                self.status_var.set("已取消下载")
                self._update_start_button()
                return
        self._record_search_for_current_tab()
        self._launch_download(tasks, root, recent=recent)

    def start_cover_pipeline(self) -> None:
        """快速封面：下载动作 SWF → 自动解析 → 导出「待机」首帧，全程不再弹确认。"""
        if self.running:
            return
        try:
            tab_index = self.notebook.index(self.notebook.select())
        except Exception:
            return
        if tab_index not in (0, 1):
            return
        if tab_index == 0:
            table, tree, label = self.pets_by_id, self.pet_tree, "宠物"
        else:
            table, tree, label = self.skins_by_id, self.skin_tree, "皮肤"
        ids = [iid for iid in tree.selection() if str(iid) in table]
        if not ids:
            messagebox.showinfo(
                "快速封面", f"请先在列表里选择至少一个{label}。", parent=self
            )
            return
        root = self._prepare_root()
        if root is None:
            return
        recent: list[tuple[str, str, str, str]] = []
        saved = (
            self.pet_action_var.get(), self.pet_preview_var.get(),
            self.pet_icon_var.get(),
        )
        self.pet_action_var.set(True)
        self.pet_preview_var.set(False)
        self.pet_icon_var.set(False)
        try:
            if tab_index == 0:
                tasks = self._tasks_for_pets(ids, root, True, recent)
            else:
                tasks = self._tasks_for_skins(ids, root, True, recent)
        finally:
            self.pet_action_var.set(saved[0])
            self.pet_preview_var.set(saved[1])
            self.pet_icon_var.set(saved[2])
        if not tasks:
            messagebox.showinfo("快速封面", "所选项目没有可下载的动作 SWF。", parent=self)
            return
        try:
            target = self.app._parse_target(silent=True) or int(
                self.app.cfg.get("target_size", 4096)
            )
        except Exception:
            target = 4096
        if not messagebox.askyesno(
            "快速封面",
            f"将对 {len(ids)} 个{label}自动执行：\n\n"
            "1. 下载动作 SWF（已存在的文件自动跳过）\n"
            "2. 自动解析（已有缓存时直接复用）\n"
            f"3. 导出「待机」首帧（{target}px）到各资源目录的导出文件夹\n\n"
            "之后在主窗口查看进度，中途可点「停止」。继续吗？",
            parent=self,
        ):
            return
        self._launch_download(
            tasks, root, skip_existing=True, recent=recent, pipeline=True,
        )

    def stop_download(self) -> None:
        if self.running:
            self.stop_event.set()
            self.status_var.set("正在停止…")

    def on_progress(self, done: int, total: int, text: str) -> None:
        try:
            self.progress.configure(maximum=max(1, total), value=done)
            self.status_var.set(text)
        except tk.TclError:
            pass

    def on_done(self, ok: bool, canceled: bool, paths: list[Path],
                added: list[Path], failures: list[str], total: int,
                skipped: list[Path] | None = None,
                failed_tasks: list[DownloadTask] | None = None,
                pipeline: bool = False) -> None:
        skipped = list(skipped or [])
        failed_tasks = list(failed_tasks or [])
        self.running = False
        self._auto_extract_pending = False
        self._last_failed_tasks = failed_tasks
        try:
            self.stop_btn.configure(state="disabled")
        except tk.TclError:
            pass
        self._update_start_button()
        if canceled:
            self.status_var.set(
                f"已停止：完成 {len(paths)}/{total}"
                + (f"，跳过 {len(skipped)}" if skipped else "")
            )
        elif failures:
            self.status_var.set(
                f"完成 {len(paths)}/{total}，失败 {len(failures)}"
                + (f"，跳过 {len(skipped)}" if skipped else "")
            )
        else:
            self.status_var.set(
                f"全部完成：{len(paths)} 个文件"
                + (f"，跳过 {len(skipped)} 个" if skipped else "")
            )
        if pipeline and not canceled and not failures:
            self.status_var.set(
                f"下载完成：{len(paths)} 个文件，正在主窗口自动解析并导出封面…"
            )
            self.app.log("快速封面：下载完成，开始自动解析")
            return
        summary_lines = [f"成功下载：{len(paths)} 个文件"]
        if skipped:
            summary_lines.append(f"跳过已存在：{len(skipped)} 个")
        if failures:
            summary_lines.append(f"失败：{len(failures)} 个")
        if added and self.auto_queue_var.get():
            summary_lines.append(f"已加入队列：{len(added)} 个 SWF")
        if canceled:
            summary_lines.append("任务已停止")
        summary = " · ".join(summary_lines)
        title = "下载完成" if not failures else "下载完成（有失败）"
        if canceled and not failures:
            title = "下载已停止"
        try:
            if (self._result_dialog is not None
                    and self._result_dialog.winfo_exists()):
                self._result_dialog.destroy()
        except Exception:
            pass
        try:
            self._result_dialog = DownloadResultDialog(
                self, title, summary, failures, failed_tasks,
                self._last_root,
                on_open_dir=self._open_dir,
                on_retry=self._retry_failed_tasks,
            )
        except Exception:
            if failures:
                names = "\n".join(f"· {name}" for name in failures[:10])
                extra = (
                    f"\n… 另有 {len(failures) - 10} 个失败"
                    if len(failures) > 10 else ""
                )
                messagebox.showwarning(
                    "在线素材下载",
                    f"下载完成，但有 {len(failures)} 个文件失败：\n{names}{extra}",
                    parent=self,
                )
            else:
                messagebox.showinfo(
                    "在线素材下载", summary, parent=self,
                )

    def _retry_failed_tasks(self, tasks: list[DownloadTask]) -> None:
        if self.running or not tasks:
            return
        root = self._last_root
        if root is None:
            root = self._prepare_root()
            if root is None:
                return
        try:
            root.mkdir(parents=True, exist_ok=True)
        except Exception:
            pass
        self._launch_download(list(tasks), root)

    def _selected_item_count(self) -> int:
        if not hasattr(self, "notebook"):
            return 0
        try:
            tab_index = self.notebook.index(self.notebook.select())
        except Exception:
            return 0
        if tab_index == 0:
            ids = [
                iid for iid in self.pet_tree.selection()
                if str(iid) in self.pets_by_id
            ]
            count = len(ids)
            if self.pet_skins_var.get():
                for pid in ids:
                    count += len(self._pet_skins(pid))
            return count
        if tab_index == 1:
            return len([
                iid for iid in self.skin_tree.selection()
                if str(iid) in self.skins_by_id
            ])
        if tab_index == 2:
            return len([
                iid for iid in self.skill_tree.selection()
                if str(iid) in self.skills_by_id
            ])
        if tab_index == 3:
            ids = {
                str(iid) for iid in self.map_tree.selection()
                if str(iid) in self.maps_by_id
            }
            ids.update(self._parse_ids(self.map_ids_var.get()))
            return len(ids)
        if tab_index == 4:
            ids = {
                str(iid) for iid in self.npc_tree.selection()
                if str(iid) in self.npcs_by_id
            }
            ids.update(self._parse_ids(self.npc_ids_var.get()))
            return len(ids)
        if tab_index == 5:
            return len([
                iid for iid in self.other_tree.selection()
                if str(iid) in self.other_by_id
            ])
        return len(self.recent_tree.selection())

    def _update_start_button(self) -> None:
        if not hasattr(self, "start_btn"):
            return
        if self.running:
            try:
                self.start_btn.configure(state="disabled", text="下载中…")
            except tk.TclError:
                pass
            return
        count = self._selected_item_count()
        try:
            self.start_btn.configure(
                state="normal" if count > 0 else "disabled",
                text=f"开始下载 ({count})" if count > 0 else "开始下载",
            )
        except tk.TclError:
            pass

    # -- 目录与关闭 ---------------------------------------------------

    def _choose_dir(self) -> None:
        folder = filedialog.askdirectory(
            title="选择素材保存目录",
            initialdir=self.download_dir_var.get() or default_material_dir(),
            parent=self,
        )
        if folder:
            self.download_dir_var.set(folder)

    def _open_dir(self) -> None:
        root_text = self.download_dir_var.get().strip() or default_material_dir()
        root = Path(root_text)
        try:
            root.mkdir(parents=True, exist_ok=True)
        except Exception as exc:
            messagebox.showerror(
                "在线素材下载", f"无法打开目录：{root}\n{exc}", parent=self
            )
            return
        self.app._open_path(root)

    def _on_close(self) -> None:
        self._drag_state = None
        self._save_download_options()
        if self.running:
            if not messagebox.askyesno(
                "在线素材下载", "正在下载，停止并关闭窗口？", parent=self
            ):
                return
            self.stop_event.set()
            try:
                if self.worker is not None:
                    self.worker.join(timeout=1.0)
            except Exception:
                pass
        if self._auto_refresh_after is not None:
            try:
                self.after_cancel(self._auto_refresh_after)
            except Exception:
                pass
            self._auto_refresh_after = None
        if self._npc_search_after is not None:
            try:
                self.after_cancel(self._npc_search_after)
            except Exception:
                pass
            self._npc_search_after = None
        if self._manual_npc_after is not None:
            try:
                self.after_cancel(self._manual_npc_after)
            except Exception:
                pass
            self._manual_npc_after = None
        if self._recent_search_after is not None:
            try:
                self.after_cancel(self._recent_search_after)
            except Exception:
                pass
            self._recent_search_after = None
        for attr in ("_skill_search_after", "_map_search_after", "_other_search_after",
                     "_preview_debounce_after"):
            timer = getattr(self, attr, None)
            if timer is not None:
                try:
                    self.after_cancel(timer)
                except Exception:
                    pass
                setattr(self, attr, None)
        self.app.material_dialog = None
        self.destroy()


class DownloadResultDialog(tk.Toplevel):
    """下载完成结果窗口：查看失败列表、复制失败项、重试失败项或打开保存目录。"""

    def __init__(self, parent, title: str, summary: str,
                 failures: list[str], failed_tasks: list[DownloadTask],
                 saved_root: Path | None, on_open_dir=None, on_retry=None):
        super().__init__(parent)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.parent_dialog = parent
        self.failures = list(failures)
        self.failed_tasks = list(failed_tasks)
        self.saved_root = saved_root
        self.on_open_dir = on_open_dir
        self.on_retry = on_retry
        self.title(title)
        self.configure(bg=UI_BG)
        self.transient(parent)
        width = 620 if self.failures else 520
        height = 480 if self.failures else 260
        self.geometry(f"{width}x{height}")
        self.minsize(width, height if self.failures else 240)
        try:
            self.update_idletasks()
            x = parent.winfo_rootx() + max(0, (parent.winfo_width() - width) // 2)
            y = parent.winfo_rooty() + max(0, (parent.winfo_height() - height) // 2)
            self.geometry(f"{width}x{height}+{x}+{y}")
        except Exception:
            pass

        outer = ttk.Frame(self, padding=14)
        outer.pack(fill="both", expand=True)
        header = ttk.Frame(outer, style="Header.TFrame", padding=(16, 12))
        header.pack(fill="x")
        ttk.Label(header, text=title, style="HeaderTitle.TLabel").pack(anchor="w")
        ttk.Label(header, text=summary, style="HeaderSub.TLabel").pack(
            anchor="w", pady=(3, 0)
        )

        if self.failures:
            fail_head = ttk.Frame(outer)
            fail_head.pack(fill="x", pady=(12, 4))
            ttk.Label(
                fail_head, text=f"失败列表（{len(self.failures)}）",
                style="Muted.TLabel",
            ).pack(side="left")
            self.copy_btn = ttk.Button(
                fail_head, text="复制失败列表", style="Link.TButton",
                command=self._copy_failures,
            )
            self.copy_btn.pack(side="right")
            self.copy_status_var = tk.StringVar(value="")
            ttk.Label(
                fail_head, textvariable=self.copy_status_var,
                style="Faint.TLabel",
            ).pack(side="right", padx=(0, 8))
            box = ttk.Frame(outer)
            box.pack(fill="both", expand=True)
            box.rowconfigure(0, weight=1)
            box.columnconfigure(0, weight=1)
            self.fail_text = tk.Text(
                box, height=9, wrap="word", relief="flat",
                bg=UI_SURFACE, fg="#334155",
                highlightthickness=1, highlightbackground=UI_BORDER,
                padx=8, pady=6, font=("Microsoft YaHei UI", 9),
            )
            self.fail_text.grid(row=0, column=0, sticky="nsew")
            ysb = ttk.Scrollbar(
                box, orient="vertical", command=self.fail_text.yview
            )
            ysb.grid(row=0, column=1, sticky="ns")
            self.fail_text.configure(yscrollcommand=ysb.set)
            self.fail_text.insert(
                "1.0", "\n".join(f"· {name}" for name in self.failures)
            )
            self.fail_text.configure(state="disabled")

        buttons = ttk.Frame(outer)
        buttons.pack(fill="x", pady=(12, 0))
        if saved_root is not None:
            ttk.Button(
                buttons, text="打开保存目录", command=self._open_dir,
            ).pack(side="left")
        ttk.Button(
            buttons, text="关闭", command=self.destroy,
        ).pack(side="right")
        if self.failures and self.failed_tasks:
            ttk.Button(
                buttons, text="重试失败项", style="Accent.TButton",
                command=self._retry,
            ).pack(side="right", padx=(0, 8))
        else:
            ttk.Button(
                buttons, text="好的", style="Accent.TButton",
                command=self.destroy,
            ).pack(side="right")

    def _copy_failures(self) -> None:
        try:
            text = "\n".join(self.failures)
            self.clipboard_clear()
            self.clipboard_append(text)
            self.copy_status_var.set(f"已复制 {len(self.failures)} 条")
            self.copy_btn.configure(text="已复制")
            self.after(1500, self._reset_copy_label)
        except Exception:
            pass

    def _reset_copy_label(self) -> None:
        try:
            if self.winfo_exists():
                self.copy_btn.configure(text="复制失败列表")
                self.copy_status_var.set("")
        except Exception:
            pass

    def _open_dir(self) -> None:
        if callable(self.on_open_dir):
            try:
                self.on_open_dir()
            except Exception:
                pass

    def _retry(self) -> None:
        tasks = list(self.failed_tasks)
        try:
            self.destroy()
        except Exception:
            pass
        if callable(self.on_retry):
            try:
                self.on_retry(tasks)
            except Exception:
                pass


class ShortcutHelpDialog(tk.Toplevel):
    """快捷键一览表。"""

    ROWS = (
        ("文件", "Ctrl+O", "添加 SWF / FLA"),
        ("文件", "Ctrl+F", "添加文件夹"),
        ("文件", "Delete", "从队列移除所选文件"),
        ("文件", "Ctrl+E", "导出当前帧"),
        ("文件", "Ctrl+Shift+F", "全局动画搜索"),
        ("预览", "Space", "播放 / 暂停"),
        ("预览", "← / →", "上一帧 / 下一帧"),
        ("预览", "↑ / ↓", "切换上一个 / 下一个动画"),
        ("预览", "滚轮 / 拖动", "缩放 / 平移画面"),
        ("预览", "Ctrl + 加号 / 减号", "放大 / 缩小"),
        ("预览", "Ctrl+0 / Ctrl+1", "适应窗口 / 实际尺寸"),
        ("预览", "双击预览区", "重置视图"),
        ("选帧", "F", "收藏 / 取消收藏当前帧"),
        ("选帧", "Ctrl+[ / Ctrl+]", "设置区段起点 / 终点"),
        ("选帧", "Esc", "清空动画筛选"),
        ("导出", "Ctrl+Shift+C", "复制当前帧到剪贴板"),
        ("导出", "Ctrl+Shift+P", "在 Photoshop 中打开当前帧"),
        ("导出", "Ctrl+Shift+T", "导出帧接触表"),
        ("导出", "Ctrl+Shift+L", "导出分层矢量（SVG / FLA）"),
        ("在线素材下载", "Enter", "下载当前所选（只有一条结果时自动选中）"),
        ("在线素材下载", "↑ / ↓（搜索框内）", "调出最近搜索"),
        ("在线素材下载", "Ctrl+F / F5", "聚焦搜索框 / 刷新素材列表"),
        ("在线素材下载", "Ctrl+A", "全选当前列表"),
        ("在线素材下载", "拖动列表项到主窗口", "下载所选并加入队列"),
        ("视图", "视图菜单", "窗口置顶 / 紧凑模式 / 运行日志"),
    )

    def __init__(self, app):
        super().__init__(app)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.title("快捷键一览")
        self.transient(app)
        self.geometry("680x560")
        self.minsize(560, 420)
        try:
            self.update_idletasks()
            x = app.winfo_rootx() + max(0, (app.winfo_width() - 680) // 2)
            y = app.winfo_rooty() + max(0, (app.winfo_height() - 560) // 2)
            self.geometry(f"+{max(0, x)}+{max(0, y)}")
        except Exception:
            pass
        self.bind("<Escape>", lambda _e: self.destroy())

        body = ttk.Frame(self, padding=14)
        body.pack(fill="both", expand=True)
        body.rowconfigure(0, weight=1)
        body.columnconfigure(0, weight=1)
        self.tree = ttk.Treeview(
            body, columns=("group", "keys", "desc"),
            show="headings", selectmode="browse",
        )
        for key, text, width in (
            ("group", "分类", 110), ("keys", "快捷键", 190), ("desc", "功能", 330),
        ):
            self.tree.heading(key, text=text)
            self.tree.column(key, width=width, anchor="w", stretch=(key == "desc"))
        self.tree.grid(row=0, column=0, sticky="nsew")
        ysb = ttk.Scrollbar(body, orient="vertical", command=self.tree.yview)
        ysb.grid(row=0, column=1, sticky="ns")
        self.tree.configure(yscrollcommand=ysb.set)
        for row in self.ROWS:
            self.tree.insert("", "end", values=row)

        buttons = ttk.Frame(body)
        buttons.grid(row=1, column=0, columnspan=2, sticky="ew", pady=(12, 0))
        ttk.Button(
            buttons, text="关闭", style="Accent.TButton", command=self.destroy,
        ).pack(side="right")


class PresetDialog(tk.Toplevel):
    """导出预设列表。"""

    def __init__(self, app):
        super().__init__(app)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.app = app
        self.title("导出预设")
        self.geometry("700x440")
        self.minsize(600, 340)
        self.transient(app)
        self.grab_set()

        body = ttk.Frame(self, padding=14)
        body.pack(fill="both", expand=True)
        body.rowconfigure(0, weight=1)
        body.columnconfigure(0, weight=1)
        self.tree = ttk.Treeview(
            body, columns=("name", "target", "crop", "filters"),
            show="headings", selectmode="browse",
        )
        for key, text, width in (
            ("name", "预设", 220),
            ("target", "最长边", 90),
            ("crop", "裁剪", 160),
            ("filters", "滤镜", 70),
        ):
            self.tree.heading(key, text=text)
            self.tree.column(key, width=width, anchor="w",
                             stretch=(key == "name"))
        self.tree.grid(row=0, column=0, sticky="nsew")
        ysb = ttk.Scrollbar(body, orient="vertical", command=self.tree.yview)
        ysb.grid(row=0, column=1, sticky="ns")
        self.tree.configure(yscrollcommand=ysb.set)
        self.tree.bind("<Double-1>", lambda _e: self._apply())

        buttons = ttk.Frame(self, padding=(14, 0, 14, 12))
        buttons.pack(fill="x")
        ttk.Button(buttons, text="关闭", command=self.destroy).pack(side="right")
        ttk.Button(buttons, text="应用", style="Accent.TButton", command=self._apply).pack(
            side="right", padx=6
        )
        ttk.Button(buttons, text="删除", command=self._delete).pack(
            side="left", padx=(0, 6)
        )
        ttk.Button(
            buttons, text="保存当前为预设…", command=self._save_current,
        ).pack(side="left")
        self.refresh()

    def refresh(self) -> None:
        self.tree.delete(*self.tree.get_children())
        for i, (name, preset) in enumerate(self.app.presets.items()):
            mode = str(preset.get("crop_mode", "raw"))
            self.tree.insert(
                "", "end", iid=str(i),
                values=(
                    name,
                    preset.get("target", ""),
                    CROP_MODE_LABELS.get(mode, mode),
                    "是" if preset.get("filters", True) else "否",
                ),
            )

    def _selected_name(self) -> str | None:
        selection = self.tree.selection()
        if not selection:
            return None
        values = self.tree.item(selection[0], "values")
        return str(values[0]) if values else None

    def _apply(self) -> None:
        name = self._selected_name()
        if name:
            self.app.apply_preset(name)
            self.destroy()

    def _delete(self) -> None:
        name = self._selected_name()
        if not name:
            return
        if not messagebox.askyesno("导出预设", f"删除预设「{name}」？", parent=self):
            return
        self.app.presets.pop(name, None)
        self.app._save_presets()
        self.refresh()

    def _save_current(self) -> None:
        self.app.save_current_preset()
        self.refresh()


class CacheDialog(tk.Toplevel):
    """查看并清理可再生的缓存目录。"""

    def __init__(self, app):
        super().__init__(app)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.app = app
        self.title("缓存管理")
        self.geometry("760x480")
        self.minsize(640, 360)
        self.transient(app)
        self.grab_set()
        app.cache_dialog = self
        cache = Path(app.cfg.get("cache_dir"))
        self.items = [
            (CACHE_AUTO_DIR_LABELS[name], cache / name) for name in CACHE_AUTO_DIRS
        ] + [
            ("搜索索引", cache / "search_index.json"),
        ]

        body = ttk.Frame(self, padding=14)
        body.pack(fill="both", expand=True)
        body.rowconfigure(2, weight=1)
        body.columnconfigure(0, weight=1)
        ttk.Label(
            body, text="以下缓存都可以安全清理，下次使用时会自动重建。",
            foreground="#666",
        ).grid(row=0, column=0, sticky="w", pady=(0, 6))
        self.summary_var = tk.StringVar(value="")
        ttk.Label(body, textvariable=self.summary_var).grid(
            row=1, column=0, sticky="w", pady=(0, 6),
        )
        self.tree = ttk.Treeview(
            body, columns=("name", "size", "path"),
            show="headings", selectmode="extended",
        )
        for key, text, width, anchor in (
            ("name", "类型", 180, "w"),
            ("size", "大小", 90, "e"),
            ("path", "路径", 420, "w"),
        ):
            self.tree.heading(key, text=text)
            self.tree.column(key, width=width, anchor=anchor,
                             stretch=(key == "path"))
        self.tree.grid(row=2, column=0, sticky="nsew")
        ysb = ttk.Scrollbar(body, orient="vertical", command=self.tree.yview)
        ysb.grid(row=2, column=1, sticky="ns")
        self.tree.configure(yscrollcommand=ysb.set)

        buttons = ttk.Frame(self, padding=(14, 0, 14, 12))
        buttons.pack(fill="x")
        ttk.Button(buttons, text="关闭", command=self.destroy).pack(side="right")
        ttk.Button(
            buttons, text="清理选中", style="Danger.TButton", command=self._clear_selected,
        ).pack(side="right", padx=6)
        ttk.Button(
            buttons, text="自动清理", command=self._auto_clean,
        ).pack(side="right")
        ttk.Button(buttons, text="刷新", command=self.refresh).pack(side="left")
        self.refresh()

    def destroy(self) -> None:
        try:
            if getattr(self.app, "cache_dialog", None) is self:
                self.app.cache_dialog = None
        finally:
            super().destroy()

    @staticmethod
    def _size(path: Path) -> int:
        if path.is_file():
            try:
                return path.stat().st_size
            except OSError:
                return 0
        total = 0
        try:
            for p in path.rglob("*"):
                if p.is_file():
                    try:
                        total += p.stat().st_size
                    except OSError:
                        pass
        except OSError:
            pass
        return total

    def refresh(self) -> None:
        self.tree.delete(*self.tree.get_children())
        total = 0
        for i, (name, path) in enumerate(self.items):
            size = self._size(path)
            total += size
            self.tree.insert(
                "", "end", iid=str(i),
                values=(name, human_size(size), path),
            )
        max_mb, max_days = self.app._cache_policy()
        try:
            policy = cleanup_cache(
                Path(self.app.cfg.get("cache_dir")), max_mb, max_days, dry_run=True,
            )
            reclaim = policy["removed_bytes"]
        except Exception:
            reclaim = 0
        limit_text = f"{max_mb} MB" if max_mb > 0 else "不限"
        age_text = f"{max_days} 天" if max_days > 0 else "不限"
        self.summary_var.set(
            f"当前缓存共 {human_size(total)}；按自动清理规则（上限 {limit_text}，"
            f"保留 {age_text}）现在可回收 {human_size(reclaim)}。"
        )

    def _auto_clean(self) -> None:
        if getattr(self.app, "busy", False):
            messagebox.showinfo("缓存管理", "请先停止当前任务，再自动清理缓存。", parent=self)
            return
        root = Path(self.app.cfg.get("cache_dir"))
        max_mb, max_days = self.app._cache_policy()

        def worker():
            try:
                stats = cleanup_cache(root, max_mb, max_days)
            except Exception as exc:
                self.app.post(("log", f"自动清理缓存失败：{exc}"))
                return
            self.app.post(("cache_cleaned", stats, False))

        threading.Thread(target=worker, daemon=True, name="cache-cleanup-manual").start()

    def _clear_selected(self) -> None:
        selected = [self.items[int(iid)] for iid in self.tree.selection()]
        if not selected:
            return
        names = "\n".join(name for name, _ in selected)
        if not messagebox.askyesno(
            "缓存管理",
            f"清理以下缓存？\n{names}\n\n下次使用时会自动重建。",
            parent=self,
        ):
            return
        for name, path in selected:
            try:
                if path.is_dir():
                    shutil.rmtree(path, ignore_errors=True)
                elif path.exists():
                    path.unlink()
                self.app.log(f"已清理缓存：{name} {path}")
            except Exception as exc:
                self.app.log(f"清理缓存失败：{path}：{exc}")
        self.refresh()


class SettingsDialog(tk.Toplevel):
    def __init__(self, app: App):
        super().__init__(app)
        apply_window_icon(self)
        self.configure(bg=UI_BG)
        self.app = app
        self.title("设置")
        self.resizable(False, False)
        self.transient(app)
        self.grab_set()

        self.ffdec_var = tk.StringVar(value=app.cfg.get("ffdec", "") or "")
        self.magick_var = tk.StringVar(value=app.cfg.get("magick", "") or "")
        self.ffmpeg_var = tk.StringVar(value=app.cfg.get("ffmpeg", "") or "")
        self.animate_var = tk.StringVar(value=app.cfg.get("animate", "") or "")
        self.output_var = tk.StringVar(value=app.out_dir_var.get())
        self.source_mode_var = tk.BooleanVar(value=bool(app.source_mode_var.get()))
        self.source_subdir_var = tk.StringVar(value=app.source_subdir_var.get())
        self.target_var = tk.StringVar(value=str(app.cfg.get("target_size", 4096)))
        self.crop_mode_var = tk.StringVar(value=app.crop_mode_var.get())
        self.name_template_var = tk.StringVar(
            value=str(app.cfg.get("export_name_template") or "")
        )
        self.cache_max_mb_var = tk.StringVar(
            value=str(app.cfg.get("cache_max_mb", CACHE_AUTO_MAX_MB))
        )
        self.cache_max_days_var = tk.StringVar(
            value=str(app.cfg.get("cache_max_age_days", CACHE_AUTO_MAX_AGE_DAYS))
        )

        body = ttk.Frame(self, padding=14)
        body.pack(fill="both", expand=True)
        body.columnconfigure(1, weight=1)

        ttk.Label(body, text="FFDec CLI：").grid(row=0, column=0, sticky="w", pady=4)
        ttk.Entry(body, textvariable=self.ffdec_var, width=62).grid(row=0, column=1, sticky="ew")
        ttk.Button(body, text="浏览", command=self._browse_ffdec).grid(row=0, column=2, padx=4)

        ttk.Label(body, text="ImageMagick：").grid(row=1, column=0, sticky="w", pady=4)
        ttk.Entry(body, textvariable=self.magick_var, width=62).grid(row=1, column=1, sticky="ew")
        ttk.Button(body, text="浏览", command=self._browse_magick).grid(row=1, column=2, padx=4)

        ttk.Label(body, text="FFmpeg（MOV 用）：").grid(row=2, column=0, sticky="w", pady=4)
        ttk.Entry(body, textvariable=self.ffmpeg_var, width=62).grid(row=2, column=1, sticky="ew")
        ttk.Button(body, text="浏览", command=self._browse_ffmpeg).grid(row=2, column=2, padx=4)

        ttk.Checkbutton(
            body, text="默认输出到资源所在文件夹", variable=self.source_mode_var,
        ).grid(row=3, column=1, sticky="w", pady=(6, 2))

        ttk.Label(body, text="子目录名：").grid(row=4, column=0, sticky="w", pady=4)
        ttk.Entry(body, textvariable=self.source_subdir_var, width=16).grid(
            row=4, column=1, sticky="w"
        )

        ttk.Label(body, text="自定义输出目录：").grid(row=5, column=0, sticky="w", pady=4)
        ttk.Entry(body, textvariable=self.output_var, width=62).grid(row=5, column=1, sticky="ew")
        ttk.Button(body, text="浏览", command=self._browse_output).grid(row=5, column=2, padx=4)

        ttk.Label(body, text="默认最长边：").grid(row=6, column=0, sticky="w", pady=4)
        ttk.Spinbox(body, from_=MIN_TARGET, to=MAX_TARGET, increment=128,
                    textvariable=self.target_var, width=12).grid(row=6, column=1, sticky="w")
        ttk.Label(body, text="默认裁剪：").grid(row=7, column=0, sticky="w", pady=4)
        ttk.Combobox(
            body, textvariable=self.crop_mode_var, width=18, state="readonly",
            values=tuple(CROP_MODE_LABELS.values()),
        ).grid(row=7, column=1, sticky="w", pady=4)

        ttk.Label(body, text="Animate（二进制 FLA）：").grid(row=8, column=0, sticky="w", pady=4)
        ttk.Entry(body, textvariable=self.animate_var, width=62).grid(row=8, column=1, sticky="ew")
        ttk.Button(body, text="浏览", command=self._browse_animate).grid(row=8, column=2, padx=4)

        ttk.Label(body, text="导出文件名模板：").grid(row=9, column=0, sticky="w", pady=4)
        ttk.Entry(body, textvariable=self.name_template_var, width=62).grid(
            row=9, column=1, sticky="ew"
        )
        ttk.Label(
            body,
            text="留空用默认规则；可用 {name} 动画名、{sprite} Sprite ID、{frame} 帧号、{size} 尺寸",
            foreground="#666",
        ).grid(row=10, column=1, columnspan=2, sticky="w")

        ttk.Label(body, text="缓存自动清理：").grid(row=11, column=0, sticky="w", pady=4)
        cache_row = ttk.Frame(body)
        cache_row.grid(row=11, column=1, columnspan=2, sticky="w")
        ttk.Label(cache_row, text="总量上限").pack(side="left")
        ttk.Spinbox(
            cache_row, from_=0, to=65536, increment=256, width=8,
            textvariable=self.cache_max_mb_var,
        ).pack(side="left", padx=(4, 2))
        ttk.Label(cache_row, text="MB，保留").pack(side="left")
        ttk.Spinbox(
            cache_row, from_=0, to=3650, increment=1, width=6,
            textvariable=self.cache_max_days_var,
        ).pack(side="left", padx=(4, 2))
        ttk.Label(cache_row, text="天（0 表示不限）").pack(side="left")

        buttons = ttk.Frame(body)
        buttons.grid(row=12, column=0, columnspan=3, sticky="ew", pady=(12, 0))
        ttk.Button(buttons, text="自动检测", command=self._auto_detect).pack(side="left")
        ttk.Button(buttons, text="测试", command=self._test).pack(side="left", padx=4)
        ttk.Button(buttons, text="取消", command=self.destroy).pack(side="right")
        ttk.Button(buttons, text="保存", style="Accent.TButton", command=self._save).pack(side="right", padx=4)

        self.result_var = tk.StringVar(value="")
        ttk.Label(body, textvariable=self.result_var, foreground="#666").grid(
            row=13, column=0, columnspan=3, sticky="w", pady=(8, 0)
        )

    def _browse_ffdec(self) -> None:
        path = filedialog.askopenfilename(
            title="选择 ffdec-cli.exe",
            filetypes=(("FFDec CLI", "ffdec-cli.exe"), ("可执行文件", "*.exe"), ("所有文件", "*.*")),
        )
        if path:
            self.ffdec_var.set(path)

    def _browse_magick(self) -> None:
        path = filedialog.askopenfilename(
            title="选择 magick.exe",
            filetypes=(("ImageMagick", "magick.exe"), ("可执行文件", "*.exe"), ("所有文件", "*.*")),
        )
        if path:
            self.magick_var.set(path)

    def _browse_ffmpeg(self) -> None:
        path = filedialog.askopenfilename(
            title="选择 ffmpeg.exe",
            filetypes=(("FFmpeg", "ffmpeg.exe"), ("可执行文件", "*.exe"), ("所有文件", "*.*")),
        )
        if path:
            self.ffmpeg_var.set(path)

    def _browse_animate(self) -> None:
        path = filedialog.askopenfilename(
            title="选择 Animate.exe",
            filetypes=(("Adobe Animate", "Animate.exe"), ("可执行文件", "*.exe"), ("所有文件", "*.*")),
        )
        if path:
            self.animate_var.set(path)

    def _browse_output(self) -> None:
        path = filedialog.askdirectory(title="选择默认输出目录")
        if path:
            self.output_var.set(path)

    def _auto_detect(self) -> None:
        ffdec = detect_ffdec()
        magick = detect_magick()
        ffmpeg = detect_ffmpeg()
        animate = detect_animate()
        if ffdec:
            self.ffdec_var.set(ffdec)
        if magick:
            self.magick_var.set(magick)
        if ffmpeg:
            self.ffmpeg_var.set(ffmpeg)
        if animate:
            self.animate_var.set(animate)
        self.result_var.set(
            f"检测到 FFDec：{ffdec or '未找到'}\n"
            f"ImageMagick：{magick or '未找到'}\n"
            f"FFmpeg：{ffmpeg or '未找到'}\n"
            f"Animate：{animate or '未找到'}"
        )

    def _test(self) -> None:
        ffdec = self.ffdec_var.get().strip()
        magick = self.magick_var.get().strip()
        ffmpeg = self.ffmpeg_var.get().strip()
        animate = self.animate_var.get().strip()
        messages = []
        if ffdec and Path(ffdec).is_file():
            code, out, err = Toolchain(self.app.cfg).run_capture([ffdec, "-help"], timeout=30)
            line = next((strip_ansi(x) for x in out.splitlines() if "JPEXS" in x), "")
            messages.append(line or f"FFDec 返回码 {code}")
        else:
            messages.append("FFDec 路径无效")
        if magick and Path(magick).is_file():
            code, out, err = Toolchain(self.app.cfg).run_capture([magick, "-version"], timeout=20)
            messages.append((out.splitlines() or err.splitlines() or ["ImageMagick 无输出"])[0])
        else:
            messages.append("ImageMagick 路径无效")
        if ffmpeg and Path(ffmpeg).is_file():
            code, out, err = Toolchain(self.app.cfg).run_capture(
                [ffmpeg, "-hide_banner", "-version"], timeout=20
            )
            messages.append((out.splitlines() or err.splitlines() or ["FFmpeg 无输出"])[0])
        else:
            messages.append("FFmpeg 路径无效")
        if animate and Path(animate).is_file():
            messages.append("Animate：已找到")
        else:
            messages.append("Animate 路径无效（仅二进制 FLA 需要）")
        self.result_var.set("\n".join(messages))

    def _save(self) -> None:
        ffdec = self.ffdec_var.get().strip()
        magick = self.magick_var.get().strip()
        ffmpeg = self.ffmpeg_var.get().strip()
        animate = self.animate_var.get().strip()
        output = self.output_var.get().strip()
        source_subdir = self.source_subdir_var.get().strip() or "导出"
        try:
            target = int(self.target_var.get())
            if target < MIN_TARGET or target > MAX_TARGET:
                raise ValueError
        except Exception:
            messagebox.showerror("设置", f"最长边需在 {MIN_TARGET}–{MAX_TARGET} 之间。", parent=self)
            return
        if ffdec and not Path(ffdec).is_file():
            messagebox.showerror("设置", "FFDec 路径无效。", parent=self)
            return
        if magick and not Path(magick).is_file():
            messagebox.showerror("设置", "ImageMagick 路径无效。", parent=self)
            return
        if ffmpeg and not Path(ffmpeg).is_file():
            messagebox.showerror("设置", "FFmpeg 路径无效。", parent=self)
            return
        if animate and not Path(animate).is_file():
            messagebox.showerror("设置", "Animate 路径无效。", parent=self)
            return
        if not output:
            messagebox.showerror("设置", "输出目录不能为空。", parent=self)
            return

        self.app.cfg.set("ffdec", ffdec)
        self.app.cfg.set("magick", magick)
        self.app.cfg.set("ffmpeg", ffmpeg)
        self.app.cfg.set("animate", animate)
        self.app.cfg.set("output_dir", output)
        self.app.cfg.set("output_mode", "source" if self.source_mode_var.get() else "custom")
        self.app.cfg.set("source_subdir", source_subdir)
        self.app.cfg.set("target_size", target)
        self.app.cfg.set(
            "crop_mode", CROP_MODE_VALUES.get(self.crop_mode_var.get(), "raw")
        )
        template = self.name_template_var.get().strip()
        if template:
            try:
                template.format(name="x", sprite=1, frame=1, size=1, file="x")
            except Exception:
                messagebox.showerror(
                    "设置",
                    "文件名模板无效：只能使用 {name} {sprite} {frame} {size} {file} 这些占位符。",
                    parent=self,
                )
                return
        self.app.cfg.set("export_name_template", template)
        try:
            cache_max_mb = int(self.cache_max_mb_var.get())
            cache_max_days = int(self.cache_max_days_var.get())
            if cache_max_mb < 0 or cache_max_days < 0:
                raise ValueError
        except Exception:
            messagebox.showerror(
                "设置", "缓存自动清理参数需为非负整数（0 表示不限）。", parent=self,
            )
            return
        self.app.cfg.set("cache_max_mb", cache_max_mb)
        self.app.cfg.set("cache_max_age_days", cache_max_days)
        self.app.cfg.save()

        self.app.tool = Toolchain(self.app.cfg)
        self.app.preview_manager.tool = self.app.tool
        self.app.exact_manager.tool = self.app.tool
        self.app.hd_manager.tool = self.app.tool
        self.app.out_dir_var.set(output)
        self.app.source_mode_var.set(bool(self.source_mode_var.get()))
        self.app.source_subdir_var.set(source_subdir)
        self.app._on_output_mode_change()
        if str(target) in ("2048", "4096", "6000", "8192"):
            self.app.size_var.set(str(target))
        else:
            self.app.size_var.set("自定义")
            self.app.custom_size_var.set(str(target))
        self.app.crop_mode_var.set(self.crop_mode_var.get())
        self.app._on_crop_mode_change()
        Path(output).mkdir(parents=True, exist_ok=True)
        self.app.log("设置已保存")
        self.app._probe_tools_async()
        self.destroy()


# ---------------------------------------------------------------------------
# 自测 / 冒烟
# ---------------------------------------------------------------------------

def run_selftest() -> int:
    path_arg = None
    if "--selftest" in sys.argv:
        index = sys.argv.index("--selftest")
        if index + 1 < len(sys.argv):
            path_arg = sys.argv[index + 1]
    swf = Path(path_arg) if path_arg else Path(r"D:/Picture/洛克王国/3313协律迪莫/3313-.swf")
    if not swf.is_file():
        print("找不到测试 SWF：", swf)
        return 2

    cfg = Config()
    tool = Toolchain(cfg)
    print("FFDec:", tool.ffdec or "未找到")
    print("ImageMagick:", tool.magick or "未找到")
    if not tool.ready:
        print("工具未配置完整")
        return 2

    work = Path(tempfile.mkdtemp(prefix="roco_selftest_"))
    svg_dir = work / "svg"
    print("解包到：", svg_dir)
    started = time.time()
    ok, msg = tool.export_svg(swf, svg_dir)
    if not ok:
        print("解包失败：", msg)
        return 1
    animations = SpriteAnimation.scan(svg_dir)
    frames = sum(len(a.frames) for a in animations)
    print(f"解包完成：{len(animations)} 动画 / {frames} 帧 / {time.time() - started:.1f}s")
    if not animations:
        return 1

    anim = next((a for a in animations if "attack" in a.label.lower()), None) or animations[0]
    frame = anim.frames[min(28, len(anim.frames) - 1)]
    native = tool.native_size(frame)
    preview = work / "preview.png"
    ok, msg = tool.render_preview(frame, preview)
    print("预览：", "OK" if ok else msg, "原生", native)
    if not ok:
        return 1

    out = work / "export_4096.png"
    started = time.time()
    ok, dims, msg = tool.render_export(frame, out, 4096, True)
    print(f"导出：{'OK' if ok else msg}  {dims[0]}×{dims[1]}  {time.time() - started:.1f}s  {out}")
    if not ok:
        return 1

    png = out.read_bytes()
    color_type = png[25] if len(png) > 25 else -1
    print("PNG color type:", color_type, "(6 = RGBA)")
    print("测试目录：", work)
    return 0


def run_smoke() -> int:
    app = App()
    app.after(2500, app.destroy)
    app.mainloop()
    print("smoke ok")
    return 0


def main() -> int:
    if "--selftest" in sys.argv:
        return run_selftest()
    if "--smoke" in sys.argv:
        return run_smoke()
    app = App()
    app.mainloop()
    return 0


if __name__ == "__main__":
    sys.exit(main())
