"""XFL/FLA source reader.

The FLA files exported by this tool (and by Adobe Animate's "uncompressed"
save mode) are XFL packages: a ZIP with DOMDocument.xml, LIBRARY/*.xml and
bitmap files.  This module turns a timeline into ordinary SVG frames so the
rest of RocoCoverTool (preview, PNG/MOV/PSD export, crop, contact sheet) can
work without Adobe Animate.

It is deliberately a renderer for the subset used by game sprite FLA files:
symbols, graphic/movieclip instances, shapes with solid/gradient/bitmap
fills, strokes, colour transforms, blend modes, simple masks, glow/blur and
bitmap instances.  Binary OLE FLA (the old "compressed FLA" format) is not an
XFL package and is reported with a clear message.
"""

from __future__ import annotations

import html
import os
import re
import zipfile
import xml.etree.ElementTree as ET
from dataclasses import dataclass
from pathlib import Path
from urllib.parse import quote

XFL_NS = "{http://ns.adobe.com/xfl/2008/}"
GRADIENT_HALF = 819.2  # FFDec/Flash gradient space, matches SVG output
# XFL shape edges and stroke weights are stored in twips; symbol matrices are
# in pixels.  Scaling the shape's own group keeps paths, gradients, bitmap
# fills and stroke weights consistent while leaving instance matrices alone.
SHAPE_SCALE = 0.05


class XflError(Exception):
    pass


class _Cancelled(Exception):
    pass


def _local(tag: str) -> str:
    return tag.rsplit("}", 1)[-1]


def _child(el, name: str):
    return el.find(XFL_NS + name) if el is not None else None


def _children(el, name: str):
    return el.findall(XFL_NS + name) if el is not None else []


def _attr(el, name: str, default=None):
    if el is None:
        return default
    value = el.get(name)
    return default if value is None else value


def _number(value, default: float = 0.0) -> float:
    try:
        if value is None or value == "":
            return default
        return float(value)
    except (TypeError, ValueError):
        return default


def _fmt(value: float) -> str:
    text = f"{float(value):.3f}".rstrip("0").rstrip(".")
    return text or "0"


def _safe_name(value: str, maxlen: int = 60) -> str:
    value = re.sub(r'[<>:"/\\|?*\x00-\x1f]', "_", value or "")
    value = value.strip(" .")
    if not value:
        value = "fla"
    return value[:maxlen]


def _norm_ref(value: str) -> str:
    return (value or "").replace("\\", "/").strip().lower()


def _png_size(data: bytes) -> tuple[int, int]:
    if len(data) >= 24 and data[:8] == b"\x89PNG\r\n\x1a\n":
        return int.from_bytes(data[16:20], "big"), int.from_bytes(data[20:24], "big")
    return 0, 0


# ---------------------------------------------------------------------------
# transforms and colours
# ---------------------------------------------------------------------------

@dataclass(frozen=True)
class Matrix:
    a: float = 1.0
    b: float = 0.0
    c: float = 0.0
    d: float = 1.0
    tx: float = 0.0
    ty: float = 0.0

    @property
    def is_identity(self) -> bool:
        return (self.a, self.b, self.c, self.d, self.tx, self.ty) == (1.0, 0.0, 0.0, 1.0, 0.0, 0.0)

    @classmethod
    def from_el(cls, parent) -> "Matrix":
        if parent is None:
            return cls()
        matrix_el = _child(parent, "matrix")
        if matrix_el is None:
            return cls()
        raw = _child(matrix_el, "Matrix")
        if raw is None:
            raw = matrix_el
        return cls(
            _number(_attr(raw, "a"), 1.0),
            _number(_attr(raw, "b"), 0.0),
            _number(_attr(raw, "c"), 0.0),
            _number(_attr(raw, "d"), 1.0),
            _number(_attr(raw, "tx"), 0.0),
            _number(_attr(raw, "ty"), 0.0),
        )

    def compose(self, child: "Matrix") -> "Matrix":
        """Return parent * child (child is applied first)."""
        return Matrix(
            self.a * child.a + self.c * child.b,
            self.b * child.a + self.d * child.b,
            self.a * child.c + self.c * child.d,
            self.b * child.c + self.d * child.d,
            self.a * child.tx + self.c * child.ty + self.tx,
            self.b * child.tx + self.d * child.ty + self.ty,
        )

    def apply(self, x: float, y: float) -> tuple[float, float]:
        return (self.a * x + self.c * y + self.tx,
                self.b * x + self.d * y + self.ty)

    def svg(self) -> str:
        return "matrix(%s,%s,%s,%s,%s,%s)" % tuple(
            _fmt(v) for v in (self.a, self.b, self.c, self.d, self.tx, self.ty)
        )


@dataclass(frozen=True)
class ColorXform:
    rm: float = 1.0
    gm: float = 1.0
    bm: float = 1.0
    ro: float = 0.0
    go: float = 0.0
    bo: float = 0.0
    am: float = 1.0
    ao: float = 0.0

    @property
    def identity_rgb(self) -> bool:
        return (self.rm, self.gm, self.bm, self.ro, self.go, self.bo) == (1.0, 1.0, 1.0, 0.0, 0.0, 0.0)

    @property
    def identity(self) -> bool:
        return self.identity_rgb and (self.am, self.ao) == (1.0, 0.0)

    @classmethod
    def from_el(cls, parent) -> "ColorXform":
        color = _child(parent, "color")
        if color is None:
            return cls()
        raw = _child(color, "Color")
        if raw is None:
            raw = color
        return cls(
            _number(_attr(raw, "redMultiplier"), 1.0),
            _number(_attr(raw, "greenMultiplier"), 1.0),
            _number(_attr(raw, "blueMultiplier"), 1.0),
            _number(_attr(raw, "redOffset"), 0.0),
            _number(_attr(raw, "greenOffset"), 0.0),
            _number(_attr(raw, "blueOffset"), 0.0),
            _number(_attr(raw, "alphaMultiplier"), 1.0),
            _number(_attr(raw, "alphaOffset"), 0.0),
        )

    def compose(self, child: "ColorXform") -> "ColorXform":
        """Return self after child (child is applied first)."""
        return ColorXform(
            self.rm * child.rm, self.gm * child.gm, self.bm * child.bm,
            self.ro * child.rm + child.ro,
            self.go * child.gm + child.go,
            self.bo * child.bm + child.bo,
            self.am * child.am,
            self.ao * child.am + child.ao,
        )

    def alpha(self, parent_alpha: float) -> float:
        return max(0.0, min(1.0, parent_alpha * self.am + self.ao / 255.0))

    def filter_values(self) -> str:
        # Alpha is handled with opacity so that nested groups compose without
        # relying on filter colour-matrix offsets for transparency.
        return (
            f"{_fmt(self.rm)} 0 0 0 {_fmt(self.ro / 255.0)} "
            f"0 {_fmt(self.gm)} 0 0 {_fmt(self.go / 255.0)} "
            f"0 0 {_fmt(self.bm)} 0 {_fmt(self.bo / 255.0)} "
            "0 0 0 1 0"
        )


# ---------------------------------------------------------------------------
# shape geometry
# ---------------------------------------------------------------------------

_TOKEN_RE = re.compile(r"[!|\[\]]|[+-]?(?:\d+(?:\.\d*)?|\.\d+)(?:[eE][+-]?\d+)?")


class SubPath:
    __slots__ = ("start", "segs")

    def __init__(self, start: tuple[float, float], segs: list[tuple[str, tuple[float, ...]]] | None = None):
        self.start = start
        self.segs = segs or []

    @property
    def end(self) -> tuple[float, float]:
        if not self.segs:
            return self.start
        pts = self.segs[-1][1]
        return pts[-2], pts[-1]

    def points(self) -> list[tuple[float, float]]:
        out = [self.start]
        for _cmd, pts in self.segs:
            if len(pts) >= 2:
                out.append((pts[-2], pts[-1]))
            if len(pts) >= 4:
                out.append((pts[0], pts[1]))
            if len(pts) >= 6:
                out.append((pts[2], pts[3]))
        return out

    def reversed(self) -> "SubPath":
        segs: list[tuple[str, tuple[float, ...]]] = []
        prev = self.start
        for cmd, pts in self.segs:
            if cmd == "L":
                segs.append(("L", (prev[0], prev[1])))
            elif cmd == "Q":
                segs.append(("Q", (pts[0], pts[1], prev[0], prev[1])))
            else:
                segs.append(("C", (pts[2], pts[3], pts[0], pts[1], prev[0], prev[1])))
            prev = (pts[-2], pts[-1])
        segs.reverse()
        return SubPath(self.end, segs)

    def d(self, close: bool = False) -> str:
        out = [f"M{_fmt(self.start[0])} {_fmt(self.start[1])}"]
        for cmd, pts in self.segs:
            if cmd == "L":
                out.append(f"L{_fmt(pts[0])} {_fmt(pts[1])}")
            elif cmd == "Q":
                out.append(f"Q{_fmt(pts[0])} {_fmt(pts[1])} {_fmt(pts[2])} {_fmt(pts[3])}")
            else:
                out.append("C" + " ".join(_fmt(v) for v in pts))
        if close:
            out.append("Z")
        return " ".join(out)


def _parse_edge_path(text: str) -> list[SubPath]:
    tokens = _TOKEN_RE.findall(text or "")
    paths: list[SubPath] = []
    current: SubPath | None = None
    i = 0
    while i < len(tokens):
        token = tokens[i]
        if token == "!":
            if current is not None and current.segs:
                paths.append(current)
            i += 1
            if i + 1 < len(tokens):
                try:
                    start = (float(tokens[i]), float(tokens[i + 1]))
                    i += 2
                except ValueError:
                    start = (0.0, 0.0)
                current = SubPath(start)
                continue
            break
        if current is None:
            i += 1
            continue
        try:
            if token == "|":
                if i + 2 < len(tokens):
                    current.segs.append(("L", (float(tokens[i + 1]), float(tokens[i + 2]))))
                    i += 3
                else:
                    break
            elif token == "[":
                if i + 4 < len(tokens):
                    current.segs.append(("Q", tuple(float(v) for v in tokens[i + 1:i + 5])))
                    i += 5
                else:
                    break
            elif token == "]":
                if i + 6 < len(tokens):
                    current.segs.append(("C", tuple(float(v) for v in tokens[i + 1:i + 7])))
                    i += 7
                else:
                    break
            else:
                i += 1
        except ValueError:
            i += 1
    if current is not None and current.segs:
        paths.append(current)
    return paths


def _key(point: tuple[float, float]) -> tuple[float, float]:
    return (round(point[0], 2), round(point[1], 2))


def _chain(subpaths: list[SubPath]) -> list[SubPath]:
    remaining = list(subpaths)
    chains: list[SubPath] = []
    while remaining:
        chain = remaining.pop(0)
        while True:
            end_key = _key(chain.end)
            found = None
            if end_key == _key(chain.start) and chain.segs:
                break
            for i, candidate in enumerate(remaining):
                if _key(candidate.start) == end_key:
                    found = i
                    break
            if found is None:
                break
            nxt = remaining.pop(found)
            chain.segs.extend(nxt.segs)
        chains.append(chain)
    return chains


@dataclass
class ShapeArt:
    uid: int
    defs: list[str]
    fills: list[tuple[str, str, float]]
    strokes: list[tuple[str, float, float, str, float]]
    points: list[tuple[float, float]]
    all_paths: list[str]


class ShapeRenderer:
    def __init__(self, doc: "XflDocument", asset_prefix: str):
        self.doc = doc
        self.asset_prefix = asset_prefix
        self.cache: dict[int, ShapeArt] = {}
        self.next_uid = 1

    def art(self, shape_el) -> ShapeArt:
        key = id(shape_el)
        cached = self.cache.get(key)
        if cached is not None:
            return cached
        art = self._build(shape_el, self.next_uid)
        self.next_uid += 1
        self.cache[key] = art
        return art

    def _paint(self, parent, uid: int, index: int,
               defs: list[str]) -> tuple[str, float] | None:
        if parent is None:
            return None
        fill = _child(parent, "fill")
        container = fill if fill is not None else parent

        solid = _child(container, "SolidColor")
        if solid is not None:
            color = _attr(solid, "color", "#000000")
            alpha = _number(_attr(solid, "alpha"), 1.0)
            return color, alpha

        linear = _child(container, "LinearGradient")
        if linear is not None:
            gid = f"xg{uid}_{index}"
            matrix = Matrix.from_el(linear)
            stops = []
            for entry in _children(linear, "GradientEntry"):
                color = _attr(entry, "color", "#000000")
                alpha = _number(_attr(entry, "alpha"), 1.0)
                ratio = max(0.0, min(1.0, _number(_attr(entry, "ratio"), 0.0)))
                stop = f'<stop offset="{_fmt(ratio)}" stop-color="{color}"'
                if alpha < 0.999:
                    stop += f' stop-opacity="{_fmt(alpha)}"'
                stops.append(stop + "/>")
            defs.append(
                f'<linearGradient id="{gid}" gradientUnits="userSpaceOnUse" '
                f'x1="{-GRADIENT_HALF}" y1="0" x2="{GRADIENT_HALF}" y2="0" '
                f'gradientTransform="{matrix.svg()}" spreadMethod="pad">'
                + "".join(stops) + "</linearGradient>"
            )
            return f"url(#{gid})", 1.0

        radial = _child(container, "RadialGradient")
        if radial is not None:
            gid = f"xg{uid}_{index}"
            matrix = Matrix.from_el(radial)
            stops = []
            for entry in _children(radial, "GradientEntry"):
                color = _attr(entry, "color", "#000000")
                alpha = _number(_attr(entry, "alpha"), 1.0)
                ratio = max(0.0, min(1.0, _number(_attr(entry, "ratio"), 0.0)))
                stop = f'<stop offset="{_fmt(ratio)}" stop-color="{color}"'
                if alpha < 0.999:
                    stop += f' stop-opacity="{_fmt(alpha)}"'
                stops.append(stop + "/>")
            focal = _number(_attr(radial, "focalPointRatio"), 0.0)
            fx = max(-1.0, min(1.0, focal)) * GRADIENT_HALF
            defs.append(
                f'<radialGradient id="{gid}" gradientUnits="userSpaceOnUse" '
                f'cx="0" cy="0" r="{GRADIENT_HALF}" fx="{_fmt(fx)}" fy="0" '
                f'gradientTransform="{matrix.svg()}" spreadMethod="pad">'
                + "".join(stops) + "</radialGradient>"
            )
            return f"url(#{gid})", 1.0

        bitmap = _child(container, "BitmapFill")
        if bitmap is not None:
            name = _attr(bitmap, "bitmapPath", "")
            info = self.doc.bitmap(name)
            if info is None:
                return None
            gid = f"xp{uid}_{index}"
            matrix = Matrix.from_el(bitmap)
            w = max(1, info.width)
            h = max(1, info.height)
            href = self.asset_prefix + "/" + quote(info.filename)
            defs.append(
                f'<pattern id="{gid}" patternUnits="userSpaceOnUse" '
                f'width="{w}" height="{h}" patternTransform="{matrix.svg()}">'
                f'<image x="0" y="0" width="{w}" height="{h}" '
                f'preserveAspectRatio="none" xlink:href="{href}"/>'
                "</pattern>"
            )
            return f"url(#{gid})", 1.0
        return None

    def _build(self, shape_el, uid: int) -> ShapeArt:
        defs: list[str] = []
        fill_paints: dict[int, tuple[str, float]] = {}
        stroke_paints: dict[int, tuple[str, float, float]] = {}

        fills_el = _child(shape_el, "fills")
        for style in _children(fills_el, "FillStyle"):
            try:
                idx = int(_attr(style, "index", "0"))
            except ValueError:
                continue
            paint = self._paint(style, uid, idx, defs)
            if paint:
                fill_paints[idx] = paint

        strokes_el = _child(shape_el, "strokes")
        for style in _children(strokes_el, "StrokeStyle"):
            try:
                idx = int(_attr(style, "index", "0"))
            except ValueError:
                continue
            stroke = _child(style, "SolidStroke")
            if stroke is None:
                stroke = _child(style, "Stroke")
            if stroke is None:
                continue
            weight = _number(_attr(stroke, "weight"), 1.0)
            paint = self._paint(stroke, uid, idx, defs)
            if paint:
                stroke_paints[idx] = (paint[0], paint[1], weight)

        edge_records: list[tuple[int, int, int, list[SubPath]]] = []
        all_paths: list[str] = []
        points: list[tuple[float, float]] = []
        for edge in _children(_child(shape_el, "edges"), "Edge"):
            try:
                f0 = int(_attr(edge, "fillStyle0", "0"))
                f1 = int(_attr(edge, "fillStyle1", "0"))
                s = int(_attr(edge, "strokeStyle", "0"))
            except ValueError:
                continue
            subs = _parse_edge_path(_attr(edge, "edges", ""))
            if not subs:
                continue
            edge_records.append((f0, f1, s, subs))
            all_paths.extend(sub.d(close=True) for sub in subs)
            for sub in subs:
                points.extend(sub.points())

        fills: list[tuple[str, str, float]] = []
        for style, (paint, opacity) in fill_paints.items():
            oriented: list[SubPath] = []
            for f0, f1, _s, subs in edge_records:
                for sub in subs:
                    if f0 == style and f1 != style:
                        oriented.append(sub)
                    elif f1 == style and f0 != style:
                        oriented.append(sub.reversed())
                    elif f0 == style and f1 == style:
                        oriented.append(sub)
            if not oriented:
                continue
            chains = _chain(oriented)
            d = " ".join(chain.d(close=True) for chain in chains)
            fills.append((paint, d, opacity))

        stroke_groups: dict[int, list[SubPath]] = {}
        for f0, f1, style, subs in edge_records:
            if style in stroke_paints:
                stroke_groups.setdefault(style, []).extend(subs)
        strokes: list[tuple[str, float, float, str, float]] = []
        for style, subs in stroke_groups.items():
            paint, opacity, weight = stroke_paints[style]
            if weight <= 0:
                continue
            d = " ".join(sub.d(close=(_key(sub.start) == _key(sub.end))) for sub in subs)
            strokes.append((paint, opacity, weight, d, 0.0))

        return ShapeArt(uid, defs, fills, strokes, points, all_paths)


# ---------------------------------------------------------------------------
# library / timeline model
# ---------------------------------------------------------------------------

@dataclass
class BitmapInfo:
    name: str
    filename: str
    width: int
    height: int
    zip_name: str


@dataclass
class XflFrame:
    index: int
    duration: int
    tween_type: str | None
    elements: list
    el: object


@dataclass
class XflLayer:
    index: int
    name: str
    layer_type: str | None
    parent_index: int | None
    frames: list[XflFrame]

    def at(self, index: int) -> tuple[XflFrame | None, XflFrame | None, float]:
        if not self.frames:
            return None, None, 0.0
        start = None
        next_frame = None
        for i, frame in enumerate(self.frames):
            if frame.index <= index:
                start = frame
                next_frame = self.frames[i + 1] if i + 1 < len(self.frames) else None
            else:
                break
        if start is None:
            return None, None, 0.0
        if next_frame is not None and next_frame.index > start.index:
            t = (index - start.index) / float(next_frame.index - start.index)
            t = max(0.0, min(1.0, t))
        else:
            t = 0.0
        return start, next_frame, t

    def run_start(self, index: int, item_name: str) -> int:
        """First keyframe of the current consecutive run of a symbol instance.

        Flash continues a graphic symbol's own timeline while the same symbol
        stays on consecutive parent frames.  FFDec writes a fresh instance on
        every keyframe, so using that keyframe as the start would reset the
        nested animation each frame.
        """
        pos = None
        for i, frame in enumerate(self.frames):
            if frame.index <= index:
                pos = i
            else:
                break
        if pos is None:
            return index
        while pos > 0:
            prev = self.frames[pos - 1]
            if any(_attr(el, "libraryItemName", "") == item_name
                   for el in prev.elements):
                pos -= 1
            else:
                break
        return self.frames[pos].index


@dataclass
class XflTimeline:
    name: str
    layers: list[XflLayer]
    total_frames: int


@dataclass
class XflSymbol:
    name: str
    linkage: str
    item_id: str
    symbol_type: str
    timeline: XflTimeline


@dataclass
class XflAnimation:
    id: int
    label: str
    timeline: XflTimeline
    is_main: bool = False
    priority: int = 0


@dataclass
class ElemState:
    el: object
    matrix: Matrix
    color: ColorXform
    first_frame: int
    loop: str
    keyframe: int


class XflDocument:
    def __init__(self, path: Path):
        self.path = Path(path)
        self.zip: zipfile.ZipFile | None = None
        self.root_dir: Path | None = None
        self.width = 960.0
        self.height = 560.0
        self.frame_rate = 24.0
        self.background = "#ffffff"
        self.bitmaps: dict[str, BitmapInfo] = {}
        self.symbols: list[XflSymbol] = []
        self.symbol_by_name: dict[str, XflSymbol] = {}
        self.main_timelines: list[tuple[str, XflTimeline]] = []

        if self.path.is_dir():
            if not (self.path / "DOMDocument.xml").is_file():
                raise XflError("这个文件夹里没有 DOMDocument.xml，不是 XFL 目录。")
            self.root_dir = self.path
        elif self.path.is_file():
            try:
                with open(self.path, "rb") as handle:
                    header = handle.read(8)
            except OSError as exc:
                raise XflError(f"无法读取文件：{exc}") from exc
            if header.startswith(bytes.fromhex("d0cf11e0a1b11ae1")):
                raise XflError(
                    "这是旧版二进制 FLA（OLE 复合文档）。"
                    "工具会用 Animate 导出它的实际帧；如果 Animate 不可用，"
                    "请先用 Animate 另存为未压缩 XFL。"
                )
            if not zipfile.is_zipfile(self.path):
                raise XflError("不是有效的 XFL/ZIP FLA 文件。")
            self.zip = zipfile.ZipFile(self.path)
        else:
            raise XflError(f"文件不存在：{self.path}")
        try:
            self._parse_document()
        except Exception:
            self.close()
            raise

    def close(self) -> None:
        if self.zip is not None:
            try:
                self.zip.close()
            except Exception:
                pass
            self.zip = None

    def _names(self) -> list[str]:
        if self.root_dir is not None:
            return [
                p.relative_to(self.root_dir).as_posix()
                for p in self.root_dir.rglob("*") if p.is_file()
            ]
        if self.zip is None:
            raise XflError("FLA 已关闭")
        return self.zip.namelist()

    def _member(self, name: str) -> bytes:
        if self.root_dir is not None:
            path = self.root_dir / name
            if not path.is_file():
                raise KeyError(name)
            return path.read_bytes()
        if self.zip is None:
            raise XflError("FLA 已关闭")
        return self.zip.read(name)

    def _parse_document(self) -> None:
        try:
            raw = self._member("DOMDocument.xml")
        except KeyError as exc:
            raise XflError("FLA 里没有 DOMDocument.xml，可能不是 XFL 格式。") from exc
        try:
            root = ET.fromstring(raw)
        except ET.ParseError as exc:
            raise XflError(f"DOMDocument.xml 解析失败：{exc}") from exc

        self.width = _number(_attr(root, "width"), 960.0)
        self.height = _number(_attr(root, "height"), 560.0)
        self.frame_rate = _number(_attr(root, "frameRate"), 24.0) or 24.0
        self.background = _attr(root, "backgroundColor", "#ffffff")

        media = _child(root, "media")
        for item in _children(media, "DOMBitmapItem"):
            name = _attr(item, "name", "")
            if not name:
                continue
            href = _attr(item, "href", name)
            zip_name = "LIBRARY/" + href.lstrip("/").replace("\\", "/")
            names = set(self._names())
            if zip_name not in names:
                alt = "LIBRARY/" + name.lstrip("/").replace("\\", "/")
                if alt in names:
                    zip_name = alt
                else:
                    matches = [n for n in names if n.lower().endswith("/" + name.lower())]
                    if matches:
                        zip_name = matches[0]
            width = int(_number(_attr(item, "frameRight"), 0))
            height = int(_number(_attr(item, "frameBottom"), 0))
            if (width <= 0 or height <= 0) and zip_name in names:
                try:
                    w, h = _png_size(self._member(zip_name))
                    width, height = width or w, height or h
                except Exception:
                    pass
            info = BitmapInfo(name, Path(name).name or Path(zip_name).name,
                              max(1, width), max(1, height), zip_name)
            self.bitmaps[_norm_ref(name)] = info
            self.bitmaps[_norm_ref(info.filename)] = info

        # Library symbols.  Some exporters put folders around them, so accept
        # every DOMSymbolItem below LIBRARY/.
        for name in self._names():
            if not (name.startswith("LIBRARY/") and name.lower().endswith(".xml")):
                continue
            try:
                sym_root = ET.fromstring(self._member(name))
            except Exception:
                continue
            if _local(sym_root.tag) != "DOMSymbolItem":
                continue
            sym = self._parse_symbol(sym_root)
            if sym is None:
                continue
            self.symbols.append(sym)
            for key in (sym.name, Path(sym.name).name, sym.item_id):
                if key:
                    self.symbol_by_name.setdefault(_norm_ref(key), sym)

        scenes = _child(root, "scenes")
        if scenes is not None:
            for i, scene in enumerate(_children(scenes, "DOMScene")):
                timeline_el = _child(scene, "timeline")
                if timeline_el is None:
                    continue
                tl_el = _child(timeline_el, "DOMTimeline")
                if tl_el is None:
                    tl_el = timeline_el
                timeline = self._parse_timeline(tl_el)
                if timeline.total_frames > 0:
                    self.main_timelines.append((_attr(scene, "name", f"场景 {i + 1}") or f"场景 {i + 1}", timeline))

        if not self.main_timelines:
            timelines = _child(root, "timelines")
            direct = _children(timelines, "DOMTimeline")
            if not direct:
                direct = _children(root, "DOMTimeline")
            for i, tl_el in enumerate(direct):
                timeline = self._parse_timeline(tl_el)
                if timeline.total_frames > 0:
                    self.main_timelines.append((_attr(tl_el, "name", f"场景 {i + 1}") or f"场景 {i + 1}", timeline))

        if not self.main_timelines:
            raise XflError("FLA 里没有可用的主时间轴。")

    def _parse_symbol(self, root) -> XflSymbol | None:
        name = _attr(root, "name", "")
        timeline_el = _child(root, "timeline")
        if timeline_el is None:
            return None
        tl_el = _child(timeline_el, "DOMTimeline")
        if tl_el is None:
            tl_el = timeline_el
        timeline = self._parse_timeline(tl_el)
        if timeline.total_frames <= 0:
            return None
        return XflSymbol(
            name=name,
            linkage=_attr(root, "linkageClassName", "") or "",
            item_id=_attr(root, "itemID", "") or "",
            symbol_type=_attr(root, "symbolType", "") or "",
            timeline=timeline,
        )

    def _parse_timeline(self, el) -> XflTimeline:
        name = _attr(el, "name", "") or ""
        layers: list[XflLayer] = []
        layers_el = _child(el, "layers")
        for i, layer_el in enumerate(_children(layers_el, "DOMLayer")):
            frames: list[XflFrame] = []
            frames_el = _child(layer_el, "frames")
            frame_els = _children(frames_el, "DOMFrame")
            for j, frame_el in enumerate(frame_els):
                try:
                    index = int(_attr(frame_el, "index", str(j)))
                except ValueError:
                    index = j
                elements = []
                elements_el = _child(frame_el, "elements")
                if elements_el is not None:
                    elements = list(elements_el)
                frames.append(XflFrame(
                    index=index,
                    duration=0,
                    tween_type=_attr(frame_el, "tweenType"),
                    elements=elements,
                    el=frame_el,
                ))
            frames.sort(key=lambda f: f.index)
            for k, frame in enumerate(frames):
                if k + 1 < len(frames):
                    frame.duration = max(1, frames[k + 1].index - frame.index)
                else:
                    try:
                        explicit = int(_attr(frame.el, "duration", "1"))
                    except ValueError:
                        explicit = 1
                    frame.duration = max(1, explicit)
            parent = _attr(layer_el, "parentLayerIndex")
            try:
                parent_index = int(parent) if parent not in (None, "") else None
            except ValueError:
                parent_index = None
            layers.append(XflLayer(
                index=i,
                name=_attr(layer_el, "name", f"Layer {i + 1}") or f"Layer {i + 1}",
                layer_type=_attr(layer_el, "layerType"),
                parent_index=parent_index,
                frames=frames,
            ))
        total = 0
        for layer in layers:
            if layer.frames:
                last = layer.frames[-1]
                total = max(total, last.index + last.duration)
        return XflTimeline(name=name, layers=layers, total_frames=total)

    def bitmap(self, name: str) -> BitmapInfo | None:
        if not name:
            return None
        info = self.bitmaps.get(_norm_ref(name))
        if info is None:
            info = self.bitmaps.get(_norm_ref(Path(name).name))
        return info

    def symbol(self, name: str) -> XflSymbol | None:
        if not name:
            return None
        sym = self.symbol_by_name.get(_norm_ref(name))
        if sym is None:
            sym = self.symbol_by_name.get(_norm_ref(Path(name).name))
        return sym

    def extract_assets(self, asset_dir: Path) -> dict[str, str]:
        """Extract library bitmaps and return name -> filename mapping."""
        asset_dir = Path(asset_dir)
        asset_dir.mkdir(parents=True, exist_ok=True)
        mapping: dict[str, str] = {}
        used: set[str] = set()
        for info in {id(v): v for v in self.bitmaps.values()}.values():
            filename = info.filename
            stem, dot, ext = filename.rpartition(".")
            if not dot:
                stem, ext = filename, ""
            n = 2
            while filename.lower() in used:
                filename = f"{stem}_{n}.{ext}" if ext else f"{stem}_{n}"
                n += 1
            used.add(filename.lower())
            target = asset_dir / filename
            try:
                target.write_bytes(self._member(info.zip_name))
            except Exception:
                continue
            info.filename = filename
            mapping[info.name] = filename
        return mapping

    def animations(self) -> list[XflAnimation]:
        result: list[XflAnimation] = []
        used_ids: set[int] = set()
        stem = self.path.stem
        for i, (name, timeline) in enumerate(self.main_timelines):
            aid = 0 if i == 0 else 1000 + i
            while aid in used_ids:
                aid += 1
            used_ids.add(aid)
            label = name or "主时间轴"
            if name.strip().lower() in ("", "场景 1", "scene 1"):
                if stem:
                    label = stem if len(self.main_timelines) == 1 else f"{stem} / {label}"
            result.append(XflAnimation(
                id=aid,
                label=label,
                timeline=timeline,
                is_main=True,
                priority=-1,
            ))

        direct_refs: set[str] = set()
        for _name, timeline in self.main_timelines:
            for layer in timeline.layers:
                for frame in layer.frames:
                    self._collect_refs(frame.elements, direct_refs)

        candidates: list[XflSymbol] = []
        seen: set[int] = set()
        for sym in self.symbols:
            if id(sym) in seen:
                continue
            wanted = bool(sym.linkage) or _norm_ref(sym.name) in direct_refs
            if not wanted:
                continue
            if sym.timeline.total_frames <= 1 and not sym.linkage:
                continue
            seen.add(id(sym))
            candidates.append(sym)

        # Some FLA files are just a library dump with a one-frame main
        # timeline.  In that case expose useful multi-frame symbols too.
        if not candidates:
            for sym in self.symbols:
                if sym.timeline.total_frames > 1:
                    candidates.append(sym)
                if len(candidates) >= 80:
                    break

        for sym in candidates:
            match = re.search(r"Symbol\s+(\d+)", sym.name, re.I)
            aid = int(match.group(1)) if match else 900000 + len(result)
            while aid in used_ids:
                aid += 1
            used_ids.add(aid)
            result.append(XflAnimation(
                id=aid,
                label=sym.linkage or sym.name or f"Symbol {aid}",
                timeline=sym.timeline,
                is_main=False,
                priority=0,
            ))
        return result

    @staticmethod
    def _collect_refs(elements, out: set[str]) -> None:
        for el in elements or []:
            tag = _local(el.tag)
            if tag == "DOMSymbolInstance":
                name = _attr(el, "libraryItemName", "")
                if name:
                    out.add(_norm_ref(name))
            elif tag == "DOMGroup":
                XflDocument._collect_refs(list(el), out)


def read_fla_meta(path: Path) -> tuple[float, int, int]:
    """Read frame rate and stage size without doing a full parse."""
    p = Path(path)
    try:
        if p.is_dir():
            root = ET.fromstring((p / "DOMDocument.xml").read_bytes())
        else:
            with open(p, "rb") as handle:
                header = handle.read(8)
            if not zipfile.is_zipfile(p):
                return 24.0, 960, 560
            with zipfile.ZipFile(p) as zf:
                root = ET.fromstring(zf.read("DOMDocument.xml"))
        return (
            _number(_attr(root, "frameRate"), 24.0) or 24.0,
            int(_number(_attr(root, "width"), 960.0)),
            int(_number(_attr(root, "height"), 560.0)),
        )
    except Exception:
        return 24.0, 960, 560


# ---------------------------------------------------------------------------
# frame renderer
# ---------------------------------------------------------------------------

class Defs:
    def __init__(self):
        self.items: list[str] = []
        self._ids: set[str] = set()
        self._counter = 0
        self._art_seen: set[int] = set()

    def add_art(self, art: ShapeArt) -> None:
        if art.uid in self._art_seen:
            return
        self._art_seen.add(art.uid)
        for item in art.defs:
            m = re.match(r"<(\w+)[^>]*\bid=\"([^\"]+)\"", item)
            key = m.group(2) if m else f"art{art.uid}_{len(self.items)}"
            if key not in self._ids:
                self._ids.add(key)
                self.items.append(item)

    def add(self, markup: str, key: str | None = None) -> str:
        if key is not None and key in self._ids:
            return key
        self._counter += 1
        ident = f"x{self._counter}"
        while ident in self._ids:
            self._counter += 1
            ident = f"x{self._counter}"
        self._ids.add(ident)
        self.items.append(markup.replace("__ID__", ident))
        return ident

    def add_color(self, color: ColorXform) -> str:
        if color.identity_rgb:
            return ""
        key = "c" + _fmt(color.rm) + "_" + _fmt(color.gm) + "_" + _fmt(color.bm) + \
              "_" + _fmt(color.ro) + "_" + _fmt(color.go) + "_" + _fmt(color.bo)
        if key in self._ids:
            return key
        ident = key
        self._ids.add(ident)
        self.items.append(
            f'<filter id="{ident}" x="-50%" y="-50%" width="200%" height="200%" '
            'color-interpolation-filters="sRGB">'
            f'<feColorMatrix type="matrix" values="{color.filter_values()}"/>'
            "</filter>"
        )
        return ident

    def add_blur(self, blur_x: float, blur_y: float) -> str:
        sx = max(0.1, abs(blur_x) / 2.0)
        sy = max(0.1, abs(blur_y) / 2.0)
        key = f"b{_fmt(sx)}_{_fmt(sy)}"
        if key in self._ids:
            return key
        self._ids.add(key)
        self.items.append(
            f'<filter id="{key}" x="-50%" y="-50%" width="200%" height="200%">'
            f'<feGaussianBlur stdDeviation="{_fmt(sx)} {_fmt(sy)}"/></filter>'
        )
        return key

    def add_glow(self, color: str, alpha: float, blur_x: float, blur_y: float) -> str:
        sx = max(0.2, abs(blur_x) / 2.0)
        sy = max(0.2, abs(blur_y) / 2.0)
        key = f"gl{color.lstrip('#')}_{_fmt(alpha)}_{_fmt(sx)}_{_fmt(sy)}"
        if key in self._ids:
            return key
        self._ids.add(key)
        self.items.append(
            f'<filter id="{key}" x="-100%" y="-100%" width="300%" height="300%" '
            'color-interpolation-filters="sRGB">'
            f'<feGaussianBlur in="SourceAlpha" stdDeviation="{_fmt(sx)} {_fmt(sy)}" result="g0"/>'
            f'<feFlood flood-color="{color}" flood-opacity="{_fmt(alpha)}" result="g1"/>'
            '<feComposite in="g1" in2="g0" operator="in" result="g2"/>'
            '<feMerge><feMergeNode in="g2"/><feMergeNode in="SourceGraphic"/></feMerge>'
            "</filter>"
        )
        return key


class TimelineRenderer:
    def __init__(self, doc: XflDocument, timeline: XflTimeline,
                 asset_prefix: str, stop_event=None):
        self.doc = doc
        self.timeline = timeline
        self.asset_prefix = asset_prefix
        self.stop_event = stop_event
        self.shape_renderer = ShapeRenderer(doc, asset_prefix)
        self.defs = Defs()
        self.points: list[tuple[float, float]] = []
        self._clip_counter = 0

    def _check_cancel(self):
        if self.stop_event is not None and self.stop_event.is_set():
            raise _Cancelled()

    def render_frame(self, index: int) -> tuple[str, list[tuple[float, float]]]:
        self.defs = Defs()
        self.points = []
        body = self._render_timeline(self.timeline, index, Matrix(), ColorXform(), 1.0, 0)
        return body, self.points

    def _render_timeline(self, timeline: XflTimeline, index: int, parent: Matrix,
                         color: ColorXform, alpha: float, depth: int) -> str:
        if depth > 24:
            return ""
        states: dict[int, tuple[XflFrame | None, XflFrame | None, float]] = {}
        mask_clips: dict[int, str] = {}
        out: list[str] = []
        for layer in reversed(timeline.layers):
            start, _nxt, _t = layer.at(index)
            if start is None:
                continue
            states[layer.index] = layer.at(index)
        for layer in reversed(timeline.layers):
            self._check_cancel()
            if layer.layer_type == "mask":
                continue
            start, nxt, t = states.get(layer.index, (None, None, 0.0))
            if start is None:
                continue
            clip = ""
            if layer.parent_index is not None:
                mask_layer = next((l for l in timeline.layers if l.index == layer.parent_index), None)
                if mask_layer is not None and mask_layer.layer_type == "mask":
                    clip = mask_clips.get(layer.parent_index, "")
                    if not clip:
                        clip = self._make_mask(mask_layer, index, parent, color, alpha, depth)
                        mask_clips[layer.parent_index] = clip
            run_starts = {}
            for el in start.elements:
                name = _attr(el, "libraryItemName", "")
                if name:
                    run_starts[name] = layer.run_start(index, name)
            content = self._render_elements(
                start, nxt, t, index, parent, color, alpha, depth,
                run_starts=run_starts,
            )
            if not content:
                continue
            if clip:
                out.append(f'<g clip-path="url(#{clip})">{content}</g>')
            else:
                out.append(content)
        return "".join(out)

    def _make_mask(self, layer: XflLayer, index: int, parent: Matrix,
                   color: ColorXform, alpha: float, depth: int) -> str:
        start, nxt, t = layer.at(index)
        if start is None:
            return ""
        content = self._render_elements(
            start, nxt, t, index, parent, color, alpha, depth, mask_mode=True
        )
        if not content:
            return ""
        self._clip_counter += 1
        ident = f"clip{self._clip_counter}"
        self.defs.items.append(f'<clipPath id="{ident}">{content}</clipPath>')
        return ident

    def _render_elements(self, start: XflFrame, nxt: XflFrame | None, t: float,
                         timeline_index: int, parent: Matrix, color: ColorXform,
                         alpha: float, depth: int, mask_mode: bool = False,
                         run_starts: dict[str, int] | None = None) -> str:
        states = self._element_states(start, nxt, t, run_starts or {})
        out: list[str] = []
        for state in states:
            out.append(self._render_element(
                state, timeline_index, parent, color, alpha, depth, mask_mode
            ))
        return "".join(out)

    def _element_states(self, start: XflFrame, nxt: XflFrame | None, t: float,
                        run_starts: dict[str, int] | None = None) -> list[ElemState]:
        states: list[ElemState] = []
        run_starts = run_starts or {}
        next_by_name: dict[str, object] = {}
        if nxt is not None:
            for el in nxt.elements:
                name = _attr(el, "libraryItemName", "")
                if name:
                    next_by_name.setdefault(name, el)
        for el in start.elements:
            matrix = Matrix.from_el(el)
            color = ColorXform.from_el(el)
            if nxt is not None and bool(start.tween_type) and 0.0 < t < 1.0:
                other = None
                name = _attr(el, "libraryItemName", "")
                if name:
                    other = next_by_name.get(name)
                if other is not None:
                    om = Matrix.from_el(other)
                    oc = ColorXform.from_el(other)
                    matrix = Matrix(*[
                        a + (b - a) * t for a, b in zip(
                            (matrix.a, matrix.b, matrix.c, matrix.d, matrix.tx, matrix.ty),
                            (om.a, om.b, om.c, om.d, om.tx, om.ty),
                        )
                    ])
                    color = ColorXform(*[
                        a + (b - a) * t for a, b in zip(
                            (color.rm, color.gm, color.bm, color.ro, color.go, color.bo, color.am, color.ao),
                            (oc.rm, oc.gm, oc.bm, oc.ro, oc.go, oc.bo, oc.am, oc.ao),
                        )
                    ])
            states.append(ElemState(
                el=el,
                matrix=matrix,
                color=color,
                first_frame=int(_number(_attr(el, "firstFrame"), 0)),
                loop=_attr(el, "loop", "loop") or "loop",
                keyframe=run_starts.get(
                    _attr(el, "libraryItemName", ""), start.index
                ),
            ))
        return states

    def _render_element(self, state: ElemState, timeline_index: int, parent: Matrix,
                        parent_color: ColorXform, parent_alpha: float, depth: int,
                        mask_mode: bool) -> str:
        el = state.el
        tag = _local(el.tag)
        matrix = parent.compose(state.matrix)
        color = parent_color.compose(state.color)
        alpha = state.color.alpha(parent_alpha)
        if alpha <= 0.001 and not mask_mode:
            return ""
        blend = _attr(el, "blendMode", "")
        filter_id = "" if mask_mode else self._filter_for(el)
        if tag == "DOMSymbolInstance":
            return self._render_symbol(state, timeline_index, matrix, color, alpha,
                                       depth, mask_mode, blend, filter_id)
        if tag == "DOMShape":
            return self._render_shape(el, matrix, color, alpha, mask_mode, blend, filter_id)
        if tag == "DOMBitmapInstance":
            return self._render_bitmap(el, matrix, color, alpha, mask_mode, blend, filter_id)
        if tag == "DOMGroup":
            inner = self._render_elements(
                XflFrame(0, 1, None, list(el), el), None, 0.0, timeline_index,
                matrix, color, alpha, depth + 1, mask_mode
            )
            if inner:
                return self._wrap(inner, Matrix(), ColorXform(), 1.0, blend, filter_id)
            return ""
        if tag == "DOMTextInstance":
            return self._render_text(el, matrix, color, alpha, blend, filter_id)
        return ""

    def _filter_for(self, el) -> str:
        filters = _child(el, "filters")
        if filters is None:
            return ""
        for item in filters:
            if (_attr(item, "enabled", "true") or "true").lower() == "false":
                continue
            tag = _local(item.tag)
            if tag == "GlowFilter":
                # librsvg fills the filter region with the flood colour when
                # the filtered group is fully transparent, producing bright
                # boxes around empty composite symbols.  Shape/colour fidelity
                # matters more than the optional glow, so skip it by default.
                continue
            if tag == "BlurFilter":
                blur_x = _number(_attr(item, "blurX"), 4.0)
                blur_y = _number(_attr(item, "blurY"), blur_x)
                return self.defs.add_blur(blur_x, blur_y)
        return ""

    def _render_symbol(self, state: ElemState, timeline_index: int, matrix: Matrix,
                       color: ColorXform, alpha: float, depth: int,
                       mask_mode: bool, blend: str, filter_id: str = "") -> str:
        name = _attr(state.el, "libraryItemName", "")
        sym = self.doc.symbol(name)
        if sym is None or sym.timeline.total_frames <= 0:
            return ""
        if state.loop == "single frame":
            local = state.first_frame
        else:
            offset = max(0, timeline_index - state.keyframe)
            local = state.first_frame + offset
            total = sym.timeline.total_frames
            if state.loop == "loop":
                local %= total
            else:
                local = min(local, total - 1)
        inner = self._render_timeline(sym.timeline, local, matrix, color, alpha, depth + 1)
        if not inner:
            return ""
        attrs = []
        if filter_id:
            attrs.append(f'filter="url(#{filter_id})"')
        if blend and not mask_mode:
            css = {"add": "plus-lighter", "screen": "screen", "hardligh": "hard-light",
                   "hardlight": "hard-light", "multiply": "multiply",
                   "overlay": "overlay", "lighten": "lighten", "darken": "darken"}.get(blend.lower())
            if css:
                attrs.append(f'style="mix-blend-mode:{css}"')
        if attrs:
            inner = f"<g {' '.join(attrs)}>{inner}</g>"
        if depth == 0:
            name = sym.linkage or sym.name or "Symbol"
            safe = html.escape(name, quote=True)
            return f'<g data-fla-layer="1" data-name="{safe}">{inner}</g>'
        return inner

    def _wrap(self, content: str, matrix: Matrix, color: ColorXform, alpha: float,
              blend: str = "", filter_id: str = "") -> str:
        attrs = []
        if not matrix.is_identity:
            attrs.append(f'transform="{matrix.svg()}"')
        if abs(alpha - 1.0) > 0.0005:
            attrs.append(f'opacity="{_fmt(alpha)}"')
        if blend:
            css = {"add": "plus-lighter", "screen": "screen", "hardligh": "hard-light",
                   "hardlight": "hard-light", "multiply": "multiply",
                   "overlay": "overlay", "lighten": "lighten", "darken": "darken"}.get(blend.lower())
            if css:
                attrs.append(f'style="mix-blend-mode:{css}"')
        color_id = self.defs.add_color(color)
        if color_id:
            content = f'<g filter="url(#{color_id})">{content}</g>'
        if filter_id:
            content = f'<g filter="url(#{filter_id})">{content}</g>'
        return f"<g {' '.join(attrs)}>{content}</g>"

    def _render_shape(self, el, matrix: Matrix, color: ColorXform, alpha: float,
                      mask_mode: bool, blend: str, filter_id: str = "") -> str:
        art = self.shape_renderer.art(el)
        if not art.fills and not art.strokes and not art.all_paths:
            return ""
        for x, y in art.points:
            self.points.append(matrix.apply(x * SHAPE_SCALE, y * SHAPE_SCALE))
        shape_matrix = matrix.compose(Matrix.from_el(el)).compose(
            Matrix(SHAPE_SCALE, 0, 0, SHAPE_SCALE, 0, 0)
        )
        if mask_mode:
            paths = "".join(
                f'<path d="{d}" fill="#000000" stroke="none"/>' for d in art.all_paths
            )
            return self._wrap(paths, shape_matrix, ColorXform(), alpha, "")
        self.defs.add_art(art)
        out = []
        for paint, d, opacity in art.fills:
            extra = ""
            if opacity < 0.999:
                extra = f' fill-opacity="{_fmt(opacity)}"'
            out.append(
                f'<path d="{d}" fill="{paint}"{extra} fill-rule="evenodd" stroke="none"/>'
            )
        for paint, opacity, weight, d, _unused in art.strokes:
            extra = ""
            if opacity < 0.999:
                extra = f' stroke-opacity="{_fmt(opacity)}"'
            out.append(
                f'<path d="{d}" fill="none" stroke="{paint}" stroke-width="{_fmt(weight)}"'
                f'{extra} stroke-linecap="round" stroke-linejoin="round"/>'
            )
        return self._wrap("".join(out), shape_matrix, color, alpha, blend, filter_id)

    def _render_bitmap(self, el, matrix: Matrix, color: ColorXform, alpha: float,
                       mask_mode: bool, blend: str, filter_id: str = "") -> str:
        name = _attr(el, "libraryItemName", "")
        info = self.doc.bitmap(name)
        if info is None:
            return ""
        w, h = max(1, info.width), max(1, info.height)
        for x, y in ((0, 0), (w, 0), (0, h), (w, h)):
            self.points.append(matrix.apply(x, y))
        if mask_mode:
            return self._wrap(f'<rect x="0" y="0" width="{w}" height="{h}" fill="#000000"/>',
                              matrix, ColorXform(), alpha, "")
        href = self.asset_prefix + "/" + quote(info.filename)
        content = (
            f'<image x="0" y="0" width="{w}" height="{h}" preserveAspectRatio="none" '
            f'xlink:href="{href}"/>'
        )
        return self._wrap(content, matrix, color, alpha, blend, filter_id)

    def _render_text(self, el, matrix: Matrix, color: ColorXform, alpha: float,
                     blend: str, filter_id: str = "") -> str:
        text_el = _child(el, "text")
        text = "".join(text_el.itertext()) if text_el is not None else _attr(el, "text", "")
        if not text:
            return ""
        font = _attr(el, "font", "Arial") or "Arial"
        size = _number(_attr(el, "size"), 12.0) or 12.0
        fill = _attr(el, "color", "#000000") or "#000000"
        content = (
            f'<text x="0" y="0" font-family="{html.escape(font, quote=True)}" '
            f'font-size="{_fmt(size)}" fill="{fill}">{html.escape(text)}</text>'
        )
        return self._wrap(content, matrix, color, alpha, blend, filter_id)

    def bounds(self) -> tuple[float, float, float, float] | None:
        if not self.points:
            return None
        xs = [p[0] for p in self.points]
        ys = [p[1] for p in self.points]
        return min(xs), min(ys), max(xs), max(ys)


def export_fla_to_svg(fla_path: Path, out_dir: Path, asset_dir: Path,
                      on_progress=None, stop_event=None) -> tuple[bool, str]:
    """Render every useful timeline of an XFL FLA into SVG frames.

    The output layout matches FFDec's sprite export, so SpriteAnimation.scan
    and the existing preview/export workers work unchanged.
    """
    fla_path = Path(fla_path)
    out_dir = Path(out_dir)
    asset_dir = Path(asset_dir)
    try:
        doc = XflDocument(fla_path)
    except XflError as exc:
        return False, str(exc)
    except Exception as exc:
        return False, f"FLA 解析失败：{exc}"

    try:
        doc.extract_assets(asset_dir)
        # Every frame lives in <cache>/svg/DefineSprite_x, so resolve the
        # bitmap folder relative to a representative frame directory.
        asset_prefix = Path(os.path.relpath(
            str(Path(asset_dir).resolve()),
            str((out_dir / "DefineSprite_0").resolve()),
        )).as_posix()
        animations = doc.animations()
        if not animations:
            return False, "FLA 里没有解析到动画时间轴。"

        out_dir.mkdir(parents=True, exist_ok=True)
        for child in out_dir.iterdir():
            try:
                if child.is_dir():
                    import shutil
                    shutil.rmtree(child)
                else:
                    child.unlink()
            except OSError:
                pass

        total_frames = sum(max(1, a.timeline.total_frames) for a in animations)
        done_frames = 0
        made: list[str] = []
        for anim in animations:
            if stop_event is not None and stop_event.is_set():
                return False, "已取消"
            label = _safe_name(anim.label, 48) or "timeline"
            target = out_dir / f"DefineSprite_{anim.id}_{label}"
            target.mkdir(parents=True, exist_ok=True)
            renderer = TimelineRenderer(doc, anim.timeline, asset_prefix, stop_event)
            frames = max(1, anim.timeline.total_frames)
            boxes: list[tuple[float, float, float, float]] = []
            try:
                for i in range(frames):
                    if stop_event is not None and stop_event.is_set():
                        return False, "已取消"
                    _body, pts = renderer.render_frame(i)
                    if pts:
                        xs = [p[0] for p in pts]
                        ys = [p[1] for p in pts]
                        boxes.append((min(xs), min(ys), max(xs), max(ys)))
                    if on_progress:
                        on_progress(done_frames + i + 1, total_frames, anim.label)
            except _Cancelled:
                return False, "已取消"
            except Exception as exc:
                return False, f"渲染 {anim.label} 失败：{exc}"

            if boxes:
                x1 = min(b[0] for b in boxes)
                y1 = min(b[1] for b in boxes)
                x2 = max(b[2] for b in boxes)
                y2 = max(b[3] for b in boxes)
                margin = max(2.0, max(x2 - x1, y2 - y1) * 0.015)
                x1 -= margin
                y1 -= margin
                x2 += margin
                y2 += margin
            else:
                x1, y1, x2, y2 = 0.0, 0.0, doc.width, doc.height
            bw = max(1.0, x2 - x1)
            bh = max(1.0, y2 - y1)

            # Re-render with the union viewBox.  Keeping one frame in memory at
            # a time avoids holding thousands of SVG bodies for long symbol
            # timelines.
            for i in range(frames):
                if stop_event is not None and stop_event.is_set():
                    return False, "已取消"
                try:
                    body, _pts = renderer.render_frame(i)
                except _Cancelled:
                    return False, "已取消"
                except Exception as exc:
                    return False, f"渲染 {anim.label} 第 {i + 1} 帧失败：{exc}"
                defs = "".join(renderer.defs.items)
                svg = (
                    '<?xml version="1.0" encoding="UTF-8" standalone="no"?>\n'
                    '<svg xmlns="http://www.w3.org/2000/svg" '
                    'xmlns:xlink="http://www.w3.org/1999/xlink" '
                    f'width="{_fmt(bw)}px" height="{_fmt(bh)}px" '
                    f'viewBox="0 0 {_fmt(bw)} {_fmt(bh)}">\n'
                    f"<defs>{defs}</defs>\n"
                    f'<g transform="translate({_fmt(-x1)} {_fmt(-y1)})">'
                    f"{body}</g>\n</svg>\n"
                )
                (target / f"{i + 1}.svg").write_text(svg, encoding="utf-8")
            done_frames += frames
            made.append(f"{target.name} ({frames}帧)")

        return True, f"完成 · {len(made)} 个动画 / {done_frames} 帧"
    finally:
        doc.close()
