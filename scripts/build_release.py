#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""按标签打包发布 zip：RocoCoverTool-<tag>.zip（文件位于压缩包根目录）。

用法：
    python scripts/build_release.py v0.6.0 [--out dist]

规则：
  - 标签去掉前缀 v 后必须与 RocoCoverTool.py 里的 APP_VERSION 完全一致；
  - 只打包 RELEASE_FILES 中列出的文件（与历史发布包一致）；
  - 打包后重新打开 zip 校验文件清单与包内版本号，并打印 SHA-256。
"""
from __future__ import annotations

import argparse
import hashlib
import re
import subprocess
import sys
import time
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
RELEASE_FILES = [
    "RocoCoverTool.py",
    "cover_utils.py",
    "map_exporter.py",
    "xfl_source.py",
    "启动.bat",
    "调试启动.bat",
    "README.md",
    "LICENSE",
    "app_icon.ico",
    "app_icon.png",
    "app_icon.svg",
]
VERSION_RE = re.compile(r'^APP_VERSION\s*=\s*"([^"]+)"', re.M)


def read_app_version(source: str) -> str | None:
    m = VERSION_RE.search(source)
    return m.group(1) if m else None


def _commit_time(root: Path) -> tuple[int, int, int, int, int, int]:
    try:
        out = subprocess.run(
            ["git", "log", "-1", "--format=%ct"], cwd=str(root),
            capture_output=True, text=True, timeout=20,
        )
        if out.returncode == 0 and out.stdout.strip().isdigit():
            t = time.localtime(int(out.stdout.strip()))
            if t.tm_year >= 1980:
                return (t.tm_year, t.tm_mon, t.tm_mday, t.tm_hour, t.tm_min, t.tm_sec)
    except Exception:
        pass
    t = time.localtime()
    return (t.tm_year, t.tm_mon, t.tm_mday, t.tm_hour, t.tm_min, t.tm_sec)


def build_release(tag: str, root: Path = ROOT, out_dir: Path | None = None) -> Path:
    version = tag[1:] if tag.startswith("v") else tag
    if not re.fullmatch(r"\d+\.\d+\.\d+", version):
        raise SystemExit(f"标签格式应为 vX.Y.Z：{tag!r}")
    root = Path(root)
    main_py = root / "RocoCoverTool.py"
    app_version = read_app_version(main_py.read_text(encoding="utf-8"))
    if app_version != version:
        raise SystemExit(
            f"版本不一致：标签 {tag} 对应 {version}，但 RocoCoverTool.py 中 APP_VERSION = {app_version!r}。"
            "请先更新 APP_VERSION 再打标签。"
        )
    missing = [name for name in RELEASE_FILES if not (root / name).is_file()]
    if missing:
        raise SystemExit("缺少发布文件：" + ", ".join(missing))

    out_dir = Path(out_dir) if out_dir else root / "dist"
    out_dir.mkdir(parents=True, exist_ok=True)
    zip_path = out_dir / f"RocoCoverTool-{tag}.zip"
    dt = _commit_time(root)
    with zipfile.ZipFile(zip_path, "w", zipfile.ZIP_DEFLATED) as zf:
        for name in RELEASE_FILES:
            data = (root / name).read_bytes()
            zi = zipfile.ZipInfo(name, date_time=dt)
            zi.compress_type = zipfile.ZIP_DEFLATED
            zi.external_attr = 0o644 << 16
            zf.writestr(zi, data)

    # 重新打开校验：清单一致、包内版本号等于标签
    with zipfile.ZipFile(zip_path) as zf:
        names = zf.namelist()
        if names != RELEASE_FILES:
            raise SystemExit(f"zip 清单异常：{names}")
        bad = zf.testzip()
        if bad is not None:
            raise SystemExit(f"zip 校验失败：{bad}")
        packed = read_app_version(zf.read("RocoCoverTool.py").decode("utf-8"))
        if packed != version:
            raise SystemExit(f"包内版本号不一致：{packed!r} != {version!r}")
        for module in ("cover_utils", "map_exporter", "xfl_source"):
            if f"{module}.py" not in names:
                raise SystemExit(f"zip 缺少主程序依赖的模块：{module}.py")
    digest = hashlib.sha256(zip_path.read_bytes()).hexdigest()
    print(f"OK {zip_path.name}  files={len(RELEASE_FILES)}  size={zip_path.stat().st_size} bytes")
    print(f"APP_VERSION={app_version}")
    print(f"SHA256={digest}")
    return zip_path


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(description="打包 RocoCoverTool 发布 zip")
    parser.add_argument("tag", help="发布标签，例如 v0.6.0")
    parser.add_argument("--out", default=None, help="输出目录（默认 dist/）")
    args = parser.parse_args(argv)
    build_release(args.tag, ROOT, Path(args.out) if args.out else None)
    return 0


if __name__ == "__main__":
    sys.exit(main())
