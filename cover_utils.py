# -*- coding: utf-8 -*-
"""洛克封面工具的纯逻辑工具：不依赖 Tk、FFDec 或 ImageMagick。

这些函数从 RocoCoverTool.py 拆出，主程序按原名导入以保持行为不变，
同时可被单元测试直接导入（见 tests/）。
"""
from __future__ import annotations

import hashlib
import os
import time
from pathlib import Path


def human_size(num: float) -> str:
    for unit in ("B", "KB", "MB", "GB", "TB"):
        if num < 1024 or unit == "TB":
            return f"{num:.1f} {unit}" if unit != "B" else f"{int(num)} B"
        num /= 1024
    return f"{num:.1f} TB"


def frame_sort_key(path: Path):
    if path.stem.isdigit():
        return (0, int(path.stem))
    return (1, path.name.lower())


# -- 缓存治理 ---------------------------------------------------------------
# 启动时与“缓存管理”共用同一套可再生缓存清理策略：先按保留天数清理过期文件，
# 再按总大小上限从最久未使用的文件起回收。受管目录里的文件都能按需重建。
CACHE_AUTO_MAX_MB = 2048
CACHE_AUTO_MAX_AGE_DAYS = 30
CACHE_AUTO_GRACE_SECONDS = 300
CACHE_AUTO_DIRS = ("preview", "playback", "playback_fit", "uniform", "quick", "fla_work", "thumbs")
CACHE_AUTO_DIR_LABELS = {
    "preview": "预览 / 缩放 / 洋葱皮",
    "playback": "播放帧",
    "playback_fit": "播放平滑帧",
    "uniform": "统一裁剪结果",
    "quick": "快速复制临时图",
    "fla_work": "FLA 解包工作目录",
    "thumbs": "缩略图",
}


def iter_cache_files(cache_root: Path, dirs=CACHE_AUTO_DIRS):
    """遍历受管缓存目录中的普通文件，产出 (路径, 字节数, mtime)。"""
    root = Path(cache_root)
    for name in dirs:
        base = root / name
        if not base.is_dir():
            continue
        for folder, _subdirs, files in os.walk(base, onerror=lambda _e: None):
            for filename in files:
                path = Path(folder) / filename
                try:
                    st = path.stat()
                except OSError:
                    continue
                if not path.is_file():
                    continue
                yield path, st.st_size, st.st_mtime


def _remove_cache_file(path: Path) -> bool:
    try:
        path.unlink()
        return True
    except OSError:
        return False


def cleanup_cache(
    cache_root: Path,
    max_mb: float = CACHE_AUTO_MAX_MB,
    max_age_days: float = CACHE_AUTO_MAX_AGE_DAYS,
    now: float | None = None,
    grace_seconds: float = CACHE_AUTO_GRACE_SECONDS,
    dry_run: bool = False,
) -> dict:
    """按保留天数与总大小上限回收可再生缓存，返回统计信息。

    max_mb <= 0 表示不限总大小；max_age_days <= 0 表示不按时间清理。
    grace_seconds 内刚写入的文件视为可能正在使用，自动清理不会动它们。
    dry_run=True 只计算可回收量，不删除任何文件。
    """
    now = time.time() if now is None else float(now)
    limit = int(max_mb * 1024 * 1024) if max_mb and max_mb > 0 else 0
    age_cutoff = now - max_age_days * 86400 if max_age_days and max_age_days > 0 else None
    grace_cutoff = now - max(0.0, grace_seconds)
    total_before = 0
    candidates: list[tuple[float, Path, int]] = []
    for path, size, mtime in iter_cache_files(cache_root):
        total_before += size
        candidates.append((mtime, path, size))
    removed_files = 0
    removed_bytes = 0
    remaining: list[tuple[float, Path, int]] = []
    for mtime, path, size in candidates:
        if age_cutoff is not None and mtime <= grace_cutoff and mtime < age_cutoff:
            if dry_run or _remove_cache_file(path):
                removed_files += 1
                removed_bytes += size
                continue
        remaining.append((mtime, path, size))
    total_after = total_before - removed_bytes
    if limit and total_after > limit:
        # 从最久未使用的文件开始回收，直到总量回落到上限以内。
        remaining.sort(key=lambda item: (item[0], str(item[1])))
        for _mtime, path, size in remaining:
            if total_after <= limit:
                break
            if _mtime > grace_cutoff:
                continue
            if dry_run or _remove_cache_file(path):
                removed_files += 1
                removed_bytes += size
                total_after -= size
    if not dry_run and removed_files:
        root = Path(cache_root)
        for name in CACHE_AUTO_DIRS:
            base = root / name
            if not base.is_dir():
                continue
            for folder, _subdirs, _files in os.walk(base, topdown=False):
                if Path(folder) == base:
                    continue
                try:
                    Path(folder).rmdir()
                except OSError:
                    pass
    return {
        "total_before": total_before,
        "removed_files": removed_files,
        "removed_bytes": removed_bytes,
        "remaining_bytes": max(0, total_before - removed_bytes),
        "limit_bytes": limit,
        "age_cutoff": age_cutoff,
    }


# -- 缓存路径 ---------------------------------------------------------------

def playback_cache_dir(anim, cache_root: Path, long_edge: int = 420) -> Path:
    """播放缓存目录；MOV 导出复用它里面的内容裁剪框。"""
    stat = anim.path.stat()
    key = hashlib.md5(
        f"v5|{anim.path}|{stat.st_mtime_ns}|{len(anim.frames)}|{long_edge}".encode("utf-8")
    ).hexdigest()[:12]
    return Path(cache_root) / "playback" / key


def onion_cache_path(cache_root: Path, src: Path, target: tuple[int, int] | None,
                     opacity: float = 0.35) -> Path:
    """洋葱皮残影的缓存文件路径；由源帧签名与残影尺寸共同决定。"""
    stat = src.stat()
    size_key = f"{int(target[0])}x{int(target[1])}" if target else "auto"
    key = hashlib.md5(
        f"v2|{src}|{stat.st_mtime_ns}|{stat.st_size}|{opacity}|{size_key}".encode("utf-8")
    ).hexdigest()[:12]
    return Path(cache_root) / "preview" / "onion" / f"{key}.png"


def _png_dimensions(path: Path) -> tuple[int, int]:
    try:
        # 只读 PNG 签名与 IHDR 头部 24 字节，避免为取尺寸读入整张位图
        with open(path, "rb") as fh:
            data = fh.read(24)
        if len(data) >= 24 and data[:8] == b"\x89PNG\r\n\x1a\n":
            return (int.from_bytes(data[16:20], "big"),
                    int.from_bytes(data[20:24], "big"))
    except Exception:
        pass
    return 1, 1
