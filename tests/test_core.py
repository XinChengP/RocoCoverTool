# -*- coding: utf-8 -*-
"""纯逻辑单元测试：不依赖 FFDec / ImageMagick / Tk 窗口。"""
from __future__ import annotations

import os
import struct
import sys
import tempfile
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import RocoCoverTool as R


def png_header(w: int, h: int) -> bytes:
    return (b"\x89PNG\r\n\x1a\n" + struct.pack(">I", 13) + b"IHDR"
            + struct.pack(">II", w, h) + b"\x08\x06\x00\x00\x00")


class PngDimensionsTest(unittest.TestCase):
    def test_reads_header(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "a.png"
            p.write_bytes(png_header(2633, 2216) + b"rest")
            self.assertEqual(R._png_dimensions(p), (2633, 2216))

    def test_invalid_returns_one(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "bad.png"
            p.write_bytes(b"not a png")
            self.assertEqual(R._png_dimensions(p), (1, 1))
            self.assertEqual(R._png_dimensions(Path(tmp) / "missing.png"), (1, 1))


class CachePathTest(unittest.TestCase):
    def test_playback_cache_dir_stable(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "a.swf"
            src.write_bytes(b"x")
            anim = R.SpriteAnimation.__new__(R.SpriteAnimation)
            anim.path = src
            anim.frames = [Path(tmp) / "f.svg"]
            cache = Path(tmp) / "cache"
            a = R.playback_cache_dir(anim, cache, 420)
            b = R.playback_cache_dir(anim, cache, 420)
            c = R.playback_cache_dir(anim, cache, 640)
            self.assertEqual(a, b)
            self.assertNotEqual(a, c)
            self.assertEqual(a.parent, cache / "playback")

    def test_onion_cache_path_keys(self):
        with tempfile.TemporaryDirectory() as tmp:
            src = Path(tmp) / "f.svg"
            src.write_text("<svg/>", encoding="utf-8")
            cache = Path(tmp) / "cache"
            auto = R.onion_cache_path(cache, src, None)
            small = R.onion_cache_path(cache, src, (320, 240))
            big = R.onion_cache_path(cache, src, (640, 480))
            self.assertEqual(auto.parent, cache / "preview" / "onion")
            self.assertEqual(len({auto.name, small.name, big.name}), 3)
            # 同一源文件修改后 key 必须变化
            src.write_text("<svg>changed</svg>", encoding="utf-8")
            self.assertNotEqual(R.onion_cache_path(cache, src, (320, 240)), small)


class RasterWorkersTest(unittest.TestCase):
    def setUp(self):
        self._old = R.os.environ.pop("ROCO_PLAYBACK_WORKERS", None)

    def tearDown(self):
        R.os.environ.pop("ROCO_PLAYBACK_WORKERS", None)
        if self._old is not None:
            R.os.environ["ROCO_PLAYBACK_WORKERS"] = self._old

    def test_default_and_override(self):
        default = min(4, R.os.cpu_count() or 2)
        self.assertEqual(R.PlaybackWorker._raster_workers(12), default)
        self.assertEqual(R.PlaybackWorker._raster_workers(1), 1)
        R.os.environ["ROCO_PLAYBACK_WORKERS"] = "3"
        self.assertEqual(R.PlaybackWorker._raster_workers(12), 3)
        R.os.environ["ROCO_PLAYBACK_WORKERS"] = "99"
        self.assertEqual(R.PlaybackWorker._raster_workers(12), 8)
        self.assertEqual(R.PlaybackWorker._raster_workers(2), 2)
        R.os.environ["ROCO_PLAYBACK_WORKERS"] = "abc"
        self.assertEqual(R.PlaybackWorker._raster_workers(12), default)


class CacheCleanupTest(unittest.TestCase):
    """cleanup_cache：按保留天数与总大小上限回收可再生缓存。"""

    NOW = 1_800_000_000.0

    def setUp(self):
        self._tmp = tempfile.TemporaryDirectory()
        self.root = Path(self._tmp.name) / "cache"
        self.root.mkdir()

    def tearDown(self):
        self._tmp.cleanup()

    def write(self, rel: str, size: int, age_days: float) -> Path:
        path = self.root / rel
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(b"x" * size)
        stamp = self.NOW - age_days * 86400
        os.utime(path, (stamp, stamp))
        return path

    def clean(self, **kwargs):
        kwargs.setdefault("now", self.NOW)
        return R.cleanup_cache(self.root, **kwargs)

    def test_age_pass_removes_expired_and_keeps_recent(self):
        old = self.write("preview/old.png", 100, age_days=40)
        fresh = self.write("preview/new.png", 100, age_days=1)
        stats = self.clean(max_mb=0, max_age_days=30)
        self.assertEqual(stats["removed_files"], 1)
        self.assertEqual(stats["removed_bytes"], 100)
        self.assertFalse(old.exists())
        self.assertTrue(fresh.exists())
        self.assertEqual(stats["remaining_bytes"], 100)

    def test_size_pass_evicts_least_recently_used_first(self):
        mb = 1024 * 1024
        base = self.write("playback/a/frames.bin", mb, age_days=10)
        mid = self.write("preview/onion.bin", mb, age_days=5)
        newest = self.write("quick/new.bin", mb, age_days=1)
        stats = self.clean(max_mb=2, max_age_days=0, grace_seconds=0)
        self.assertEqual(stats["removed_files"], 1)
        self.assertEqual(stats["removed_bytes"], mb)
        self.assertFalse(base.exists())
        self.assertTrue(mid.exists())
        self.assertTrue(newest.exists())
        self.assertEqual(stats["remaining_bytes"], 2 * mb)

    def test_grace_period_protects_files_in_use(self):
        active = self.write("playback/live/frames.bin", 600, age_days=0.001)
        stats = self.clean(max_mb=0.0001, max_age_days=30, grace_seconds=300)
        self.assertEqual(stats["removed_files"], 0)
        self.assertTrue(active.exists())

    def test_dry_run_reports_without_deleting(self):
        old = self.write("uniform/old.bin", 512, age_days=60)
        mb = 1024 * 1024
        self.write("uniform/big.bin", mb, age_days=2)
        stats = self.clean(max_mb=0.5, max_age_days=30, dry_run=True)
        self.assertTrue(old.exists())
        self.assertTrue((self.root / "uniform" / "big.bin").exists())
        self.assertEqual(stats["removed_files"], 2)
        self.assertEqual(stats["removed_bytes"], 512 + mb)

    def test_empty_dirs_pruned_but_base_kept(self):
        old = self.write("playback/old_key/meta.json", 10, age_days=90)
        self.write("playback/keep/frame.png", 10, age_days=1)
        self.clean(max_mb=0, max_age_days=30)
        self.assertFalse(old.parent.exists())
        self.assertTrue((self.root / "playback").is_dir())
        self.assertTrue((self.root / "playback" / "keep" / "frame.png").is_file())

    def test_zero_limits_disable_size_and_age(self):
        old = self.write("preview/old.png", 1024, age_days=999)
        stats = self.clean(max_mb=0, max_age_days=0, grace_seconds=0)
        self.assertEqual(stats["removed_files"], 0)
        self.assertTrue(old.exists())

    def test_missing_cache_root_is_harmless(self):
        stats = R.cleanup_cache(self.root / "nope", now=self.NOW)
        self.assertEqual(stats["removed_files"], 0)
        self.assertEqual(stats["total_before"], 0)


if __name__ == "__main__":
    unittest.main()
