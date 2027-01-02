# -*- coding: utf-8 -*-
"""播放缓存栅格模式：并行缩放、进度、停止、失败短路与缓存命中。"""
from __future__ import annotations

import json
import os
import struct
import sys
import tempfile
import threading
import time
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import RocoCoverTool as R


def png_header(w, h):
    return (b"\x89PNG\r\n\x1a\n" + struct.pack(">I", 13) + b"IHDR"
            + struct.pack(">II", w, h) + b"\x08\x06\x00\x00\x00")


class FakeApp:
    def __init__(self):
        self.events = []
        self.lock = threading.Lock()

    def post(self, ev):
        with self.lock:
            self.events.append(ev)


class FakeTool:
    def __init__(self, fail_index=None, delay=0.03):
        self.sources = {}
        self.fail_index = fail_index
        self.delay = delay
        self.active = 0
        self.peak = 0
        self.calls = []
        self.lock = threading.Lock()

    def _svg_image_source(self, frame):
        return self.sources.get(str(frame))

    def _raster_resize(self, src, dst, max_px, alpha_floor=False):
        with self.lock:
            self.active += 1
            self.peak = max(self.peak, self.active)
            self.calls.append(Path(src).name)
        try:
            time.sleep(self.delay)
            if self.fail_index is not None and Path(src).name == f"src{self.fail_index}.png":
                return False
            Path(dst).write_bytes(png_header(10, 10) + b"frame")
            return True
        finally:
            with self.lock:
                self.active -= 1


class FakeAnim:
    def __init__(self, path, frames):
        self.path = Path(path)
        self.frames = frames


def build(tmp, n=12, **tool_kw):
    src_dir = Path(tmp) / "src"
    src_dir.mkdir(parents=True, exist_ok=True)
    sources = {}
    frames = []
    for i in range(n):
        f = Path(tmp) / f"frame{i}.svg"
        f.write_text("<svg/>", encoding="utf-8")
        frames.append(f)
        sp = src_dir / f"src{i}.png"
        sp.write_bytes(png_header(200, 150))
        sources[str(f)] = sp
    anim_file = Path(tmp) / "anim.swf"
    anim_file.write_bytes(b"swf")
    anim = FakeAnim(anim_file, frames)
    tool = FakeTool(**tool_kw)
    tool.sources = sources
    app = FakeApp()
    cache = Path(tmp) / "cache"
    return anim, tool, app, cache


class PlaybackRasterTest(unittest.TestCase):
    def setUp(self):
        self._old = os.environ.get("ROCO_PLAYBACK_WORKERS")
        os.environ["ROCO_PLAYBACK_WORKERS"] = "4"

    def tearDown(self):
        if self._old is None:
            os.environ.pop("ROCO_PLAYBACK_WORKERS", None)
        else:
            os.environ["ROCO_PLAYBACK_WORKERS"] = self._old

    def test_parallel_success_and_cache_hit(self):
        with tempfile.TemporaryDirectory() as tmp:
            anim, tool, app, cache = build(tmp, n=12)
            stop = threading.Event()
            w = R.PlaybackWorker(app, tool, anim, cache, stop)
            t0 = time.time()
            w.run()
            elapsed = time.time() - t0
            ready = [e for e in app.events if e[0] == "playback_ready"]
            self.assertEqual(len(ready), 1, app.events)
            paths = [Path(p) for p in ready[0][2]]
            self.assertEqual(len(paths), 12)
            self.assertTrue(all(p.is_file() and p.stat().st_size > 0 for p in paths))
            self.assertGreaterEqual(tool.peak, 2)
            self.assertLessEqual(tool.peak, 4)
            self.assertLess(elapsed, 12 * 0.03 + 0.25)
            meta = json.loads((paths[0].parent / "meta.json").read_text(encoding="utf-8"))
            self.assertEqual(meta["mode"], "raster")
            self.assertEqual(meta["count"], 12)
            prog = [e[2] for e in app.events if e[0] == "playback_progress"]
            self.assertEqual(prog, sorted(prog))
            self.assertEqual(prog[0], 12)
            self.assertEqual(prog[-1], 24)
            # 命中缓存：第二次直接返回，不再调用渲染
            calls_before = len(tool.calls)
            app2 = FakeApp()
            w2 = R.PlaybackWorker(app2, tool, anim, cache, threading.Event())
            w2.run()
            self.assertEqual(len(tool.calls), calls_before)
            ready2 = [e for e in app2.events if e[0] == "playback_ready"]
            self.assertEqual(len(ready2), 1)
            self.assertEqual(len(ready2[0][2]), 12)

    def test_stop_cleans_temp(self):
        os.environ["ROCO_PLAYBACK_WORKERS"] = "2"
        with tempfile.TemporaryDirectory() as tmp:
            anim, tool, app, cache = build(tmp, n=12, delay=0.05)
            stop = threading.Event()
            w = R.PlaybackWorker(app, tool, anim, cache, stop)
            orig_post = app.post

            def post_then_stop(ev):
                orig_post(ev)
                if ev[0] == "playback_progress":
                    stop.set()

            app.post = post_then_stop
            w.run()
            self.assertFalse(any(e[0] == "playback_ready" for e in app.events))
            leftovers = list((cache / "playback").glob("*.tmp-*"))
            self.assertEqual(leftovers, [])
            self.assertLess(len(tool.calls), 12)

    def test_failure_short_circuits(self):
        os.environ["ROCO_PLAYBACK_WORKERS"] = "2"
        with tempfile.TemporaryDirectory() as tmp:
            anim, tool, app, cache = build(tmp, n=12, fail_index=3, delay=0.03)
            stop = threading.Event()
            w = R.PlaybackWorker(app, tool, anim, cache, stop)
            try:
                w.run()
            except Exception:
                pass  # 回退到矢量路径后因假帧而失败是预期
            self.assertFalse(any(e[0] == "playback_ready" for e in app.events))
            self.assertLess(len(tool.calls), 12)
            leftovers = list((cache / "playback").glob("*.tmp-*"))
            self.assertEqual(leftovers, [])


if __name__ == "__main__":
    unittest.main()
