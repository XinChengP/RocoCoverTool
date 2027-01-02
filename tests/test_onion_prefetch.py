# -*- coding: utf-8 -*-
"""洋葱皮相邻帧预取与残影缓存原子写入。"""
from __future__ import annotations

import hashlib
import queue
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


class FakeTool:
    def __init__(self):
        self.calls = []
        self.lock = threading.Lock()

    def make_onion_png(self, src, out_png, opacity=0.35, size=None):
        with self.lock:
            self.calls.append((Path(src), Path(out_png), size))
        out_png.parent.mkdir(parents=True, exist_ok=True)
        out_png.write_bytes(b"\x89PNG fake")
        return True, "OK"


class FakeVar:
    def __init__(self, v):
        self.v = v

    def get(self):
        return self.v


class FakePhoto:
    def __init__(self, w, h):
        self._w, self._h = w, h

    def width(self):
        return self._w

    def height(self):
        return self._h


def make_app(tmp, n=6, current=3, target=None):
    app = R.App.__new__(R.App)
    app.playing = False
    app.onion_var = FakeVar(True)
    app.play_ready = True
    app.current_anim = type("A", (), {"path": "C:/x/anim.swf"})()
    app.play_anim_path = "C:/x/anim.swf"
    app.current_frame_index = current
    app.play_paths = [str(Path(tmp) / f"f{i}.svg") for i in range(n)]
    for p in app.play_paths:
        Path(p).write_text("<svg/>", encoding="utf-8")
    app.cfg = {"cache_dir": str(Path(tmp) / "cache")}
    app.preview_view = type("V", (), {"photo": FakePhoto(*target) if target else None})()
    app._onion_prefetch_q = queue.Queue(maxsize=32)
    app._onion_prefetch_seen = set()
    app._onion_prefetch_thread = None
    app.tool = FakeTool()
    app.events = []
    app.post = lambda ev: app.events.append(ev)
    return app


def wait_queue(app):
    app._onion_prefetch_q.join()
    time.sleep(0.1)


class OnionPrefetchTest(unittest.TestCase):
    def test_legacy_key_compatible(self):
        with tempfile.TemporaryDirectory() as tmp:
            app = make_app(tmp)
            src = Path(app.play_paths[1])
            st = src.stat()
            key = hashlib.md5(
                f"v2|{src}|{st.st_mtime_ns}|{st.st_size}|0.35|auto".encode("utf-8")
            ).hexdigest()[:12]
            got = R.onion_cache_path(Path(app.cfg["cache_dir"]), src, None)
            self.assertEqual(got, Path(app.cfg["cache_dir"]) / "preview" / "onion" / f"{key}.png")
            self.assertNotEqual(R.onion_cache_path(Path(tmp), src, (10, 20)).name, got.name)

    def test_prefetches_neighbor_frames(self):
        with tempfile.TemporaryDirectory() as tmp:
            app = make_app(tmp, n=6, current=3)
            R.App._prefetch_onion_neighbors(app)
            wait_queue(app)
            made = sorted(c[0].name for c in app.tool.calls)
            self.assertEqual(made, ["f1.svg", "f3.svg"])
            # 再次调用不应重复排队
            R.App._prefetch_onion_neighbors(app)
            wait_queue(app)
            self.assertEqual(len(app.tool.calls), 2)
            # 当前帧的残影不在预取范围，仍会渲染一次并投递事件
            R.App._build_onion(app, Path(app.play_paths[2]), 7, None)
            self.assertEqual(app.tool.calls[-1][0], Path(app.play_paths[2]))
            self.assertEqual(app.events[-1][0], "onion")
            self.assertEqual(app.events[-1][1], 7)
            self.assertEqual(app.events[-1][3], "")
            # 前后邻帧命中预取缓存，不再调用渲染
            before = len(app.tool.calls)
            R.App._build_onion(app, Path(app.play_paths[1]), 8, None)
            R.App._build_onion(app, Path(app.play_paths[3]), 9, None)
            self.assertEqual(len(app.tool.calls), before)
            self.assertEqual(app.events[-1][1], 9)
            self.assertEqual(app.events[-1][3], "")

    def test_boundaries(self):
        with tempfile.TemporaryDirectory() as tmp:
            app = make_app(tmp, n=6, current=1)
            R.App._prefetch_onion_neighbors(app)
            wait_queue(app)
            self.assertEqual(sorted(c[0].name for c in app.tool.calls), ["f1.svg"])
            app = make_app(tmp, n=3, current=2)
            R.App._prefetch_onion_neighbors(app)
            wait_queue(app)
            self.assertEqual(sorted(c[0].name for c in app.tool.calls), ["f0.svg", "f2.svg"])

    def test_gating(self):
        with tempfile.TemporaryDirectory() as tmp:
            app = make_app(tmp)
            app.playing = True
            R.App._prefetch_onion_neighbors(app)
            self.assertEqual(app.tool.calls, [])
            self.assertIsNone(app._onion_prefetch_thread)
            app = make_app(tmp)
            app.onion_var = FakeVar(False)
            R.App._prefetch_onion_neighbors(app)
            self.assertEqual(app.tool.calls, [])
            self.assertIsNone(app._onion_prefetch_thread)
            app = make_app(tmp)
            app.play_anim_path = "C:/other.swf"
            R.App._prefetch_onion_neighbors(app)
            self.assertEqual(app.tool.calls, [])
            self.assertIsNone(app._onion_prefetch_thread)
            # 播放开始后，队列里尚未处理的预取任务应被跳过
            app = make_app(tmp)
            app._onion_prefetch_q.put((Path(app.play_paths[1]), None))
            app.playing = True
            R.App._ensure_onion_prefetch_thread(app)
            wait_queue(app)
            self.assertEqual(app.tool.calls, [])

    def test_target_size_in_key(self):
        with tempfile.TemporaryDirectory() as tmp:
            app = make_app(tmp, n=4, current=2, target=(320, 240))
            R.App._prefetch_onion_neighbors(app)
            wait_queue(app)
            self.assertEqual(sorted(c[0].name for c in app.tool.calls), ["f0.svg", "f2.svg"])
            self.assertTrue(all(c[2] == (320, 240) for c in app.tool.calls))
            src = Path(app.play_paths[2])
            R.App._build_onion(app, src, 1, (320, 240))
            self.assertEqual(len(app.tool.calls), 2)
            self.assertEqual(app.events[-1][3], "")
            R.App._build_onion(app, src, 2, (640, 480))
            self.assertEqual(len(app.tool.calls), 3)
            self.assertEqual(app.events[-1][3], "")
            self.assertEqual(app.tool.calls[-1][2], (640, 480))


class OnionAtomicWriteTest(unittest.TestCase):
    def test_success_replaces_atomically(self):
        with tempfile.TemporaryDirectory() as tmp:
            tc = R.Toolchain.__new__(R.Toolchain)
            tc.magick = str(Path(tmp) / "magick.exe")
            Path(tc.magick).write_bytes(b"stub")
            seen = []

            def ok_run(cmd, timeout=60):
                seen.append(cmd[-1])
                Path(cmd[-1]).write_bytes(b"\x89PNGtmp")
                return 0, "", ""

            tc.run_capture = ok_run
            out = Path(tmp) / "onion" / "abc.png"
            ok, msg = tc.make_onion_png(Path(tmp) / "src.svg", out, 0.35, size=(64, 64))
            self.assertTrue(ok, msg)
            self.assertTrue(seen[-1].endswith(".tmp.png"))
            self.assertNotEqual(seen[-1], str(out))
            self.assertEqual(out.read_bytes(), b"\x89PNGtmp")
            self.assertEqual([p.name for p in out.parent.iterdir()], [out.name])

    def test_failure_cleans_temp(self):
        with tempfile.TemporaryDirectory() as tmp:
            tc = R.Toolchain.__new__(R.Toolchain)
            tc.magick = str(Path(tmp) / "magick.exe")
            Path(tc.magick).write_bytes(b"stub")

            def bad_run(cmd, timeout=60):
                Path(cmd[-1]).write_bytes(b"partial")
                return 1, "", "boom"

            tc.run_capture = bad_run
            out = Path(tmp) / "onion" / "def.png"
            ok, msg = tc.make_onion_png(Path(tmp) / "src.svg", out, 0.35)
            self.assertFalse(ok)
            self.assertEqual(msg, "boom")
            self.assertFalse(out.exists())
            self.assertEqual(list(out.parent.iterdir()), [])


if __name__ == "__main__":
    unittest.main()
