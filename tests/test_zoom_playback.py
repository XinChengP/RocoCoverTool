# -*- coding: utf-8 -*-
"""缩放后播放：先复位适应视图再判断是否要重建/适配；播放中不起 Lanczos 适配线程。"""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import RocoCoverTool as R


class FakeVar:
    def __init__(self, value):
        self.value = value

    def get(self):
        return self.value


class FakePhoto:
    def __init__(self, w=328, h=300):
        self._w, self._h = w, h

    def width(self):
        return self._w

    def height(self):
        return self._h


class FakeButton:
    def __init__(self):
        self.text = ""

    def configure(self, **kw):
        self.text = kw.get("text", self.text)


class FakeStatus:
    def __init__(self):
        self.text = ""

    def set(self, value):
        self.text = value


class FakeAnim:
    def __init__(self):
        self.path = Path("demo.swf")


class FakePreview:
    def __init__(self, zoom=1.0, app=None):
        self.zoom = zoom
        self.pan_x = 0.0
        self.pan_y = 0.0
        self._app = app

    def fit_to_window(self):
        self.zoom = 1.0
        if self._app is not None:
            self._app.order.append("fit")


class FakeApp:
    def __init__(self, zoom=1.953, keep_zoom=False):
        self.order = []
        self.play_frames = [FakePhoto()]
        self.current_anim = FakeAnim()
        self.keep_zoom_play_var = FakeVar(keep_zoom)
        self.preview_view = FakePreview(zoom, self)
        self.btn_play = FakeButton()
        self.status_var = FakeStatus()
        self.range_enabled_var = FakeVar(False)
        self.current_frame_index = 0
        self.playing = False
        self.play_requested = False
        self.preview_exact_seq = 0
        self.play_interval = 42
        self.current_job = None
        self.pending_fit = True

    def _playback_needs_rebuild(self):
        self.order.append("needs_rebuild")
        return False

    def _play_fit_pending(self):
        self.order.append("fit_pending")
        return self.pending_fit

    def _cancel_hd_preview(self):
        self.order.append("cancel_hd")

    def _schedule_play_fit(self, delay=0):
        self.order.append("schedule_fit")

    def _show_play_frame(self, index):
        self.order.append("show_frame")

    def _update_frame_info(self):
        pass

    def _update_onion(self):
        pass

    def log(self, message):
        self.order.append("log")

    def after(self, ms, cb):
        self.order.append(("after", ms))
        return "timer"

    def _play_tick(self):
        pass


class ZoomPlaybackTest(unittest.TestCase):
    def test_fit_view_happens_before_fit_check(self):
        # 未勾选「保持缩放」：放大状态下点播放，先复位视图，再判断适配帧；
        # 复位后不再需要适配帧，直接开始播放，不必等整组 Lanczos。
        app = FakeApp(zoom=1.953, keep_zoom=False)
        app.pending_fit = False
        R.App.start_playback(app)
        self.assertEqual(app.order[0], "fit")
        self.assertLess(app.order.index("fit"), app.order.index("fit_pending"))
        self.assertTrue(app.playing)
        self.assertEqual(app.preview_view.zoom, 1.0)
        self.assertNotIn("schedule_fit", app.order)

    def test_keep_zoom_still_waits_for_fit(self):
        # 勾选「保持缩放」：不能复位视图，放大播放仍先准备适配帧
        app = FakeApp(zoom=1.953, keep_zoom=True)
        app.pending_fit = True
        R.App.start_playback(app)
        self.assertNotIn("fit", app.order)
        self.assertIn("schedule_fit", app.order)
        self.assertFalse(app.playing)
        self.assertTrue(app.play_requested)
        self.assertEqual(app.preview_view.zoom, 1.953)

    def test_play_fit_skipped_while_playing(self):
        # 播放中绝不在后台起 Lanczos 适配线程（会和 Tk 重绘抢 CPU）
        app = FakeApp()
        app.playing = True
        app.play_anim_path = app.current_anim.path
        app._play_fit_after = None
        app.playback_worker = None
        started = []
        orig = R.PlaybackFitWorker
        R.PlaybackFitWorker = lambda *a, **k: started.append(a)
        try:
            R.App._start_play_fit(app)
        finally:
            R.PlaybackFitWorker = orig
        self.assertEqual(started, [])
        self.assertEqual(app.order, [])  # 连 _play_fit_pending 都不必问

    def test_play_fit_starts_when_paused(self):
        app = FakeApp()
        app.playing = False
        app.play_anim_path = app.current_anim.path
        app._play_fit_after = None
        app.playback_worker = None
        import threading
        app.play_fit_stop = threading.Event()
        app.tool = object()
        app.play_paths = ["a.png"]
        app.play_fit_busy_size = None
        app.preview_view = FakePreview(1.953, app)
        app.pending_fit = True
        app._play_display_size = lambda w, h: (640, 586)
        app.cfg = {"cache_dir": str(ROOT)}
        started = []
        orig = R.PlaybackFitWorker

        class FakeWorker:
            def __init__(self, *a, **k):
                started.append(a)

            def start(self):
                started.append("started")

        R.PlaybackFitWorker = FakeWorker
        try:
            R.App._start_play_fit(app)
        finally:
            R.PlaybackFitWorker = orig
        self.assertEqual(len(started), 2)
        self.assertEqual(app.play_fit_busy_size, (640, 586))


if __name__ == "__main__":
    unittest.main()
