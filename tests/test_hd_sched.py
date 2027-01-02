# -*- coding: utf-8 -*-
"""高清预览调度节流：首个缩放事件立即排程，不重复排程，播放时不排程。"""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import RocoCoverTool as R


def _request_hd_preview(self):
    pass


class FakeApp:
    playing = False
    hd_after = None
    _request_hd_preview = _request_hd_preview

    def __init__(self):
        self.calls = []

    def after(self, ms, cb):
        self.calls.append((ms, cb.__name__))
        self.hd_after = "timer"
        return "timer"


class HdScheduleTest(unittest.TestCase):
    def test_first_event_schedules_once(self):
        app = FakeApp()
        R.App._schedule_hd_preview(app)
        R.App._schedule_hd_preview(app)
        self.assertEqual(app.calls, [(20, "_request_hd_preview")])

    def test_reschedules_after_timer_fires(self):
        app = FakeApp()
        R.App._schedule_hd_preview(app)
        app.hd_after = None
        R.App._schedule_hd_preview(app)
        self.assertEqual(len(app.calls), 2)

    def test_playing_never_schedules(self):
        app = FakeApp()
        app.playing = True
        R.App._schedule_hd_preview(app)
        self.assertEqual(app.calls, [])


if __name__ == "__main__":
    unittest.main()
