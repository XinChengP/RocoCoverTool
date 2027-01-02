# -*- coding: utf-8 -*-
"""拆出的 cover_utils 模块：可独立导入，且主程序仍按原名导出。"""
from __future__ import annotations

import sys
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
if str(ROOT) not in sys.path:
    sys.path.insert(0, str(ROOT))

import cover_utils as U
import RocoCoverTool as R


class CoverUtilsReexportTest(unittest.TestCase):
    def test_main_reexports_same_objects(self):
        for name in (
            "human_size", "frame_sort_key", "cleanup_cache", "iter_cache_files",
            "onion_cache_path", "playback_cache_dir", "_png_dimensions",
            "CACHE_AUTO_MAX_MB", "CACHE_AUTO_MAX_AGE_DAYS", "CACHE_AUTO_DIRS",
        ):
            self.assertIs(getattr(R, name), getattr(U, name), name)

    def test_human_size_units(self):
        self.assertEqual(U.human_size(0), "0 B")
        self.assertEqual(U.human_size(1023), "1023 B")
        self.assertEqual(U.human_size(1024), "1.0 KB")
        self.assertEqual(U.human_size(3 * 1024 * 1024), "3.0 MB")
        self.assertEqual(U.human_size(2 * 1024 ** 3), "2.0 GB")

    def test_frame_sort_key(self):
        keys = sorted(
            [Path("10.svg"), Path("2.svg"), Path("a.svg"), Path("B.svg")],
            key=U.frame_sort_key,
        )
        self.assertEqual([p.name for p in keys], ["2.svg", "10.svg", "a.svg", "B.svg"])

    def test_module_does_not_import_tkinter(self):
        source = (ROOT / "cover_utils.py").read_text(encoding="utf-8")
        self.assertNotIn("tkinter", source.split('"""', 2)[2])
        self.assertNotIn("import RocoCoverTool", source)

    def test_release_includes_cover_utils(self):
        sys.path.insert(0, str(ROOT / "scripts"))
        import build_release as B
        self.assertIn("cover_utils.py", B.RELEASE_FILES)


if __name__ == "__main__":
    unittest.main()
