# -*- coding: utf-8 -*-
"""发布打包脚本：版本一致性校验与 zip 清单。"""
from __future__ import annotations

import sys
import tempfile
import unittest
import zipfile
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
for p in (str(ROOT), str(ROOT / "scripts")):
    if p not in sys.path:
        sys.path.insert(0, p)

import build_release as B


class BuildReleaseTest(unittest.TestCase):
    def _fake_root(self, tmp: str, version: str = "0.6.0") -> Path:
        root = Path(tmp)
        (root / "RocoCoverTool.py").write_text(
            f'APP_TITLE = "x"\nAPP_VERSION = "{version}"\n', encoding="utf-8")
        for name in B.RELEASE_FILES:
            if name != "RocoCoverTool.py":
                (root / name).write_bytes(("data:" + name).encode("utf-8"))
        return root

    def test_read_app_version(self):
        self.assertEqual(B.read_app_version('APP_VERSION = "1.2.3"\n'), "1.2.3")
        self.assertIsNone(B.read_app_version("APP_VERSION = '1.2.3'\n"))

    def test_build_ok(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self._fake_root(tmp)
            out = root / "dist"
            zip_path = B.build_release("v0.6.0", root, out)
            self.assertEqual(zip_path.name, "RocoCoverTool-v0.6.0.zip")
            with zipfile.ZipFile(zip_path) as zf:
                self.assertEqual(zf.namelist(), B.RELEASE_FILES)
                self.assertIn('APP_VERSION = "0.6.0"', zf.read("RocoCoverTool.py").decode("utf-8"))

    def test_version_mismatch_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self._fake_root(tmp, version="0.5.0")
            with self.assertRaises(SystemExit):
                B.build_release("v0.6.0", root, root / "dist")
            self.assertFalse((root / "dist" / "RocoCoverTool-v0.6.0.zip").exists())

    def test_missing_file_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self._fake_root(tmp)
            (root / "README.md").unlink()
            with self.assertRaises(SystemExit):
                B.build_release("v0.6.0", root, root / "dist")

    def test_bad_tag_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = self._fake_root(tmp)
            with self.assertRaises(SystemExit):
                B.build_release("release-1", root, root / "dist")


if __name__ == "__main__":
    unittest.main()
