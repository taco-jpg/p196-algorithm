#!/usr/bin/env python3
"""The legacy preparation entry point delegates to one canonical implementation."""
import contextlib
import io
from pathlib import Path
import sys
import tempfile
import unittest
from unittest.mock import patch

sys.path.insert(0, str(Path(__file__).resolve().parent))
import prepare_archive_audit as prep


class PreparationCompatibilityTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="p196-archive-compatibility-")
        self.addCleanup(self.temp.cleanup)
        self.base = Path(self.temp.name)
        self.root = self.base / "repository"
        self.root.mkdir()
        self.archive = self.root / "archive.zip"
        self.work = self.base / "prepared"
        self.patch_root = patch.object(prep.verify_archive, "ROOT", self.root)
        self.patch_root.start()
        self.addCleanup(self.patch_root.stop)

    def invoke(self, *arguments):
        with patch.object(sys, "argv", ["prepare_archive_audit.py", "--archive", str(self.archive), *map(str, arguments)]):
            with contextlib.redirect_stdout(io.StringIO()) as output, contextlib.redirect_stderr(io.StringIO()):
                status = prep.main()
        return status, output.getvalue()

    def test_plan_uses_canonical_inspection_without_preparation(self):
        with patch.object(prep.verify_archive, "plan", return_value={"status": "plan-only"}) as plan, patch.object(prep.verify_archive, "prepare") as prepare:
            status, output = self.invoke("--plan")
        self.assertEqual(status, 0)
        self.assertIn("plan-only", output)
        plan.assert_called_once_with(self.archive)
        prepare.assert_not_called()
        self.assertFalse(self.work.exists())

    def test_preparation_delegates_without_starting_a_build(self):
        manifest = {"archive_lean_members": 1, "active_dependency_modules": 1,
                    "archive_final_theorems": 2, "status": "prepared-only"}
        with patch.object(prep.verify_archive, "prepare", return_value=manifest) as prepare:
            status, output = self.invoke(self.work)
        prepare.assert_called_once_with(self.archive, self.work)
        self.assertEqual(status, 0)
        self.assertIn("No Lean compilation", output)
        self.assertIn("archive-preparation.json", output)

    def test_existing_and_in_repository_destinations_are_rejected(self):
        for destination in (self.base, self.root / "unsafe"):
            with self.subTest(destination=destination), patch.object(prep.verify_archive, "prepare") as prepare:
                with self.assertRaises(SystemExit):
                    self.invoke(destination)
                prepare.assert_not_called()


if __name__ == "__main__":
    unittest.main()
