"""Regression checks for five exact retained zero-byte interrupted native receipt markers."""
import os
from pathlib import Path
import tempfile
import unittest
import shutil

import audit_historical_empty_start_markers as audit


class HistoricalEmptyStartTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        original = Path(os.environ.get("P196_TEST_FIXTURE_ROOT", Path(__file__).resolve().parents[1]))
        for path, spec in audit.MARKERS.items():
            base = Path(spec.get("base", Path(path).parent.parent))
            for rel in (Path(path), base / "MANIFEST.json", base / spec["failure"]):
                (self.root / rel).parent.mkdir(parents=True, exist_ok=True)
                shutil.copyfile(original / rel, self.root / rel)

    def test_exact_five_markers(self):
        for path in audit.MARKERS:
            self.assertEqual(audit.inspect(path, root=self.root)["status"],
                             "verified-historical-empty-native-receipt-marker")
        self.assertIsNone(audit.inspect("unrelated.json", root=self.root))
        terminal = next(p for p in audit.MARKERS if p.endswith("/binary01_compile.json"))
        self.assertIn("child exit and resource outcomes unknown",
                      audit.inspect(terminal, root=self.root)["note"])

    def test_altered_marker_and_failure_rejected(self):
        path, spec = next(iter(audit.MARKERS.items()))
        marker = self.root / path
        marker.write_bytes(b"{}")
        with self.assertRaises(ValueError):
            audit.inspect(path, root=self.root)
        marker.write_bytes(b"")
        failure = self.root / Path(path).parent.parent / spec["failure"]
        failure.write_bytes(failure.read_bytes() + b"\n")
        with self.assertRaises(ValueError):
            audit.inspect(path, root=self.root)
