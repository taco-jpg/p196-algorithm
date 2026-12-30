"""Focused frozen earlier000 archive tests on actual retained bytes."""
import json
import os
from pathlib import Path
import shutil
import tempfile
import unittest

import audit_earlier000_second_native as audit
from frozen_test_inputs import fixture_root


class Earlier000NativeTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        original = fixture_root("earlier000-second-native")
        shutil.copytree(original / audit.BASE, self.root / audit.BASE)

    def inspect(self, name=audit.MANIFEST):
        rows = []
        value = json.loads((self.root / audit.MANIFEST).read_bytes())
        return audit.inspect(name, value, rows, root=self.root), rows

    def test_exact_frozen_archive(self):
        result, rows = self.inspect()
        self.assertEqual(result["status"], "inspected", result)
        self.assertEqual(len(rows), 29)
        self.assertEqual(sum(r["status"] == "verified-historical-map" for r in rows), 3)

    def test_missing_or_altered_payload(self):
        path = self.root / audit.BASE / "logs/02_compile.log"
        saved = path.read_bytes()
        path.unlink()
        result, rows = self.inspect()
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertTrue(any(r["status"] == "missing" for r in rows))
        path.write_bytes(saved + b"\n")
        result, rows = self.inspect()
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertTrue(any(r["status"] == "digest-mismatch" for r in rows))

    def test_altered_manifest_fails(self):
        path = self.root / audit.MANIFEST
        path.write_bytes(path.read_bytes() + b"\n")
        self.assertEqual(self.inspect()[0]["status"], "needs-schema-review")

    def test_does_not_claim_another_manifest(self):
        self.assertIsNone(self.inspect("other/MANIFEST.json")[0])
