"""Actual retained carrier receipt tests, no fabricated provider data."""
import json
import os
from pathlib import Path
import tempfile
import unittest
import shutil

import audit_terminal_provider_custody as audit
from frozen_test_inputs import fixture_root


class TerminalProviderTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        original = fixture_root("terminal-provider-custody")
        self.value = json.loads((original / audit.MANIFEST).read_bytes())
        paths = {audit.MANIFEST}
        for m in self.value["modules"]:
            paths.update([m["source"]["path"], m["object"]["path"], m["existing_result"]["path"]])
            paths.update(x["path"] for x in m["existing_evidence_documents"])
            base = Path(m["source"]["path"]).parents[2]
            paths.update(str(base / x["path"]) for x in m["existing_stage_file_pins"])
            paths.update(str(base / x["receipt"]) for x in m["existing_accepted_stages"]
                         if x["receipt"] is not None)
        for path in paths:
            (self.root / path).parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(original / path, self.root / path)

    def test_actual_exact_four(self):
        rows = []
        result = audit.inspect(audit.MANIFEST, self.value, rows, root=self.root)
        self.assertEqual(result["status"], "inspected", result)
        self.assertTrue(all(r["status"] == "verified" for r in rows))
        self.assertIsNone(audit.inspect("not-provider.json", {}, [], root=self.root))

    def test_altered_provider_rejected(self):
        path = self.root / self.value["modules"][0]["object"]["path"]
        path.write_bytes(path.read_bytes() + b"\n")
        rows = []
        result = audit.inspect(audit.MANIFEST, self.value, rows, root=self.root)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertTrue(any(x["status"] == "digest-mismatch" for x in rows))
