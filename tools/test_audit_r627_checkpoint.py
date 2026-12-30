"""Regression tests for the exact frozen r627 checkpoint gate."""
import json
from pathlib import Path
import shutil
import tempfile
import unittest

import audit_r627_checkpoint as r627


class R627Tests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        original_root = Path(__file__).resolve().parents[1]
        archive = self.root / r627.BASE
        # Copy the retained packet and all prior declared file targets. This
        # tests the genuine archived bytes, not an invented passing manifest.
        shutil.copytree(original_root / r627.PACKET, self.root / r627.PACKET)
        original = original_root / r627.ORIGINAL
        dest = self.root / r627.ORIGINAL
        dest.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(original, dest)
        old = json.loads(original.read_bytes())
        for target in old["files"]:
            source = (original.parent / target).resolve()
            target_path = self.root / source.relative_to(original_root)
            target_path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(source, target_path)

    def audit(self, name):
        rows = []
        value = json.loads((self.root / name).read_bytes())
        result = r627.inspect(name, value, rows, root=self.root)
        return result, rows

    def test_exact_packet_and_relocated_prior(self):
        result, rows = self.audit(r627.PREVIOUS)
        self.assertEqual(result["status"], "inspected", result)
        mapped = [row for row in rows if row["role"] == "historical-r627-relative-base"]
        self.assertEqual(len(mapped), 56)
        self.assertTrue(all(row["status"] == "verified-historical-map" for row in mapped))
        self.assertEqual(sum(not row["declared_path"].startswith("../") for row in mapped), 26)
        result, rows = self.audit(r627.NEW)
        self.assertEqual(result["status"], "inspected", result)
        self.assertTrue(all(row["status"].startswith("verified") for row in rows))

    def test_missing_original_relative_payload_fails(self):
        (self.root / r627.BASE / "evidence/AdaptiveWidth.log").unlink()
        result, rows = self.audit(r627.PREVIOUS)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertTrue(any(row["status"] == "missing" for row in rows))

    def test_altered_original_relative_payload_fails(self):
        path = self.root / r627.BASE / "evidence/AdaptiveWidth.log"
        path.write_bytes(path.read_bytes() + b"\n")
        result, rows = self.audit(r627.PREVIOUS)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertTrue(any(row["status"] == "digest-mismatch" for row in rows))

    def test_altered_copied_manifest_fails(self):
        path = self.root / r627.PREVIOUS
        path.write_bytes(path.read_bytes() + b"\n")
        result, _ = self.audit(r627.PREVIOUS)
        self.assertEqual(result["status"], "needs-schema-review")

    def test_missing_receipt_and_altered_object_fail(self):
        packet = self.root / r627.PACKET
        receipt = packet / "evidence/LowTotals/receipt.json"
        original = receipt.read_bytes()
        receipt.unlink()
        result, rows = self.audit(r627.NEW)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertTrue(any(row["status"] == "missing" for row in rows))
        receipt.write_bytes(original)
        obj = packet / "objects/LowTotals.olean.gz.b64"
        obj.write_bytes(obj.read_bytes() + b"\n")
        result, rows = self.audit(r627.NEW)
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertTrue(any(row["status"] == "digest-mismatch" for row in rows))

    def test_endpoint_semantics_reject_wrong_axioms(self):
        with self.assertRaises(ValueError):
            r627.audit_log(b"'Example' depends on axioms: [sorryAx]\n",
                           {"Example": ["propext"]})

    def test_does_not_claim_other_manifest_names(self):
        self.assertIsNone(r627.inspect("other/manifest.json", {}, [], root=self.root))
