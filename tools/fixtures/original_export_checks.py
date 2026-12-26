"""Test the A6 metadata adapter without Lean or production-key synthesis.

Temporary fixtures replace production pins only inside the tests. The original
read-only restore validator is copied byte-for-byte into each isolated root.
"""
import copy
import hashlib
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import warnings
import zipfile
import audit_a85_export as adapter


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def encode(value):
    return (json.dumps(value, sort_keys=True) + "\n").encode()


def zipped(items):
    output = io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_DEFLATED) as archive:
            for name, raw in items:
                archive.writestr(name, raw)
    return output.getvalue()


class ExactA6ArchiveTests(unittest.TestCase):
    def setUp(self):
        self.directory = tempfile.TemporaryDirectory()
        self.addCleanup(self.directory.cleanup)
        self.root = Path(self.directory.name)
        self.binding = copy.deepcopy(adapter.BINDING)
        self.binding.update(source_count=1, file_count=3, selected_count=1)
        repository = Path(__file__).resolve().parents[1]
        helper = (repository / self.binding["helper_path"]).read_bytes()
        self.assertEqual(sha(helper), adapter.BINDING["helper_sha256"])
        self.put(self.binding["helper_path"], helper)
        self.source = b"-- synthetic metadata fixture, not a Lean proof\n"
        self.stem = "lean/P196/MetadataFixture"
        self.put(self.stem + ".lean", self.source)
        self.protected = {"tools/verify.py": b"fixture protected input\n"}
        for name, raw in self.protected.items():
            self.put(name, raw)
        self.files = [(self.stem + ".lean", self.source),
                      (self.stem + ".olean", b"fixture object bytes"),
                      (self.stem + ".trace", b"fixture trace bytes")]
        self.manifest = {
            "source_commit": "fixture-source", "run_id": 1, "run_attempt": 1,
            "source_closure_complete": True, "object_closure_complete": True,
            "missing_sources": [], "missing_objects": [], "module_count": 1,
            "modules": [{
                "module": "P196.MetadataFixture", "source_sha256": sha(self.source),
                "files": [{"path": name, "bytes": len(raw), "sha256": sha(raw)}
                          for name, raw in self.files],
                "selected_by_report": True, "verification_status": "fixture only",
                "reported_kernel_key": "fixture-key",
            }],
        }
        self.report = {
            "status": "passed", "errors": [], "source_commit": "fixture-source",
            "phases": {name: {"status": "passed"}
                       for name in ("rules", "build", "kernel_replay", "axioms")},
        }
        self.report["phases"]["kernel_replay"]["accepted_module_keys"] = {
            "P196.MetadataFixture": "fixture-key"}
        self.ledger = encode({"P196.MetadataFixture": "fixture-key"})
        self.repack()

    def put(self, relative, raw):
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    def repack(self, *, extra=(), omit=()):
        manifest = encode(self.manifest)
        report = encode(self.report)
        ledger_binding = encode({
            "status": "EXACT_OFFICIAL_LEDGER_COPY", "entries_created_or_modified": False,
            "source_commit": "fixture-source", "run_id": 1,
            "ledger_sha256": sha(self.ledger), "report_sha256": sha(report),
            "accepted_selected_modules": 1,
        })
        items = [("manifest.json", manifest), ("verification.json", report),
                 ("native_replay_ledger_binding.json", ledger_binding),
                 ("kernel-replay-ok.json", self.ledger)] + self.files
        inner = zipped([(name, raw) for name, raw in items if name not in omit] + list(extra))
        pins = {
            "source_commit": "fixture-source", "run_id": 1, "run_attempt": 1,
            "artifact_id": 1, "selected_modules": 1, "zip_sha256": sha(inner),
            "manifest_sha256": sha(manifest), "report_sha256": sha(report),
            "binding_sha256": sha(ledger_binding), "ledger_sha256": sha(self.ledger),
            "protected_sha256": {name: sha(raw) for name, raw in self.protected.items()},
        }
        pin_raw = encode(pins)
        outer = zipped([(self.binding["inner_member"], inner)])
        self.binding.update(
            manifest_sha256=sha(manifest), pins_sha256=sha(pin_raw),
            outer_sha256=sha(outer), outer_bytes=len(outer), inner_bytes=len(inner))
        self.put(self.binding["manifest_path"], manifest)
        self.put(self.binding["pins_path"], pin_raw)
        self.put(self.binding["outer_path"], outer)

    def inspect(self, value=None):
        records = []
        with patch.object(adapter, "BINDING", self.binding):
            result = adapter.inspect_a85_export(
                self.binding["manifest_path"],
                self.manifest if value is None else value, records, root=self.root)
        return result, records

    def assert_rejected(self):
        result, records = self.inspect()
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertTrue(result["errors"])
        self.assertEqual(records, [])

    def test_exact_fixture_is_read_only_and_retains_historical_scope(self):
        before = {p.relative_to(self.root).as_posix(): sha(p.read_bytes())
                  for p in self.root.rglob("*") if p.is_file()}
        result, records = self.inspect()
        after = {p.relative_to(self.root).as_posix(): sha(p.read_bytes())
                 for p in self.root.rglob("*") if p.is_file()}
        self.assertEqual(before, after)
        self.assertFalse((self.root / "lean/.lake").exists())
        self.assertEqual(result["status"], "inspected-archive-metadata")
        self.assertEqual(len(records), 3)
        self.assertTrue(all(row["original_selected_by_report"] for row in records))
        self.assertFalse(result["compiler_acceptance_claimed"])
        self.assertFalse(result["canonical_acceptance_claimed"])
        self.assertFalse(result["ledger_entries_created_or_modified"])

    def test_only_the_exact_path_is_recognized(self):
        self.assertIsNone(adapter.inspect_a85_export("other/manifest.json", {}, [], root=self.root))

    def test_changed_manifest_or_parsed_value_is_rejected(self):
        result, records = self.inspect({"different": True})
        self.assertEqual(result["status"], "needs-schema-review")
        self.assertEqual(records, [])
        self.put(self.binding["manifest_path"], encode({"different": True}))
        self.assert_rejected()

    def test_changed_archive_pins_or_helper_is_rejected(self):
        for field in ("outer_path", "pins_path", "helper_path"):
            with self.subTest(field=field):
                path = self.root / self.binding[field]
                original = path.read_bytes()
                path.write_bytes(original + b"changed")
                self.assert_rejected()
                path.write_bytes(original)

    def test_changed_current_source_or_protected_input_is_rejected(self):
        for name in (self.stem + ".lean", "tools/verify.py"):
            with self.subTest(path=name):
                path = self.root / name
                original = path.read_bytes()
                path.write_bytes(original + b"changed")
                self.assert_rejected()
                path.write_bytes(original)

    def test_duplicate_and_missing_inner_payloads_fail_original_validator(self):
        self.repack(extra=[self.files[0]])
        self.assert_rejected()
        self.repack(omit=[self.stem + ".olean"])
        self.assert_rejected()

    def test_report_ledger_disagreement_fails_original_validator(self):
        self.ledger = encode({"P196.MetadataFixture": "different-fixture-key"})
        self.repack()
        self.assert_rejected()

    def test_changed_declared_payload_fails_original_validator(self):
        self.files[1] = (self.stem + ".olean", b"changed fixture bytes")
        self.repack()
        self.assert_rejected()


if __name__ == "__main__":
    unittest.main()
