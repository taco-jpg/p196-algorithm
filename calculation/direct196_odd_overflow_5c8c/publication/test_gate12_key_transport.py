#!/usr/bin/env python3
"""Integrity regressions for the original-report key transporter; no Lean calls."""
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock
import zipfile

SOURCE = Path(__file__).with_name("import_gate12_keys.py")
SPEC = importlib.util.spec_from_file_location("gate12_key_transport", SOURCE)
T = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(T)


class OriginalKeyIntegrityTests(unittest.TestCase):
    def test_duplicate_json_rejected(self):
        with self.assertRaisesRegex(ValueError, "duplicate JSON"):
            T.strict_json(b'{"module":"first","module":"second"}')

    def test_unattested_computed_key_is_never_accepted(self):
        module = "P196.Example.Unattested"
        with self.assertRaisesRegex(ValueError, "missing original Gate12 acceptance"):
            T.select_existing_keys({module}, {}, {}, {}, lambda _: "a" * 64)

    def test_mismatched_current_object_key_rejected(self):
        module = "P196.Example.Accepted"
        with self.assertRaisesRegex(ValueError, "acceptance key mismatch"):
            T.select_existing_keys({module}, {}, {}, {module: "a" * 64}, lambda _: "b" * 64)

    def test_existing_original_entry_cannot_be_overwritten(self):
        module = "P196.Example.Accepted"
        old = {module: "b" * 64}
        with self.assertRaisesRegex(ValueError, "conflicting original ledger"):
            T.select_existing_keys({module}, old, {}, {module: "a" * 64}, lambda _: "a" * 64)
        self.assertEqual(old, {module: "b" * 64})

    def test_only_original_missing_key_is_proposed(self):
        a, b = "P196.Example.A", "P196.Example.B"
        old = {a: "a" * 64, "unrelated_original": "c" * 64}
        imported, rows = T.select_existing_keys(
            {a, b}, old, {a: "a" * 64}, {b: "b" * 64},
            lambda m: ("a" if m == a else "b") * 64)
        self.assertEqual(imported, {b: "b" * 64})
        self.assertEqual(sum(r["already_in_original_A6_ledger"] for r in rows), 1)
        self.assertEqual(old, {a: "a" * 64, "unrelated_original": "c" * 64})

    def test_missing_A6_original_entry_rejected(self):
        module = "P196.Example.A"
        with self.assertRaisesRegex(ValueError, "missing original A6 ledger entry"):
            T.select_existing_keys({module}, {}, {module: "a" * 64}, {}, lambda _: "a" * 64)

    def report(self):
        return {
            "status": "passed", "errors": [], "source_commit": "accepted",
            "toolchain": T.PINS["toolchain"],
            "verification_script_sha256": T.PINS["protected"]["tools/verify.py"],
            "verification_support_sha256": {
                "lean_source.py": T.PINS["protected"]["tools/lean_source.py"]},
            "allowed_axioms": ["propext", "Quot.sound", "Classical.choice"],
            "requested_build_modules": ["P196.Example.A"],
            "phases": {
                "rules": {"status": "passed", "errors": []},
                "build": {"status": "passed", "returncode": 0, "selected_module_count": 1},
                "kernel_replay": {
                    "status": "passed", "errors": [], "module_count": 1,
                    "requested_replay_count": 1, "accepted_unchanged_count": 0,
                    "incomplete_count": 0,
                    "accepted_module_keys": {"P196.Example.A": "a" * 64}},
                "axioms": {"status": "passed", "errors": []},
            },
        }

    def test_report_requires_every_original_acceptance_phase(self):
        base = self.report()
        self.assertEqual(T.validate_report(base, "accepted", 1, 1, 0),
                         {"P196.Example.A": "a" * 64})
        for phase in ("rules", "build", "kernel_replay", "axioms"):
            with self.subTest(phase=phase):
                bad = copy.deepcopy(base)
                bad["phases"][phase]["status"] = "incomplete"
                with self.assertRaises(ValueError):
                    T.validate_report(bad, "accepted", 1, 1, 0)

    def test_incomplete_or_foreign_report_rejected(self):
        for field in ("incomplete", "source", "policy", "scope"):
            with self.subTest(field=field):
                bad = self.report()
                if field == "incomplete":
                    bad["phases"]["kernel_replay"]["incomplete_count"] = 1
                elif field == "source":
                    bad["source_commit"] = "different"
                elif field == "policy":
                    bad["allowed_axioms"].append("sorryAx")
                else:
                    bad["requested_build_modules"] = []
                with self.assertRaises(ValueError):
                    T.validate_report(bad, "accepted", 1, 1, 0)

    def test_staged_bytes_are_checked_not_assumed_from_receipt(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "object").write_bytes(b"original")
            T.checked_file(root, "object", T.sha(b"original"), 8)
            (root / "object").write_bytes(b"modified")
            with self.assertRaisesRegex(ValueError, "staged file digest"):
                T.checked_file(root, "object", T.sha(b"original"), 8)

    def test_original_evidence_is_never_replaced(self):
        with tempfile.TemporaryDirectory() as tmp:
            p = Path(tmp) / "original.json"
            T.preserve(p, b"original")
            T.preserve(p, b"original")
            with self.assertRaisesRegex(ValueError, "evidence collision"):
                T.preserve(p, b"replacement")
            self.assertEqual(p.read_bytes(), b"original")

    def test_whole_verifier_top_level_is_not_executed(self):
        with tempfile.TemporaryDirectory() as tmp:
            root = Path(tmp)
            (root / "tools").mkdir()
            source = (
                "raise RuntimeError('top-level verifier must not execute')\n"
                "def replay_key(m):\n"
                "    return hashlib.sha256(TOOLCHAIN.encode()).hexdigest()\n"
            )
            # The fixture is pinned just as the real source is pinned.
            path = root / "tools/verify.py"
            path.write_text(source)
            with mock.patch.dict(T.PINS["protected"], {"tools/verify.py": T.sha(source.encode())}):
                fn, _ = T.load_original_replay_key(root)
                self.assertEqual(fn("unused"), T.sha(T.PINS["toolchain"].encode()))

    def test_artifact_extra_member_rejected(self):
        with tempfile.TemporaryDirectory() as tmp:
            archive = Path(tmp) / "report.zip"
            with zipfile.ZipFile(archive, "w") as z:
                z.writestr(T.PINS["gate12_report_member"], b"{}")
                z.writestr("extra.json", b"{}")
            raw = archive.read_bytes()
            with mock.patch.dict(T.PINS, {
                    "gate12_zip_sha256": T.sha(raw), "gate12_zip_bytes": len(raw)}):
                with self.assertRaisesRegex(ValueError, "member set"):
                    T.pinned_gate12_report(archive)


if __name__ == "__main__":
    unittest.main()
