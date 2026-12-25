"""Keep translated checkpoint prose separate from source and receipt acceptance."""

import copy
import gzip
import hashlib
import io
import json
from pathlib import Path
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import audit_checkpoints


class DocumentationTranslationProvenanceTests(unittest.TestCase):
    SIDECAR = "docs/audit/documentation_translation_provenance.json"
    ARCHIVE = "docs/audit/history/documentation-originals.tar.gz"
    PREFIX = "research/checkpoints/documentation-fixture"
    MANIFEST = PREFIX + "/manifest.json"
    DOCUMENT = PREFIX + "/README.md"
    ORIGINAL = b"# Checkpoint\nOriginal scoped documentation.\n"
    CURRENT = b"# Checkpoint\nEnglish reading copy of the scoped documentation.\n"

    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="p196-document-provenance-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        subprocess.run(["git", "init", "-q", str(self.root)], check=True)
        self.payloads = {
            "README.md": self.ORIGINAL,
            "OTHER.md": b"Unchanged and unbound documentation.\n",
            "Source.lean.txt": b"-- unchanged retained source\n",
            "verification/receipt.json": b'{"status": "pending"}\n',
        }
        for path, raw in self.payloads.items():
            self.put(self.PREFIX + "/" + path, raw)
        manifest = {"status": "UNCOMPILED_DRAFT", "files": {
            path: self.identity(raw) for path, raw in self.payloads.items()}}
        manifest_raw = (json.dumps(manifest, indent=2) + "\n").encode()
        self.put(self.MANIFEST, manifest_raw)
        self.put(self.DOCUMENT, self.CURRENT)
        self.value = {
            "schema_version": 1,
            "source_commit": "2e2c3125be9db7d813c7f10d55c2db8d5907b38f",
            "archive": {"path": self.ARCHIVE},
            "documents": {
                self.DOCUMENT: {
                    "archive_member": self.DOCUMENT,
                    "original": {**self.identity(self.ORIGINAL),
                                 "git_blob_sha1": self.blob(self.ORIGINAL)},
                    "current": self.identity(self.CURRENT),
                    "manifests": {self.MANIFEST: {
                        "sha256": self.digest(manifest_raw),
                        "git_blob_sha1": self.blob(manifest_raw)}}}}}
        self.pack([(self.DOCUMENT, self.ORIGINAL)])

    @staticmethod
    def digest(raw):
        return hashlib.sha256(raw).hexdigest()

    @staticmethod
    def blob(raw):
        return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

    @classmethod
    def identity(cls, raw):
        return {"sha256": cls.digest(raw), "bytes": len(raw)}

    def put(self, relative, raw):
        path = self.root / relative
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    def save(self):
        self.put(self.SIDECAR, (json.dumps(self.value, indent=2) + "\n").encode())

    def pack(self, entries):
        buffer = io.BytesIO()
        with tarfile.open(fileobj=buffer, mode="w") as archive:
            for name, raw in entries:
                info = tarfile.TarInfo(name)
                if isinstance(raw, tuple):
                    info.type, info.linkname = raw
                    archive.addfile(info)
                else:
                    info.size = len(raw)
                    archive.addfile(info, io.BytesIO(raw))
        raw = gzip.compress(buffer.getvalue(), mtime=0)
        self.put(self.ARCHIVE, raw)
        self.value["archive"] = {"path": self.ARCHIVE, **self.identity(raw)}
        self.save()

    def load(self):
        return audit_checkpoints.DocumentationTranslationProvenance(self.root)

    def row(self, **changes):
        result = {
            "manifest": self.MANIFEST, "declared_path": "README.md",
            "resolved_path": self.DOCUMENT, "role": "file", "status": "digest-mismatch",
            "expected_sha256": self.digest(self.ORIGINAL), "expected_bytes": len(self.ORIGINAL),
            "actual_sha256": self.digest(self.CURRENT), "bytes": len(self.CURRENT),
        }
        result.update(changes)
        return result

    def assert_failed(self):
        provenance = self.load()
        self.assertEqual(provenance.report["status"], "failed", provenance.report)
        self.assertTrue(provenance.report.get("error"))
        self.assertFalse(provenance.originals)
        self.assertFalse(provenance.report["compiler_acceptance_claimed"])
        self.assertFalse(provenance.report["canonical_acceptance_claimed"])
        row = self.row()
        self.assertIsNone(provenance.historical_bytes(row, self.root / self.DOCUMENT, self.CURRENT))
        self.assertEqual(row["status"], "digest-mismatch")

    def audit(self):
        with patch.object(audit_checkpoints, "ROOT", self.root), \
                patch.object(audit_checkpoints, "DATA", self.root / "docs/audit"):
            return audit_checkpoints.run()

    def test_exact_original_and_current_are_reported_separately_without_acceptance(self):
        provenance = self.load()
        self.assertEqual(provenance.report["status"], "verified-archive-provenance", provenance.report)
        self.assertFalse(provenance.report["compiler_acceptance_claimed"])
        self.assertFalse(provenance.report["canonical_acceptance_claimed"])
        self.assertEqual(provenance.originals, {self.DOCUMENT: self.ORIGINAL})
        self.assertEqual(provenance.documents, self.value["documents"])
        row = self.row(expected_git_blob_sha1=self.blob(self.ORIGINAL))
        saved = provenance.historical_bytes(row, self.root / self.DOCUMENT, self.CURRENT)
        self.assertEqual(saved, self.ORIGINAL)
        self.assertEqual(row["status"], "verified-historical-documentation")
        self.assertEqual((row["actual_sha256"], row["bytes"]),
                         (self.digest(self.CURRENT), len(self.CURRENT)))
        self.assertEqual((row["snapshot_sha256"], row["snapshot_bytes"], row["snapshot_git_blob_sha1"]),
                         (self.digest(self.ORIGINAL), len(self.ORIGINAL), self.blob(self.ORIGINAL)))
        self.assertEqual(row["archive_path"], self.ARCHIVE)
        self.assertEqual(row["archive_member"], self.DOCUMENT)
        self.assertEqual(row["archive_sha256"], self.value["archive"]["sha256"])
        self.assertEqual(row["recorded_source_commit"], self.value["source_commit"])
        self.assertEqual(row["provenance_path"], self.SIDECAR)
        self.assertFalse(row["compiler_acceptance_claimed"])
        self.assertFalse(row["canonical_acceptance_claimed"])

    def test_each_original_current_and_manifest_identity_is_independently_required(self):
        original = copy.deepcopy(self.value)
        changes = [
            ("original", "sha256", "0" * 64),
            ("original", "git_blob_sha1", "0" * 40),
            ("original", "bytes", len(self.ORIGINAL) + 1),
            ("current", "sha256", "0" * 64),
            ("current", "bytes", len(self.CURRENT) + 1),
            ("manifest", "sha256", "0" * 64),
            ("manifest", "git_blob_sha1", "0" * 40),
        ]
        for section, key, bad in changes:
            with self.subTest(section=section, key=key):
                self.value = copy.deepcopy(original)
                document = self.value["documents"][self.DOCUMENT]
                target = document["manifests"][self.MANIFEST] if section == "manifest" else document[section]
                target[key] = bad
                self.save()
                self.assert_failed()

    def test_missing_or_changed_bound_files_fail_before_any_original_is_available(self):
        for relative in (self.DOCUMENT, self.MANIFEST, self.ARCHIVE):
            path = self.root / relative
            raw = path.read_bytes()
            for missing in (True, False):
                with self.subTest(path=relative, missing=missing):
                    try:
                        if missing:
                            path.unlink()
                        else:
                            path.write_bytes(raw + b" ")
                        self.assert_failed()
                    finally:
                        path.write_bytes(raw)

    def test_declared_digest_size_and_git_blob_must_match_the_archived_original(self):
        provenance = self.load()
        for changes in ({"expected_sha256": None}, {"expected_sha256": "0" * 64},
                        {"expected_bytes": len(self.ORIGINAL) + 1},
                        {"expected_bytes": True}, {"expected_git_blob_sha1": "0" * 40}):
            with self.subTest(changes=changes):
                row = self.row(**changes)
                self.assertIsNone(provenance.historical_bytes(row, self.root / self.DOCUMENT, self.CURRENT))
                self.assertEqual(row["status"], "digest-mismatch")
        row = self.row()
        row.pop("expected_bytes")
        self.assertEqual(provenance.historical_bytes(row, self.root / self.DOCUMENT, self.CURRENT), self.ORIGINAL)

    def test_unlisted_document_or_manifest_cannot_inherit_another_binding(self):
        provenance = self.load()
        other = self.PREFIX + "/OTHER.md"
        self.put(other, self.CURRENT)
        other_manifest = self.PREFIX + "/other_manifest.json"
        self.put(other_manifest, (self.root / self.MANIFEST).read_bytes())
        for row, path in ((self.row(resolved_path=other), self.root / other),
                          (self.row(manifest=other_manifest), self.root / self.DOCUMENT)):
            with self.subTest(path=str(path), manifest=row["manifest"]):
                self.assertIsNone(provenance.historical_bytes(row, path, self.CURRENT))
                self.assertEqual(row["status"], "digest-mismatch")

    def test_document_roles_are_explicit_and_proof_receipt_roles_remain_strict(self):
        provenance = self.load()
        eligible = ("file", "source", "transported-file", "retained-checkpoint-file",
                    "additive-compatibility-map", "historical-checkpoint-document")
        for role in eligible:
            with self.subTest(role=role):
                row = self.row(role=role)
                self.assertEqual(provenance.historical_bytes(row, self.root / self.DOCUMENT, self.CURRENT),
                                 self.ORIGINAL)
        ineligible = ("canonical-intake-source", "canonical-positive-source", "intake-source",
                      "named-source:proof", "generated-source", "retained-draft-source",
                      "frozen-input", "recorded-registry", "retained-local-receipt",
                      "historical-local-receipt", "original-negative-generator", "unknown")
        for role in ineligible:
            with self.subTest(role=role):
                row = self.row(role=role)
                self.assertIsNone(provenance.historical_bytes(row, self.root / self.DOCUMENT, self.CURRENT))
                self.assertEqual(row["status"], "digest-mismatch")

    def test_non_markdown_sidecar_entries_are_never_documentation_exceptions(self):
        original = copy.deepcopy(self.value)
        for suffix in ("Source.lean", "Source.lean.txt", "data.json", "receipt.log", "object.olean"):
            with self.subTest(suffix=suffix):
                self.value = copy.deepcopy(original)
                path = self.PREFIX + "/" + suffix
                document = self.value["documents"].pop(self.DOCUMENT)
                document["archive_member"] = path
                self.value["documents"][path] = document
                self.put(path, self.CURRENT)
                self.pack([(path, self.ORIGINAL)])
                self.assert_failed()

    def test_archive_digest_and_size_are_bound_independently(self):
        original = copy.deepcopy(self.value)
        for key, bad in (("sha256", "0" * 64), ("bytes", self.value["archive"]["bytes"] + 1)):
            with self.subTest(key=key):
                self.value = copy.deepcopy(original)
                self.value["archive"][key] = bad
                self.save()
                self.assert_failed()

    def test_rebound_archive_cannot_change_original_member_bytes_or_coverage(self):
        cases = [[], [(self.DOCUMENT, self.ORIGINAL + b" ")],
                 [(self.DOCUMENT, self.ORIGINAL), (self.DOCUMENT, self.ORIGINAL)],
                 [(self.DOCUMENT, self.ORIGINAL), (self.PREFIX + "/EXTRA.md", b"extra\n")]]
        for number, entries in enumerate(cases):
            with self.subTest(case=number):
                self.pack(entries)
                self.assert_failed()

    def test_archive_nonregular_and_unsafe_members_are_rejected(self):
        cases = [
            [(self.DOCUMENT, (tarfile.SYMTYPE, "OTHER.md"))],
            [(self.DOCUMENT, (tarfile.LNKTYPE, "OTHER.md"))],
            [(self.DOCUMENT, (tarfile.DIRTYPE, ""))],
            [(self.DOCUMENT, self.ORIGINAL), ("../escape.md", b"escape\n")],
            [(self.DOCUMENT, self.ORIGINAL), ("/absolute.md", b"absolute\n")],
        ]
        for number, entries in enumerate(cases):
            with self.subTest(case=number):
                self.pack(entries)
                self.assert_failed()

    def test_unsafe_sidecar_paths_and_wrong_archive_member_are_rejected(self):
        original = copy.deepcopy(self.value)
        for path in ("../README.md", "/README.md", self.PREFIX + "/./README.md", "bad\\README.md"):
            with self.subTest(path=path):
                self.value = copy.deepcopy(original)
                self.value["documents"][path] = self.value["documents"].pop(self.DOCUMENT)
                self.save()
                self.assert_failed()
        self.value = copy.deepcopy(original)
        self.value["documents"][self.DOCUMENT]["archive_member"] = self.PREFIX + "/OTHER.md"
        self.save()
        self.assert_failed()

    def test_symlink_files_and_ancestors_cannot_supply_bound_bytes(self):
        for relative in (self.DOCUMENT, self.MANIFEST, self.ARCHIVE, self.SIDECAR, self.PREFIX):
            with self.subTest(path=relative):
                path = self.root / relative
                retained = path.with_name(path.name + ".retained")
                path.rename(retained)
                path.symlink_to(retained, target_is_directory=retained.is_dir())
                try:
                    self.assert_failed()
                finally:
                    path.unlink()
                    retained.rename(path)

    def test_malformed_json_duplicate_keys_schema_and_boolean_sizes_fail_closed(self):
        original = copy.deepcopy(self.value)
        duplicate = json.dumps(original).replace('"schema_version": 1,',
                                                 '"schema_version": 1, "schema_version": 1,', 1).encode()
        for raw in (b"{", b"[]", duplicate):
            with self.subTest(raw=raw[:80]):
                self.put(self.SIDECAR, raw)
                self.assert_failed()
        for section in ("archive", "original", "current"):
            with self.subTest(section=section):
                self.value = copy.deepcopy(original)
                target = self.value["archive"] if section == "archive" else self.value["documents"][self.DOCUMENT][section]
                target["bytes"] = True
                self.save()
                self.assert_failed()
        for key, bad in (("schema_version", True), ("schema_version", 2), ("source_commit", "g" * 40)):
            with self.subTest(key=key, bad=bad):
                self.value = copy.deepcopy(original)
                self.value[key] = bad
                self.save()
                self.assert_failed()

    def test_archive_expansion_and_inventory_bounds_are_enforced(self):
        limits = (("MAX_ARCHIVE_BYTES", self.value["archive"]["bytes"] - 1),
                  ("MAX_EXPANDED_BYTES", len(self.ORIGINAL) - 1),
                  ("MAX_DOCUMENT_BYTES", len(self.ORIGINAL) - 1), ("MAX_DOCUMENTS", 0))
        for constant, value in limits:
            with self.subTest(constant=constant), \
                    patch.object(audit_checkpoints.DocumentationTranslationProvenance, constant, value):
                self.assert_failed()

    def test_validation_does_not_authorize_later_manifest_or_current_byte_changes(self):
        provenance = self.load()
        changed = self.CURRENT + b"Later edit.\n"
        self.put(self.DOCUMENT, changed)
        row = self.row(actual_sha256=self.digest(changed), bytes=len(changed))
        self.assertIsNone(provenance.historical_bytes(row, self.root / self.DOCUMENT, changed))
        self.put(self.DOCUMENT, self.CURRENT)
        manifest = self.root / self.MANIFEST
        manifest.write_bytes(manifest.read_bytes() + b" ")
        self.assertIsNone(provenance.historical_bytes(self.row(), self.root / self.DOCUMENT, self.CURRENT))

    def test_absent_provenance_keeps_the_original_current_byte_contract(self):
        (self.root / self.SIDECAR).unlink()
        provenance = self.load()
        self.assertEqual(provenance.report["status"], "absent")
        self.assertFalse(provenance.originals)
        self.assertIsNone(provenance.historical_bytes(self.row(), self.root / self.DOCUMENT, self.CURRENT))
        result = self.audit()
        self.assertGreater(result["failure_count"], 0)
        row = next(row for row in result["records"] if row["declared_path"] == "README.md")
        self.assertEqual(row["status"], "digest-mismatch")

    def test_dangling_sidecar_or_ancestor_symlink_is_not_treated_as_absent(self):
        for relative in (self.SIDECAR, "docs/audit"):
            with self.subTest(path=relative):
                path = self.root / relative
                retained = path.with_name(path.name + ".retained")
                path.rename(retained)
                path.symlink_to(path.with_name(path.name + ".missing"))
                try:
                    self.assert_failed()
                finally:
                    path.unlink()
                    retained.rename(path)

    def test_full_audit_uses_exact_document_history_and_checks_current_payloads(self):
        result = self.audit()
        self.assertEqual(result["failure_count"], 0, result)
        self.assertEqual(result["documentation_translation_provenance"]["status"], "verified-archive-provenance")
        self.assertEqual(result["status_counts"], {"verified": 3, "verified-historical-documentation": 1})
        for relative in ("Source.lean.txt", "verification/receipt.json", "OTHER.md"):
            path = self.root / self.PREFIX / relative
            raw = path.read_bytes()
            try:
                path.write_bytes(raw + b" ")
                result = self.audit()
                self.assertGreater(result["failure_count"], 0)
                row = next(row for row in result["records"] if row["declared_path"] == relative)
                self.assertEqual(row["status"], "digest-mismatch")
                self.assertNotIn("snapshot_sha256", row)
            finally:
                path.write_bytes(raw)

    def test_full_audit_reports_invalid_provenance_as_a_failure(self):
        self.value["archive"]["sha256"] = "0" * 64
        self.save()
        result = self.audit()
        self.assertGreater(result["failure_count"], 0)
        self.assertEqual(result["documentation_translation_provenance"]["status"], "failed")
        self.assertFalse(any(row["status"] == "verified-historical-documentation" for row in result["records"]))

    def test_resolved_parent_declaration_is_allowed_only_inside_the_repository(self):
        name = self.PREFIX + "/nested/manifest.json"
        raw = json.dumps({"files": {"../README.md": self.identity(self.ORIGINAL)}}).encode()
        self.put(name, raw)
        self.value["documents"][self.DOCUMENT]["manifests"][name] = {
            "sha256": self.digest(raw), "git_blob_sha1": self.blob(raw)}
        self.save()
        result = self.audit()
        self.assertEqual(result["failure_count"], 0, result)
        row = next(row for row in result["records"] if row["manifest"] == name)
        self.assertEqual(row["declared_path"], "../README.md")
        self.assertEqual(row["status"], "verified-historical-documentation")
        outside = self.root.parent / (self.root.name + "-outside.md")
        outside.write_bytes(self.CURRENT)
        self.addCleanup(outside.unlink)
        self.assertIsNone(self.load().historical_bytes(self.row(), outside, self.CURRENT))

    def test_packet_reader_returns_original_prose_but_rejects_changed_source(self):
        rows = []
        packet = audit_checkpoints._SXPacket(self.root, self.MANIFEST, rows, [], provenance=self.load())
        raw = packet.read("README.md", self.digest(self.ORIGINAL), len(self.ORIGINAL))
        self.assertEqual(raw, self.ORIGINAL)
        self.assertEqual(rows[-1]["status"], "verified-historical-documentation")
        self.put(self.PREFIX + "/Source.lean.txt", b"-- changed source\n")
        with self.assertRaises(ValueError):
            packet.read("Source.lean.txt", self.digest(self.payloads["Source.lean.txt"]))
        self.assertEqual(rows[-1]["status"], "digest-mismatch")

    def test_generated_tsv_names_exact_archive_member_and_original_digest(self):
        result = self.audit()
        with patch.object(audit_checkpoints, "run", return_value=result), \
                patch.object(audit_checkpoints, "DATA", self.root / "docs/audit"), \
                patch("sys.argv", ["audit_checkpoints.py", "--write"]), \
                patch("sys.stdout", new_callable=io.StringIO):
            self.assertEqual(audit_checkpoints.main(), 0)
        report = json.loads((self.root / "docs/audit/checkpoint_audit.json").read_text())
        row = next(row for row in report["records"] if row["status"] == "verified-historical-documentation")
        self.assertEqual(row["actual_sha256"], self.digest(self.CURRENT))
        body = (self.root / "docs/audit/frozen_source_map.tsv").read_text()
        rows = list(audit_checkpoints.csv.DictReader(io.StringIO(body), delimiter="\t"))
        self.assertEqual(len(rows), 1)
        self.assertEqual(rows[0]["resolved_path"], self.ARCHIVE + "!" + self.DOCUMENT)
        self.assertEqual(rows[0]["sha256"], self.digest(self.ORIGINAL))
        self.assertEqual(rows[0]["status"], "verified-historical-documentation")


if __name__ == "__main__":
    unittest.main()
