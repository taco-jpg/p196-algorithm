"""Exercise the PR549 aliases against the current strict preservation readers."""
import hashlib
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import unittest
from unittest.mock import patch

import audit_checkpoints as checkpoints
import research_catalog
import source_coverage


class DocumentMoveComposition(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory()
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.old = "reports/LegacyExample.md"
        self.new = "reports/nondecimal/neutral-cycles/example.md"
        self.receipt = self.root / "docs/audit/preservation_changes.json"
        self.receipt.parent.mkdir(parents=True)
        self.write_map(self.old, self.new)
        target = self.root / self.new
        target.parent.mkdir(parents=True)
        target.write_text("# Example\n", encoding="utf-8")

    def write_map(self, old, new):
        self.receipt.write_text(json.dumps({"path_mappings": [
            {"original_prefix": old, "current_prefix": new}
        ]}), encoding="utf-8")

    def test_document_alias_rejects_escaping_and_nonliteral_paths(self):
        for old, new in [
                ("../old.md", self.new), (self.old, "/outside.md"),
                (self.old, "reports//bad.md"), (self.old, "reports/../bad.md"),
                (self.old, "reports/./bad.md"), (self.old, "reports\\bad.md"),
                (self.old, "reports/bad\0.md"), (self.old, None)]:
            with self.subTest(old=old, new=new):
                self.write_map(old, new)
                with self.assertRaisesRegex(ValueError, "Invalid document move path"):
                    source_coverage.document_moves(self.root)

    def test_receipt_cannot_override_the_canonical_map(self):
        canonical = SimpleNamespace(present=True, resolve=lambda path: path)
        with self.assertRaisesRegex(ValueError, "disagrees with canonical preservation"):
            source_coverage.document_moves(self.root, canonical)
        canonical.resolve = lambda path: self.new if path == self.old else path
        self.assertEqual(source_coverage.document_moves(self.root, canonical),
                         {self.old: self.new})

        # The new citation field must leave the legacy reviewed-change coordinate
        # untouched. Use the actual preservation reader and a complete cached
        # one-file baseline tuple; no gate or result is replaced by a mock.
        import audit_preservation
        from physical_migration import PhysicalMigration, git_blob
        reviewed = (self.root / self.new).read_bytes()
        original = b"Earlier uncorrected statement.\n"
        exact = PhysicalMigration(self.root, {
            "schema_version": 1, "base_commit": "0" * 40,
            "moves": [{
                "old_path": self.old, "new_path": self.new,
                "old_blob": git_blob(reviewed), "new_blob": git_blob(reviewed),
                "old_mode": "100644", "new_mode": "100644",
                "reason": "Keep the already reviewed document at its subject path."
            }], "edits": []
        })
        exact._baseline = {self.old: (git_blob(reviewed), "100644", "blob")}
        alias = {"original_prefix": self.old, "current_prefix": self.new,
                 "reason": "Historical citation alias only."}
        receipt = {"path_mappings": [], "document_aliases": [alias],
                   "changes": [{
                       "path": self.old, "current_path": self.old,
                       "original_git_blob": git_blob(original),
                       "current_sha256": hashlib.sha256(reviewed).hexdigest(),
                       "reason": "Retained original review of the corrected statement."
                   }]}
        self.receipt.write_text(json.dumps(receipt), encoding="utf-8")
        self.assertEqual(source_coverage.document_moves(self.root, exact),
                         {self.old: self.new})
        baseline = [{"original_path": self.old, "git_blob_sha1": git_blob(original),
                     "git_mode": "100644"}]
        with patch.object(audit_preservation, "ROOT", self.root):
            errors, counts = audit_preservation.audit(baseline, receipt, exact)
            self.assertEqual(errors, [])
            self.assertEqual(counts["reviewed_edits"], 1)
            wrong = dict(receipt, path_mappings=[alias])
            rejected, _ = audit_preservation.audit(baseline, wrong, exact)
            self.assertIn("Wrong current-path receipt: " + self.old, rejected)
        receipt["document_aliases"] = None
        self.receipt.write_text(json.dumps(receipt), encoding="utf-8")
        with self.assertRaisesRegex(ValueError, "Invalid document alias array"):
            source_coverage.document_moves(self.root, exact)

    def test_assessment_keeps_canonical_alias_once(self):
        audit = self.root / "assessment.md"
        audit.write_text("| LegacyExample | Exact scoped statement |\n", encoding="utf-8")
        canonical = SimpleNamespace(
            present=True,
            resolve=lambda path: self.new if path == self.old else path,
            original_path=lambda path: self.old if path == self.new else path)
        result = source_coverage.import_assessments(
            self.root, [self.root / self.new, audit],
            {"coverage_documents": [audit.name]}, source_coverage.KeyMatcher([]),
            migration=canonical)
        self.assertEqual(set(result), {self.new})
        self.assertEqual(len(result[self.new]), 1)
        self.assertEqual(result[self.new][0]["assessment"], "Exact scoped statement")

    def test_registry_alias_keeps_scope_and_ambiguity_guards(self):
        projects = {"Example": {
            "scope": "Only the named statement in reports/LegacyExample.md.",
            "origin": {"source": [self.old]}}}
        with patch.object(research_catalog, "ROOT", self.root):
            scopes = research_catalog.registry_source_links(projects, {self.new})
            origins = research_catalog.registry_origin_links(
                projects, {"Example": "fragment.json"}, {self.new})
            self.assertEqual(dict(scopes), {self.new: {"Example"}})
            self.assertEqual(origins[self.new][0]["source_reference"], self.old)
            self.assertEqual(origins[self.new][0]["scope"], projects["Example"]["scope"])
            ambiguous = {"Example": {"origin": {"source": "example.md"}}}
            with self.assertRaisesRegex(ValueError, "Ambiguous registry origin document"):
                research_catalog.registry_origin_links(
                    ambiguous, {"Example": "fragment.json"},
                    {"reports/a/example.md", "reports/b/example.md"})

    def test_exact_former_path_has_exact_search_priority(self):
        directory = self.root / "docs/catalog"
        directory.mkdir()
        rows = [
            {"path": self.old + "-suffix", "title": "Prefix-only result"},
            {"path": self.new, "former_path": self.old, "title": "Exact old citation"},
        ]
        (directory / "sources.json.gz").write_bytes(research_catalog.source_catalog_output(rows))
        (directory / "projects.json").write_text("[]", encoding="utf-8")
        (directory / "files.csv").write_text("path\n", encoding="utf-8")
        (directory / "endpoints.csv").write_text("endpoint\n", encoding="utf-8")
        with patch.object(research_catalog, "ROOT", self.root):
            result = research_catalog.query_catalog(self.old, limit=2)
        self.assertEqual(result["sources"]["matches"], 2)
        self.assertEqual(result["sources"]["shown"][0]["path"], self.new)

    def snapshot_report(self, expected, current, retained=None, mutate_manifest=False):
        manifest = "frozen.json"
        target = "tools/research_catalog.py"
        current_path = self.root / target
        current_path.parent.mkdir(exist_ok=True)
        current_path.write_bytes(current)
        raw = json.dumps({target: hashlib.sha256(expected).hexdigest()}).encode()
        (self.root / manifest).write_bytes(raw)
        binding = (hashlib.sha256(raw).hexdigest(), {target})
        snapshot = "docs/audit/history/tooling/document-move-preimages/research_catalog.py.original"
        if retained is not None:
            path = self.root / snapshot
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(retained)
        else:
            (self.root / snapshot).unlink(missing_ok=True)
        if mutate_manifest:
            (self.root / manifest).write_bytes(raw + b"\n")
        with patch.object(checkpoints, "ROOT", self.root), \
                patch.object(checkpoints, "DATA", self.root / "docs/audit"), \
                patch.dict(checkpoints.DOCUMENT_TOOL_SNAPSHOTS, {manifest: binding}, clear=True):
            return checkpoints._run_snapshot(
                False, inventory=[manifest, target] + ([snapshot] if retained is not None else []),
                selected_manifests=[manifest], include_summary=False,
                previous_audit="absent-previous-audit.json")

    def test_current_bound_tool_does_not_require_or_select_a_snapshot(self):
        report = self.snapshot_report(b"current\n", b"current\n")
        self.assertEqual(report["failure_count"], 0)
        row, = report["records"]
        self.assertEqual(row["status"], "verified")
        self.assertEqual(row["resolved_path"], "tools/research_catalog.py")
        self.assertNotIn("current_sha256", row)

    def test_retained_tool_requires_exact_manifest_and_expected_bytes(self):
        original, current = b"original\n", b"current\n"
        report = self.snapshot_report(original, current, retained=original)
        self.assertEqual(report["failure_count"], 0)
        row, = report["records"]
        self.assertEqual(row["status"], "verified-historical-map")
        self.assertEqual(row["declared_path"], "tools/research_catalog.py")
        self.assertEqual(row["actual_sha256"], hashlib.sha256(original).hexdigest())
        self.assertEqual(row["current_sha256"], hashlib.sha256(current).hexdigest())
        for retained, changed in [(b"wrong\n", False), (original, True)]:
            with self.subTest(retained=retained, changed_manifest=changed):
                rejected = self.snapshot_report(original, current, retained, changed)
                self.assertGreater(rejected["failure_count"], 0)
                self.assertEqual(rejected["records"][0]["status"], "digest-mismatch")

    def test_prior_art_keeps_its_original_spelling_and_real_target(self):
        name = "prior-art.json"
        (self.root / name).write_text(
            json.dumps({"runs": [], "prior_art": [self.old]}), encoding="utf-8")
        with patch.object(checkpoints, "ROOT", self.root), \
                patch.object(checkpoints, "DATA", self.root / "docs/audit"):
            report = checkpoints._run_snapshot(
                False, inventory=[name, self.new], selected_manifests=[name],
                include_summary=False, previous_audit="absent-previous-audit.json")
        row, = report["records"]
        self.assertEqual(row["declared_path"], self.old)
        self.assertEqual(row["resolved_path"], self.new)
        self.assertEqual(row["status"], "present")
        self.assertEqual(report["failure_count"], 0)


if __name__ == "__main__":
    unittest.main()
