"""Historical source citations stay searchable without making broken links pass."""
import json
from pathlib import Path
import tempfile
import unittest

import check_references
import source_coverage


class DocumentMoves(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        self.receipt = self.root / "docs/audit/preservation_changes.json"
        self.receipt.parent.mkdir(parents=True)
        self.old = "reports/Agent10Example.md"
        self.new = "reports/nondecimal/neutral-cycles/example.md"
        self.write_map([(self.old, self.new)])
        destination = self.root / self.new
        destination.parent.mkdir(parents=True)
        destination.write_text("# Example\n")

    def write_map(self, pairs):
        self.receipt.write_text(json.dumps({"path_mappings": [
            {"original_prefix": a, "current_prefix": b} for a, b in pairs
        ]}))

    def test_document_map_excludes_directory_moves_and_rejects_collisions(self):
        self.write_map([(self.old, self.new), ("release/", "calculation/release/")])
        self.assertEqual(source_coverage.document_moves(self.root), {self.old: self.new})
        for other in [(self.old, "other.md"), ("other.md", self.new),
                      (self.new, "other.md"), (self.old, self.old)]:
            with self.subTest(other=other):
                self.write_map([(self.old, self.new), other])
                with self.assertRaisesRegex(ValueError, "Ambiguous document move"):
                    source_coverage.document_moves(self.root)

    def test_literal_resolves_but_dead_link_still_fails(self):
        page = self.root / "README.md"
        page.write_text(f"`{self.old}` and [report]({self.old})\n")
        audit = check_references.check(self.root)
        self.assertTrue(any(row.get("historical_path") == self.old and
                            row.get("resolved") == self.new for row in audit["references"]))
        self.assertEqual([row["target"] for row in audit["errors"]], [self.old])
        page.write_text(f"`{self.old}` and [report]({self.new}#example)\n")
        self.assertFalse(check_references.check(self.root)["errors"])
        (self.root / self.new).unlink()
        self.assertTrue(check_references.check(self.root)["unresolved_literal_paths"])

    def test_named_statement_audit_follows_original_citation(self):
        audit = self.root / "papers.md"
        audit.write_text("| Agent10Example | Scoped result |\n")
        mapping = source_coverage.import_assessments(
            self.root, [self.root / self.new, audit],
            {"coverage_documents": [audit.name]}, source_coverage.KeyMatcher([]))
        self.assertEqual(set(mapping), {self.new})
        self.assertEqual(mapping[self.new][0]["assessment"], "Scoped result")

    def test_only_an_exact_manifest_and_path_select_historical_tooling(self):
        import hashlib
        from unittest.mock import patch
        import audit_checkpoints as checkpoints

        manifest = self.root / "frozen.json"
        manifest.write_bytes(b"{}")
        target = "tools/research_catalog.py"
        binding = (hashlib.sha256(manifest.read_bytes()).hexdigest(), {target})
        resolve = checkpoints.historical_document_tool
        with patch.dict(checkpoints.DOCUMENT_TOOL_SNAPSHOTS, {manifest.name: binding}):
            self.assertEqual(resolve(self.root, manifest.name, target).name,
                             "research_catalog.py.original")
            self.assertIsNone(resolve(self.root, manifest.name, "other/research_catalog.py"))
            self.assertIsNone(resolve(self.root, "other.json", target))
            manifest.write_bytes(b"{}\n")
            self.assertIsNone(resolve(self.root, manifest.name, target))
