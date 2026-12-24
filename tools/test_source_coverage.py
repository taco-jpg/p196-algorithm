"""Regression checks for conservative source-to-Lean coverage enrichment."""
import json
from pathlib import Path
import tempfile
import unittest

import source_coverage as coverage


class SourceCoverageTests(unittest.TestCase):
    def test_negative_or_incidental_labels_do_not_claim_formalization(self):
        for text in ("Not Lean-verified. No new Lean-verified theorem.",
                     "The conjecture remains open."):
            self.assertEqual(coverage.declared_labels(text)[0], [])
        self.assertEqual(coverage.declared_labels("**PAPER PROOF.** Not Lean-verified.")[0],
                         ["PAPER PROOF"])
        self.assertEqual(coverage.declared_labels("**LEAN-VERIFIED.** This theorem; not Lean-verified numerical counts.")[0],
                         ["LEAN-VERIFIED"])
        self.assertEqual(coverage.declared_labels("Label: COMPUTED / UNDECIDED")[0],
                         ["COMPUTED", "UNDECIDED"])

    def test_partial_mapping_preserves_existing_assessment_and_remaining_clause(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            texts = {
                "results/Partial.md": "# Partial\n\n**PAPER PROOF.** Not Lean-verified.\n",
                "reports/audit.md": "# Exact audit\n| [Partial](../results/Partial.md) | Converted subset: PaperA. | Counts remain separate. |\n",
            }
            for path, text in texts.items():
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(text)
            annotation = {
                "coverage_documents": ["reports/audit.md"],
                "reviewed_sources": {"results/Partial.md": {
                    "disposition": "mapped_subsets_review_remaining", "packages": ["PaperA"],
                    "remaining": ["The numerical count has no complete Lean certificate."]}},
                "canonical_claim_clusters": [{"id": "shared-subset"}],
            }
            target = root / coverage.ANNOTATION_PATH
            target.parent.mkdir(parents=True)
            target.write_text(json.dumps(annotation))
            sources = [{"path": "results/Partial.md", "status": "paper-without-lean-mapping",
                        "author_labels": ["LEAN-VERIFIED", "PAPER PROOF"],
                        "candidate_projects": [],
                        "coverage_assessment": {"assessment": "Existing exact scope."}}]
            metadata = coverage.enrich_sources(root, sources, texts, {"PaperA": {}})
            source = sources[0]
            self.assertEqual(source["status"], "documented-formalized-subset")
            self.assertEqual(source["author_labels"], ["PAPER PROOF"])
            self.assertEqual(source["coverage_assessment"]["assessment"], "Existing exact scope.")
            self.assertEqual(source["existing_coverage_assessments"][0]["referenced_packages"], ["PaperA"])
            self.assertFalse(source["complete_document_formalization_asserted"])
            self.assertIn("no complete Lean certificate", coverage.coverage_summary(source))
            self.assertIn("Existing exact scope", coverage.coverage_summary(source))
            self.assertEqual(metadata["canonical_claim_clusters"], [{"id": "shared-subset"}])

    def test_dotted_registry_ids_survive_qualified_names_and_slash_paths(self):
        matcher = coverage.KeyMatcher({"Drafts.Agent100", "Plain"})
        self.assertEqual(matcher.findall("P196.Drafts.Agent100.Main P196.Plain.Main"),
                         ["Drafts.Agent100", "Plain"])
        self.assertEqual(matcher.findall("NotDrafts.Agent100 P196.Drafts.Agent100X"), [])
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = root / coverage.ANNOTATION_PATH
            target.parent.mkdir(parents=True)
            target.write_text(json.dumps({"coverage_documents": [], "reviewed_sources": {}}))
            for reference in ("lean/P196/Drafts/Agent100/Main.lean", "P196.Drafts.Agent100.Main"):
                with self.subTest(reference=reference):
                    source = {"path": "reports/Context.md", "status": "linked-lean-coverage-needs-review",
                              "author_labels": [], "candidate_projects": [], "coverage_assessment": {}}
                    coverage.enrich_sources(root, [source], {"reports/Context.md": reference},
                                            {"Drafts.Agent100": {}})
                    self.assertEqual(source["explicit_registry_references"], ["Drafts.Agent100"])
                    self.assertEqual(source["candidate_projects"], ["Drafts.Agent100"])

    def test_title_and_negated_label_do_not_promote_an_unreviewed_source(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = root / coverage.ANNOTATION_PATH
            target.parent.mkdir(parents=True)
            target.write_text(json.dumps({"coverage_documents": [], "reviewed_sources": {}}))
            source = {"path": "results/Own.md", "status": "registered-result",
                      "author_labels": ["LEAN-VERIFIED"], "candidate_projects": ["Own"],
                      "coverage_assessment": {}}
            coverage.enrich_sources(root, [source], {"results/Own.md": "# Own\nNot Lean-verified.\n"}, {"Own": {}})
            self.assertEqual(source["status"], "linked-lean-coverage-needs-review")
            self.assertEqual(source["author_labels"], [])
            self.assertEqual(source["name_match_candidate_only"], "Own")


if __name__ == "__main__":
    unittest.main()
