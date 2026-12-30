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

    def test_label_span_negation_keeps_no_go_and_not_only_assertions(self):
        cases = [
            ("COMPUTED. LEAN-VERIFIED is not claimed.", ["COMPUTED"]),
            ("Label: COMPUTED (... NOT `LEAN-VERIFIED`).", ["COMPUTED"]),
            ("Label: COMPUTED (finite replay; NOT `LEAN-VERIFIED`).", ["COMPUTED"]),
            ("COMPUTED. **LEAN-VERIFIED** was never asserted.", ["COMPUTED"]),
            ("Status: COMPUTED no-go, LEAN-VERIFIED control.", ["COMPUTED", "LEAN-VERIFIED"]),
            ("Status: not only COMPUTED but LEAN-VERIFIED.", ["COMPUTED", "LEAN-VERIFIED"]),
            ("Reference: an earlier LEAN-VERIFIED result.", []),
            ("Status: UNCOMPUTED", []),
        ]
        for text, expected in cases:
            with self.subTest(text=text):
                self.assertEqual(coverage.declared_labels(text)[0], expected)
        self.assertEqual(coverage.declared_labels("\n" * 8 + "LEAN-VERIFIED. Later body mention.")[0], [])

    def test_enriched_records_do_not_reintroduce_negated_lean_labels(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = root / coverage.ANNOTATION_PATH
            target.parent.mkdir(parents=True)
            target.write_text(json.dumps({"coverage_documents": [], "reviewed_sources": {}}))
            for text in ("COMPUTED. LEAN-VERIFIED is not claimed.",
                         "Label: COMPUTED (... NOT `LEAN-VERIFIED`).",
                         "Label: COMPUTED (finite replay; NOT `LEAN-VERIFIED`)."):
                with self.subTest(text=text):
                    source = {"path": "results/Finite.md", "status": "computation-without-lean-mapping",
                              "author_labels": ["COMPUTED"], "labels_mentioned": ["COMPUTED", "LEAN-VERIFIED"],
                              "candidate_projects": [], "coverage_assessment": {}}
                    coverage.enrich_sources(root, [source], {source["path"]: text}, {})
                    self.assertEqual(source["author_labels"], ["COMPUTED"])
                    self.assertEqual(source["declared_labels"], ["COMPUTED"])
                    self.assertEqual(source["label_evidence"][0]["labels"], ["COMPUTED"])
                    self.assertEqual(source["label_evidence"][0]["text"], text)
                    self.assertEqual(source["labels_mentioned"], ["COMPUTED", "LEAN-VERIFIED"])
                    self.assertEqual(source["status"], "computation-without-lean-mapping")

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

    def test_curated_enrichment_preserves_reviewed_mixed_and_completed_scopes(self):
        cases = [
            ("Mixed", "registered-result-with-separate-claims", "**Registered mixed-claim source**: local proof only.",
             "mapped_subsets_review_remaining", ["The global physical bridge remains."],
             "registered-result-with-separate-claims"),
            ("Scope", "registered-result", "**Registered scope reviewed**: conditional theorem complete.",
             "registered_scope_documented", [], "registered-result"),
            ("Draft", "registered-draft", "**Registered scope reviewed**: draft contract complete.",
             "registered_scope_documented", [], "registered-draft"),
            ("Additional", "registered-result", "",
             "registered_scope_documented", ["A separate computed assertion lacks a certificate."],
             "registered-result-with-separate-claims"),
            ("Corrected", "registered-result-with-separate-claims", "**Registered mixed-claim source**: old assessment.",
             "corrected_source_do_not_formalize_original", ["Use the repaired specification."],
             "corrected-source-do-not-formalize-original"),
        ]
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            texts, sources, reviews = {}, [], {}
            for name, status, assessment, disposition, remaining, _ in cases:
                path = f"results/{name}.md"
                texts[path] = f"# {name}\n**LEAN-VERIFIED.** Exact registered scope.\n"
                sources.append({"path": path, "status": status, "author_labels": ["LEAN-VERIFIED"],
                                "candidate_projects": [name],
                                "coverage_assessment": {"assessment": assessment}})
                reviews[path] = {"disposition": disposition, "packages": [name], "remaining": remaining,
                                 "open_research": ["A new accepted witness remains to be constructed."]}
            target = root / coverage.ANNOTATION_PATH
            target.parent.mkdir(parents=True)
            target.write_text(json.dumps({"coverage_documents": [], "reviewed_sources": reviews}))
            coverage.enrich_sources(root, sources, texts, {case[0]: {} for case in cases})
            for source, case in zip(sources, cases):
                with self.subTest(source=source["path"]):
                    self.assertEqual(source["status"], case[-1])
                    self.assertEqual(source["specific_remaining_obligations"], case[4])
                    self.assertTrue(source["curated_review"]["open_research"])
                    self.assertFalse(source["complete_document_formalization_asserted"])

    def test_new_candidate_mappings_keep_audit_and_registry_provenance(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            texts = {
                "results/Claim.md": "# Claim\nReference: P196.Direct.Main\n",
                "reports/audit.md": "# Scope\n| [Claim](../results/Claim.md) | Audited subset: Audited. |\n",
            }
            for path, text in texts.items():
                target = root / path
                target.parent.mkdir(parents=True, exist_ok=True)
                target.write_text(text)
            target = root / coverage.ANNOTATION_PATH
            target.parent.mkdir(parents=True)
            target.write_text(json.dumps({"coverage_documents": ["reports/audit.md"], "reviewed_sources": {
                "results/Claim.md": {"packages": ["Curated"]}}}))
            source = {"path": "results/Claim.md", "status": "linked-lean-coverage-needs-review",
                      "author_labels": [], "coverage_assessment": {}, "candidate_projects": ["Existing"],
                      "candidate_project_evidence": {"Existing": ["registry-scope-names-source"]}}
            coverage.enrich_sources(root, [source], texts,
                                    {key: {} for key in ["Audited", "Curated", "Direct", "Existing"]})
            self.assertEqual(source["candidate_projects"], ["Audited", "Curated", "Direct", "Existing"])
            self.assertEqual(source["candidate_project_evidence"], {
                "Existing": ["registry-scope-names-source"],
                "Direct": ["explicit-lean-reference"],
                "Audited": ["coverage-audit:reports/audit.md:2"],
                "Curated": [f"curated-review:{coverage.ANNOTATION_PATH}"],
            })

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
