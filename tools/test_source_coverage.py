"""Regression checks for conservative source-to-Lean coverage enrichment."""
import json
from pathlib import Path
import tempfile
import unittest

import source_coverage as coverage


class SourceCoverageTests(unittest.TestCase):
    def test_migrated_references_use_registered_modules_and_actual_registry_origins(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            annotation = root / coverage.ANNOTATION_PATH
            annotation.parent.mkdir(parents=True)
            annotation.write_text(json.dumps({"coverage_documents": [], "reviewed_sources": {}}))
            project = {"HistoricalAgent57": {
                "modules": ["P196.Dynamics.Carries.Transition"],
                "endpoints": ["OriginalNamespace.transition_sound"]}}
            origins = {"HistoricalAgent57": "lean/registry.d/dynamics/carry-transition.json"}
            for reference in ("lean/P196/Dynamics/Carries/Transition.lean",
                              "P196.Dynamics.Carries.Transition",
                              "../lean/registry.d/dynamics/carry-transition.json",
                              "registry.d/dynamics/carry-transition.json",
                              "OriginalNamespace.transition_sound"):
                with self.subTest(reference=reference):
                    source = {"path": "reports/Claim.md", "status": "linked-lean-coverage-needs-review",
                              "candidate_projects": [], "coverage_assessment": {}}
                    coverage.enrich_sources(root, [source], {source["path"]: reference}, project, origins)
                    self.assertEqual(source["explicit_registry_references"], ["HistoricalAgent57"])
                    self.assertFalse(source["complete_document_formalization_asserted"])

    def test_project_id_does_not_invent_a_module_path_or_claim_the_whole_legacy_registry(self):
        matcher, owners = coverage.project_reference_index(
            {"HistoricalAgent57": {"modules": ["P196.Dynamics.Carries.Transition"]}},
            {"HistoricalAgent57": "lean/registry.json"})
        for text in ("P196.HistoricalAgent57.Main", "lean/P196/HistoricalAgent57/Main.lean",
                     "lean/registry.json"):
            with self.subTest(text=text):
                self.assertEqual(matcher.findall(text), [])
        self.assertEqual(owners["P196.Dynamics.Carries.Transition"], {"HistoricalAgent57"})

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
                                            {"Drafts.Agent100": {"modules": ["P196.Drafts.Agent100.Main"]}})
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
                                    {key: {"modules": [f"P196.{key}.Main"]}
                                     for key in ["Audited", "Curated", "Direct", "Existing"]})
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


class RecoveredScopeTests(unittest.TestCase):
    def test_registry_counts_are_not_source_statement_assessments(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / 'results/PaperA.md'
            source.parent.mkdir(); source.write_text('# PaperA\n')
            audit = root / 'reports/PaperProofCoverage.md'
            audit.parent.mkdir()
            audit.write_text('# Bundles\n| Bundle | Lean modules | Registered endpoints |\n'
                             '| --- | ---: | ---: |\n'
                             '| [PaperA](../lean/registry.d/PaperA.json) | 7 | 24 |\n'
                             '\n# Statements\n| [PaperA](../results/PaperA.md) | Exact source scope. | No extra claim. |\n')
            rows = coverage.import_assessments(root, [source],
                {'coverage_documents': ['reports/PaperProofCoverage.md']},
                coverage.KeyMatcher({'PaperA'}))['results/PaperA.md']
            self.assertEqual(len(rows), 1)
            self.assertIn('Exact source scope', rows[0]['assessment'])
            self.assertFalse(coverage.is_registry_count_row(
                ['[Data](../results/Data.md)', '7', '24']))

    def test_affirmative_titles_statuses_and_later_claims_keep_their_labels(self):
        cases = [
            ('**Claim label: PAPER PROOF (finite-state composition).** Controls are COMPUTED.', ['COMPUTED', 'PAPER PROOF']),
            ('# Necessary renewal clock (PAPER PROOF)', ['PAPER PROOF']),
            ('## Exact nearest-palindrome distance: PAPER PROOF', ['PAPER PROOF']),
            ('**Status in one line.** The proposition is labelled COMPUTED + PAPER PROOF.', ['COMPUTED', 'PAPER PROOF']),
            ('The desired all-time lemma (UNDECIDED): every orbit returns.', ['UNDECIDED']),
            ('Labels used: **COMPUTED** and **UNDECIDED**.', ['COMPUTED', 'UNDECIDED']),
            ('\n' * 25 + '**Label: PAPER PROOF (Lemmas A1-A4) + COMPUTED (A5).**', ['COMPUTED', 'PAPER PROOF']),
            ('**Mathematical scope:** This is a PAPER PROOF of a conditional implication.', ['PAPER PROOF']),
            ('Scope: PAPER PROOF of checker soundness, plus COMPUTED controls.', ['COMPUTED', 'PAPER PROOF']),
            ('Current status: UNDECIDED.', ['UNDECIDED']),
            ('The finite result is COMPUTED, not an infinite proof.', ['COMPUTED']),
            ('All results below are COMPUTED within the finite interface graph.', ['COMPUTED']),
            ('The all-time certificate remains UNDECIDED.', ['UNDECIDED']),
            ('\n' * 25 + 'No candidate was synthesized. Label: UNDECIDED.', ['UNDECIDED']),
        ]
        for text, expected in cases:
            with self.subTest(text=text): self.assertEqual(coverage.declared_labels(text)[0], expected)
        self.assertEqual(coverage.declared_labels('The previous paper mentions PAPER PROOF.')[0], [])
        self.assertEqual(coverage.declared_labels('```text\nPAPER PROOF: sample output\n```')[0], [])
        self.assertEqual(coverage.declared_labels('**Status: not a PAPER PROOF; not yet Lean-verified.**')[0], [])


    def test_explicit_references_and_origin_do_not_depend_on_label_typography(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            annotation = root / coverage.ANNOTATION_PATH
            annotation.parent.mkdir(parents=True)
            annotation.write_text(json.dumps({'coverage_documents': [], 'reviewed_sources': {}}))
            sources = [
                {'path': 'results/Own.md', 'status': 'registered-result',
                 'candidate_projects': ['Own'], 'coverage_assessment': {}},
                {'path': 'reports/HistoricalName.md', 'status': 'registered-source-scope',
                 'candidate_projects': ['Own'], 'coverage_assessment': {},
                 'origin_mappings': [{'project': 'Own'}]},
            ]
            texts = {'results/Own.md': '# Own\nSee lean/P196/Own/Main.lean for the exact theorem.\n',
                     'reports/HistoricalName.md': '# Historical name\n'}
            coverage.enrich_sources(root, sources, texts, {'Own': {'modules': ['P196.Own.Main']}})
            self.assertEqual(sources[0]['status'], 'registered-result')
            self.assertEqual(sources[1]['status'], 'registered-source-scope')


    def test_same_source_table_rows_keep_exact_adjacent_claim_context(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            source = root / 'results/Source.md'; source.parent.mkdir(); source.write_text('# Source\n')
            audit = root / 'reports/audit.md'; audit.parent.mkdir()
            audit.write_text('# Scope\n| Source statement | Endpoint | Meaning |\n| --- | --- | --- |\n'
                             '| `Source`, finite graph | PaperA.edges | Actual local histories. |\n'
                             '| Same source, all-k deduction | PaperA.count | Every positive k. |\n')
            rows = coverage.import_assessments(root, [source], {'coverage_documents': ['reports/audit.md']},
                                               coverage.KeyMatcher({'PaperA'}))['results/Source.md']
            self.assertEqual(len(rows), 2)
            self.assertEqual(rows[1]['line'], 5)
            self.assertIn('Every positive k', rows[1]['assessment'])


    def test_conditional_annotation_does_not_close_a_known_source_gap(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = root / coverage.ANNOTATION_PATH
            target.parent.mkdir(parents=True)
            review = {'disposition': 'registered_scope_documented', 'packages': ['Own'],
                      'remaining': [], 'open_research': ['Construct a witness to the proved implication.']}
            target.write_text(json.dumps({'coverage_documents': [],
                'reviewed_sources': {'results/Own.md': review}}))
            source = {'path': 'results/Own.md', 'status': 'documented-formalized-subset',
                      'candidate_projects': ['Own'], 'coverage_assessment': {}}
            coverage.enrich_sources(root, [source], {'results/Own.md': '# Own\n'}, {'Own': {}})
            self.assertEqual(source['status'], 'documented-formalized-subset')
            self.assertEqual(source['specific_remaining_obligations'], [])
            self.assertEqual(source['open_research_separate_from_formalization'], review['open_research'])
            self.assertIn('separate from formalization', coverage.coverage_summary(source))

    def test_claim_cluster_cannot_reference_missing_sources_or_unknown_packages(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            target = root / coverage.ANNOTATION_PATH
            target.parent.mkdir(parents=True)
            target.write_text(json.dumps({'coverage_documents': [], 'canonical_claim_clusters': [
                {'id': 'bad', 'sources': ['results/Missing.md'], 'canonical_packages': ['Unknown']}
            ]}))
            with self.assertRaisesRegex(ValueError, 'Invalid canonical claim cluster'):
                coverage.enrich_sources(root, [], {}, {})



if __name__ == "__main__":
    unittest.main()
