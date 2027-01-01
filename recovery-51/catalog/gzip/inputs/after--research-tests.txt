"""Regression tests for complete, non-destructive catalog generation."""
import copy
import csv
import gzip
import hashlib
import io
import json
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest import mock
from unittest.mock import patch
import warnings
import zipfile

import research_catalog as catalog
from catalog_source_payload import SOURCE_PATH, decode_source_catalog
import check_references


class CatalogBoundaryTests(unittest.TestCase):
    def test_subject_registry_uses_explicit_project_and_actual_origin(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            fragment = root / 'lean/registry.d/carry/transition.json'
            fragment.parent.mkdir(parents=True)
            (root / 'lean/registry.json').write_text('{"projects": {}}')
            entry = {'modules': ['P196.Dynamics.Carry.Transition'], 'roots': [], 'endpoints': []}
            fragment.write_text(json.dumps({'HistoricalProject': entry}))
            with patch.object(catalog, 'ROOT', root):
                self.assertEqual(catalog.load_registry(), (
                    {'HistoricalProject': entry},
                    {'HistoricalProject': 'lean/registry.d/carry/transition.json'}))

    def test_duplicate_project_across_subjects_cannot_shadow_a_contract(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'lean').mkdir()
            (root / 'lean/registry.json').write_text('{"projects": {}}')
            for name in ('carry/transition', 'automata/invariant'):
                fragment = root / f'lean/registry.d/{name}.json'
                fragment.parent.mkdir(parents=True, exist_ok=True)
                fragment.write_text('{"SharedIdentity": {}}')
            with patch.object(catalog, 'ROOT', root), self.assertRaisesRegex(ValueError, 'Duplicate registered project'):
                catalog.load_registry()

    def test_status_groups_preserve_every_source_assessment_and_link(self):
        sources = [
            {'path': 'reports/Second.md', 'status': 'paper-without-lean-mapping',
             'coverage_assessment': {'assessment': 'Second paper scope is unchanged.'},
             'specific_remaining_obligations': ['The all-time bridge remains open.'],
             'candidate_projects': ['Drafts.Agent100']},
            {'path': 'reports/Future.md', 'status': 'future-review-status',
             'coverage_assessment': {'assessment': 'Unrecognized status still needs review.'},
             'candidate_projects': []},
            {'path': 'calculation/Control.md', 'status': 'computation-without-lean-mapping',
             'coverage_assessment': {'assessment': 'Finite control only.'},
             'candidate_projects': []},
            {'path': 'reports/First.md', 'status': 'paper-without-lean-mapping',
             'coverage_assessment': {'assessment': 'First paper retains its conditional hypotheses.'},
             'candidate_projects': ['Core']},
        ]
        original = copy.deepcopy(sources)
        groups = catalog.group_backlog(sources)
        self.assertEqual({g['status']: len(g['sources']) for g in groups},
                         {'paper-without-lean-mapping': 2, 'computation-without-lean-mapping': 1,
                          'future-review-status': 1})
        flattened = [source for group in groups for source in group['sources']]
        self.assertEqual(sorted(flattened, key=lambda s: s['path']), sorted(original, key=lambda s: s['path']))
        overview, queue = catalog.render_backlog_queue(sources)
        self.assertEqual((overview, queue), catalog.render_backlog_queue(list(reversed(sources))))
        self.assertIn('**4 source documents**', overview)
        self.assertIn('| **[Total](#source-queue)** | **4** |', overview)
        self.assertIn('not distinct unproved theorems', overview)
        for source in sources:
            self.assertEqual(queue.count(catalog.link(source['path'])), 1)
            self.assertIn(source['coverage_assessment']['assessment'], queue)
            for name in source['candidate_projects']: self.assertIn(catalog.project_link(name), queue)
        self.assertIn('The all-time bridge remains open.', queue)
        self.assertIn('**Coverage status:** `future-review-status`', queue)
        headings = check_references.heading_anchors(overview + '\n' + queue)
        self.assertIn('source-queue', headings)
        for _, target, _ in check_references.destinations(overview + '\n' + queue):
            if target.startswith('#'): self.assertIn(target[1:], headings)
        self.assertEqual(sources, original)

    def test_plain_text_grouping_preserves_individual_coverage_statuses(self):
        rows = [
            {'path': 'calculation/raw.txt', 'record_kind': 'plain-text-record',
             'status': 'plain-text-record-needs-review', 'candidate_projects': []},
            {'path': 'calculation/control.txt', 'record_kind': 'plain-text-record',
             'status': 'computation-without-lean-mapping', 'candidate_projects': ['Core']},
            {'path': 'reports/paper.md', 'record_kind': 'research-document',
             'status': 'paper-without-lean-mapping', 'candidate_projects': []},
        ]
        original = copy.deepcopy(rows)
        groups = catalog.group_backlog(rows, group_plain_text=True)
        self.assertEqual({g['status']:len(g['sources']) for g in groups},
                         {'plain-text-records':2, 'paper-without-lean-mapping':1})
        overview, queue = catalog.render_backlog_queue(rows, group_plain_text=True)
        self.assertIn('**3 source records**', overview)
        for row in rows:
            self.assertEqual(queue.count(catalog.link(row['path'])), 1)
            self.assertIn(row['status'], queue)
        self.assertIn('Raw record:', queue)
        self.assertEqual(rows, original)

    def test_duplicate_source_cannot_be_counted_under_two_statuses(self):
        sources = [{'path': 'reports/Claim.md', 'status': 'paper-without-lean-mapping'},
                   {'path': 'reports/Claim.md', 'status': 'computation-without-lean-mapping'}]
        with self.assertRaisesRegex(ValueError, 'Duplicate source in formalization queue'):
            catalog.group_backlog(sources)

    def test_deterministic_gzip_roundtrip(self):
        source = 'path,title\nproof.lean,π\n'
        data = catalog.deterministic_gzip(source)
        self.assertEqual(data, catalog.deterministic_gzip(source))
        self.assertEqual(data[4:8], b'\0\0\0\0')
        self.assertEqual(data[9], 255)
        self.assertEqual(gzip.decompress(data).decode(), source)


    def test_compact_json_preserves_all_values_and_embedded_whitespace(self):
        value = [
            {'path': 'reports/Example.md', 'scope': '  exact : text, [two  spaces]\n"quoted"\t\\  ',
             'status': 'conditional', 'count': 2 ** 80 + 1, 'verified': False,
             'missing': None, 'nested': [0, -3, 1.25, '\u4e2d\u56fd']},
            {'path': 'reports/DistinctProof.md', 'scope': 'Different proof. Same statement.',
             'verified': True, 'order': [3, 1, 2]},
        ]
        pretty = catalog.json_text(value)
        compact = catalog.json_text(value, compact=True)
        self.assertEqual(json.loads(compact), value)
        self.assertEqual(pretty, json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + '\n')
        self.assertLess(len(compact.encode('utf-8')), len(pretty.encode('utf-8')))
        self.assertTrue(compact.endswith('\n'))

    def test_atomic_replacement_failure_preserves_previous_file(self):
        with tempfile.TemporaryDirectory() as directory:
            target = Path(directory) / 'catalog.csv'
            target.write_text('previous complete inventory')
            with mock.patch.object(catalog.os, 'replace', side_effect=OSError('simulated full disk')):
                with self.assertRaises(OSError): catalog.atomic_write(target, b'new inventory')
            self.assertEqual(target.read_text(), 'previous complete inventory')
            self.assertEqual(list(Path(directory).iterdir()), [target])
            catalog.atomic_write(target, b'complete new inventory')
            self.assertEqual(target.read_bytes(), b'complete new inventory')

    def test_nested_archive_identity_and_types_without_extraction(self):
        inner = io.BytesIO()
        with tarfile.open(fileobj=inner, mode='w:gz') as archive:
            item = tarfile.TarInfo('../outside.lean')
            body = b'/- import P196.Phantom -/\nimport P196.Real\ntheorem t : True := True.intro\n'
            item.size = len(body)
            archive.addfile(item, io.BytesIO(body))
            hardlink = tarfile.TarInfo('alias.lean')
            hardlink.type, hardlink.linkname = tarfile.LNKTYPE, '../outside.lean'
            archive.addfile(hardlink)
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with warnings.catch_warnings():
                warnings.simplefilter('ignore', UserWarning)
                with zipfile.ZipFile(root / 'release.zip', 'w') as archive:
                    archive.writestr('nested/', b'')
                    archive.writestr('nested/research.tar.gz', inner.getvalue())
                    archive.writestr('same.txt', b'first')
                    archive.writestr('same.txt', b'second')
                    link = zipfile.ZipInfo('not-an-archive.zip')
                    link.create_system, link.external_attr = 3, 0o120777 << 16
                    archive.writestr(link, b'../../outside')
            with mock.patch.object(catalog, 'ROOT', root):
                rows = catalog.scan_archives(['release.zip'], {})
            self.assertEqual(len(rows), 7)
            self.assertEqual(len({r['member_id'] for r in rows}), 7)
            self.assertEqual([r['occurrence'] for r in rows if r['member'] == 'same.txt'], [1, 2])
            self.assertEqual({r['entry_type'] for r in rows}, {'file', 'directory', 'symlink', 'hardlink'})
            proof = next(r for r in rows if r['member'] == '../outside.lean')
            self.assertEqual(proof['imports'], 'P196.Real')
            self.assertEqual(proof['sha256'], hashlib.sha256(body).hexdigest())
            self.assertIn(proof['container'], {r['member_id'] for r in rows})
            self.assertEqual(list(root.iterdir()), [root / 'release.zip'])

    def test_corrupt_archive_fails_instead_of_claiming_empty_inventory(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            (root / 'broken.zip').write_bytes(b'not a zip archive')
            with mock.patch.object(catalog, 'ROOT', root), self.assertRaisesRegex(ValueError, 'Cannot completely inventory'):
                catalog.scan_archives(['broken.zip'], {})

    def test_archive_nesting_limit_is_explicit_failure(self):
        body, name = b'leaf', 'leaf.txt'
        for index in range(10):
            stream = io.BytesIO()
            with zipfile.ZipFile(stream, 'w') as archive: archive.writestr(name, body)
            body, name = stream.getvalue(), f'level{index}.zip'
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); (root / name).write_bytes(body)
            with mock.patch.object(catalog, 'ROOT', root), self.assertRaisesRegex(ValueError, 'nesting exceeds'):
                catalog.scan_archives([name], {})

    def test_missing_local_import_fails_catalog_gate(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); source = root / 'lean/P196/Fixture.lean'
            source.parent.mkdir(parents=True)
            source.write_text('import P196.Missing\n')
            projects = {'Fixture': {'modules': ['P196.Fixture'], 'roots': ['P196.Fixture'], 'endpoints': []}}
            with mock.patch.object(catalog, 'ROOT', root), \
                 mock.patch.object(catalog, 'git', return_value=b'lean/P196/Fixture.lean\0'), \
                 mock.patch.object(catalog, 'load_registry', autospec=True, return_value=(projects, {'Fixture': 'lean/registry.json'}, projects)):
                with self.assertRaisesRegex(ValueError, 'Missing repository Lean imports'): catalog.inventory()

    def test_only_named_generated_outputs_skip_fingerprinting(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); source = root / 'docs/catalog/extra.json'
            source.parent.mkdir(parents=True); source.write_bytes(b'{"unique":true}\n')
            with mock.patch.object(catalog, 'ROOT', root), \
                 mock.patch.object(catalog, 'git', return_value=b'docs/catalog/extra.json\0'), \
                 mock.patch.object(catalog, 'load_registry', autospec=True, return_value=({}, {}, {})), \
                 mock.patch.object(catalog, 'existing_coverage', return_value={}), \
                 mock.patch.object(catalog.source_coverage, 'enrich_sources', return_value={}):
                files, *_ = catalog.inventory()
            row = next(r for r in files if r['path'] == 'docs/catalog/extra.json')
            self.assertEqual(row['sha256'], hashlib.sha256(source.read_bytes()).hexdigest())
            self.assertEqual(len([r for r in files if not r['sha256']]), len(catalog.GENERATED))
            self.assertNotIn(catalog.DEFAULT_MANIFEST, {r['path'] for r in files})


class IsolatedCatalogMetadataTests(unittest.TestCase):
    """Synthetic metadata cases must not load the live repository's large map.

    CatalogMigrationTests separately exercise real move/edit manifests and
    their preservation checks; these cases supply their own unmigrated paths.
    """
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix='p196-catalog-metadata-')
        self.addCleanup(temporary.cleanup)
        root_patch = patch.object(catalog, 'ROOT', Path(temporary.name))
        root_patch.start()
        self.addCleanup(root_patch.stop)


class CoverageLabels(IsolatedCatalogMetadataTests):
    def test_negated_formalization_is_not_an_asserted_label(self):
        examples = [
            "Label: COMPUTED (finite scope only, NOT LEAN-VERIFIED).",
            "**COMPUTED.**\nNo Lean files and no `LEAN-VERIFIED` claim.",
            "Label: COMPUTED.\n**Not** a decimal proof, an all-q theorem, or LEAN-VERIFIED.",
            "COMPUTED. LEAN-VERIFIED is not claimed.",
        ]
        for text in examples:
            with self.subTest(text=text):
                status, labels = catalog.source_status("results/Finite.md", text, set(), {}, {})
                self.assertEqual(labels, ["COMPUTED"])
                self.assertEqual(status, "computation-without-lean-mapping")

    def test_positive_mixed_labels_are_retained(self):
        self.assertEqual(catalog.source_labels("LEAN-VERIFIED lemma; COMPUTED census; PAPER-PROOF extension."),
                         ["LEAN-VERIFIED", "PAPER PROOF", "COMPUTED"])

    def test_no_go_is_a_result_type_not_a_negated_label(self):
        self.assertEqual(catalog.source_labels("No-go result (LEAN-VERIFIED)."), ["LEAN-VERIFIED"])
        self.assertEqual(catalog.source_labels("Total all-orbit no-go (COMPUTED with Lean-verified soundness)."), ["COMPUTED"])

    def test_lowercase_requires_an_explicit_label_declaration(self):
        self.assertEqual(catalog.source_labels("Status: computed"), ["COMPUTED"])
        self.assertEqual(catalog.source_labels("A value was computed in the proof."), [])

    def test_unfinished_registered_constructions_stay_visible(self):
        for obligation in ("Not proved: the all-length theorem.", "The construction remains unresolved.",
                           "Unguarded bridges remain undecided."):
            with self.subTest(obligation=obligation):
                result, _ = catalog.source_status("results/Fixture.md", "LEAN-VERIFIED. " + obligation,
                                                  {"Fixture"}, {}, {"Fixture": {}})
                self.assertEqual(result, "registered-result-with-separate-claims")

    def test_explicit_review_distinguishes_scope_from_missing_work(self):
        text = "LEAN-VERIFIED. No conjecture is decided; the remaining path is a killing path."
        result, _ = catalog.source_status("results/Fixture.md", text, {"Fixture"},
                                          {"assessment": "**Registered scope reviewed**: exact endpoints only."},
                                          {"Fixture": {}})
        self.assertEqual(result, "registered-result")
        result, _ = catalog.source_status("results/Fixture.md", "LEAN-VERIFIED", {"Fixture"},
                                          {"assessment": "**Registered mixed-claim source**: numerical search separate."},
                                          {"Fixture": {}})
        self.assertEqual(result, "registered-result-with-separate-claims")

    def test_scope_review_cannot_invent_a_registered_result(self):
        with self.assertRaisesRegex(ValueError, "no same-name registered result"):
            catalog.source_status("results/Missing.md", "LEAN-VERIFIED", set(),
                                  {"assessment": "**Registered scope reviewed**"}, {})

    def test_registry_scopes_link_named_sources_without_promoting_whole_papers(self):
        projects = {
            "P8UniversalPump": {"scope": "Formalizes AgentN10UniversalPumpLemma, retaining separate thresholds."},
            "K1Finite": {"scope": "Finite data from reports/audit/FORMALIZATION_K1.md."},
        }
        paths = ["reports/AgentN10UniversalPumpLemma.md", "results/AgentN10UniversalPumpLemma.md",
                 "reports/audit/FORMALIZATION_K1.md"]
        links = catalog.registry_source_links(projects, paths)
        self.assertEqual(links[paths[0]], {"P8UniversalPump"})
        self.assertEqual(links[paths[1]], {"P8UniversalPump"})
        self.assertEqual(links[paths[2]], {"K1Finite"})
        status, _ = catalog.source_status(paths[0], "PAPER PROOF", links[paths[0]], {}, projects)
        self.assertEqual(status, "linked-lean-coverage-needs-review")

    def test_generic_readmes_need_an_exact_registry_path(self):
        paths = ["calculation/first/README.md", "calculation/second/README.md"]
        links = catalog.registry_source_links({"One": {"scope": "See README.md and calculation/first/README.md."}}, paths)
        self.assertEqual(links[paths[0]], {"One"})
        self.assertNotIn(paths[1], links)

    def test_research_in_docs_is_not_silently_exempt_from_coverage(self):
        status, _ = catalog.source_status("docs/EPOCH_INVARIANTS.md", "An old conjectured invariant.", set(), {}, {})
        self.assertEqual(status, "historical-research-record")
        status, _ = catalog.source_status("docs/NewResearchNote.md", "An unproved construction.", set(), {}, {})
        self.assertEqual(status, "unclassified-research-needs-review")
        status, _ = catalog.source_status("docs/README.md", "Research navigation.", set(), {}, {})
        self.assertEqual(status, "navigation-or-maintenance")


class InventoryCoverage(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory(prefix="p196-catalog-regression-")
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.paths = []
        self.write("lean/registry.json", json.dumps({"projects": {}}))
        (self.root / "lean/registry.d").mkdir()
        self.write("docs/catalog/coverage_annotations.json", json.dumps({"coverage_documents": []}))
        self.write("reports/PaperProofCoverage.md", "# Existing statement assessments\n")
        self.write("calculation/new_structures/Case/README.txt", "A historical argument with an unproved extension.\n")
        self.write("calculation/new_structures/Case/rows.txt", "1 2 3\n4 5 6\n")
        self.write("calculation/new_structures/Case/run.py", "print('fixture')\n")
        self.write("results/Case.md", "# Case\nCOMPUTED. See calculation/new_structures/Case/run.py.\n")
        self.root_patch = patch.object(catalog, "ROOT", self.root)
        self.git_patch = patch.object(catalog, "git", lambda *args: ("\0".join(self.paths) + "\0").encode())
        self.root_patch.start(); self.git_patch.start()
        self.addCleanup(self.root_patch.stop); self.addCleanup(self.git_patch.stop)

    def write(self, name, contents):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(contents)
        if name not in self.paths:
            self.paths.append(name)

    def test_subject_navigation_preserves_project_contracts_and_citation_targets(self):
        cases = [
            ('Agent999FoldedTransducer', 'automata/folded-transducer/FoldedTransducer',
             'P196.Automata.FoldedTransducer', False, None),
            ('Agent001DigitBand', 'bands/parametric/DigitBand',
             'P196.Bands.DigitBand', False, 'Exact finite band statement'),
            ('Agent008FinitePortDraft', 'boundaries/finite-ports/FinitePortReview',
             'P196.Boundaries.FinitePort', True, None),
        ]
        originals = {}
        for key, location, module, draft, title in cases:
            self.write(catalog.module_path(module), 'theorem unchanged : True := True.intro\n')
            entry = {'title': title, 'scope': f'Unchanged qualified scope for {module}.',
                     'modules': [module], 'roots': [module],
                     'endpoints': [key + '.original_endpoint'], 'draft': draft,
                     'origin': {'source': ['reports/NavigationFixture.md']}}
            path = f'lean/registry.d/{location}.json'
            self.write(path, json.dumps({key: entry}))
            originals[path] = (self.root / path).read_bytes()
        self.write('reports/NavigationFixture.md',
                   '# Exact source\nPAPER PROOF. ' + ' '.join(row[0] for row in cases))

        outputs, _ = catalog.render()
        projects = {row['name']: row for row in json.loads(outputs['docs/catalog/projects.json'])}
        research = outputs['docs/RESEARCH_INDEX.md']
        drafts = outputs['docs/DRAFT_INDEX.md']
        backlog = outputs['docs/FORMALIZATION_BACKLOG.md']
        self.assertEqual(set(projects), {row[0] for row in cases})
        self.assertIn('## Folded Transducer\n', research)
        self.assertIn('## Digit Band\n', research)
        self.assertLess(research.index('## Folded Transducer'), research.index('## Digit Band'))
        self.assertIn('**Subject:** Automata / Folded transducer.', research)
        self.assertIn('## Finite Port Review\n', drafts)
        self.assertNotIn('## Agent', research + drafts)
        self.assertNotIn('[Agent', backlog)
        self.assertIn('[Folded Transducer](RESEARCH_INDEX.md#agent999foldedtransducer)', backlog)
        # Draft routing follows the contract flag, even without a Drafts. key prefix.
        self.assertIn('[Finite Port Review](DRAFT_INDEX.md#agent008finiteportdraft)', backlog)
        rendered_anchors = {
            'RESEARCH_INDEX.md': check_references.heading_anchors(research),
            'DRAFT_INDEX.md': check_references.heading_anchors(drafts),
        }
        for key, location, module, draft, title in cases:
            project = projects[key]
            self.assertEqual(project['endpoints'], [key + '.original_endpoint'])
            self.assertEqual(project['modules'], [module])
            self.assertEqual(project['roots'], [module])
            self.assertEqual(project['scope'], f'Unchanged qualified scope for {module}.')
            self.assertEqual(project['draft'], draft)
            self.assertEqual(project['title'], title or project['display_name'])
            page = 'DRAFT_INDEX.md' if draft else 'RESEARCH_INDEX.md'
            self.assertIn(catalog.anchor(key), rendered_anchors[page])
        for _, target, _ in check_references.destinations(backlog):
            page, separator, fragment = target.partition('#')
            if separator and page in rendered_anchors:
                self.assertIn(fragment, rendered_anchors[page])
        for path, original in originals.items():
            self.assertEqual((self.root / path).read_bytes(), original)

    def test_repeated_semantic_headings_preserve_citation_ownership(self):
        cases = [('Agent900', 'automata/FiniteReturn', 'P196.Automata.FiniteReturn'),
                 ('Finite-Return', 'bands/Finite_Return', 'P196.Bands.FiniteReturn')]
        for key, path, module in cases:
            self.write(catalog.module_path(module), 'theorem unchanged : True := True.intro\n')
            self.write('lean/registry.d/' + path + '.json', json.dumps({key: {
                'modules': [module], 'roots': [module], 'endpoints': [module + '.unchanged'],
                'scope': 'Exact unchanged scope for ' + key + '.'}}))
        outputs, _ = catalog.render()
        research = outputs['docs/RESEARCH_INDEX.md']
        first = research[research.index('<a id="agent900">'):research.index('<a id="finite-return">')]
        second = research[research.index('<a id="finite-return">'):]
        self.assertIn('## Finite Return — Automata\n', first)
        self.assertIn('Exact unchanged scope for Agent900.', first)
        self.assertIn('## Finite Return — Bands\n', second)
        self.assertIn('Exact unchanged scope for Finite-Return.', second)
        self.assertNotIn('finite-return', check_references.heading_anchors(first))
        self.assertIn('finite-return', check_references.heading_anchors(second))
        self.assertEqual(research.count('id="finite-return"'), 1)


    def test_explicitly_reviewed_log_is_indexed_without_promoting_other_logs(self):
        reviewed = 'research/checkpoints/Case/failure.log'
        raw = 'ERROR: rejected cached receipt\r\nNo theorem accepted.\r\n'
        untouched = 'research/checkpoints/Case/unreviewed.log'
        self.write(reviewed, raw)
        self.write(untouched, 'Unreviewed diagnostic output.\n')
        self.write('docs/catalog/coverage_annotations.json', json.dumps({
            'coverage_documents': [],
            'reviewed_sources': {reviewed: {
                'disposition': 'navigation_only', 'packages': [],
                'remaining': ['Retain this failed attempt; no successful proof is inferred.']}}
        }))
        files, _, sources, *_ = catalog.inventory()
        by_path = {row['path']: row for row in files}
        records = {row['path']: row for row in sources}
        self.assertIn(reviewed, records)
        self.assertNotIn(untouched, records)
        self.assertIn(untouched, by_path)
        record = records[reviewed]
        self.assertEqual(record['record_kind'], 'plain-text-record')
        self.assertEqual(record['status'], 'navigation-or-maintenance')
        self.assertEqual(record['declared_labels'], [])
        self.assertFalse(record['complete_document_formalization_asserted'])
        self.assertEqual(record['source_sha256'], hashlib.sha256(raw.encode()).hexdigest())
        self.assertEqual(record['source_sha256'], by_path[reviewed]['sha256'])
        self.assertEqual(record['specific_remaining_obligations'],
                         ['Retain this failed attempt; no successful proof is inferred.'])

    def test_missing_reviewed_log_still_fails_the_catalog(self):
        self.write('docs/catalog/coverage_annotations.json', json.dumps({
            'coverage_documents': [],
            'reviewed_sources': {'research/checkpoints/Case/missing.log': {
                'disposition': 'navigation_only', 'packages': []}}
        }))
        with self.assertRaisesRegex(ValueError, 'Curated sources missing from the catalog'):
            catalog.inventory()

    def test_reviewed_log_requires_exact_utf8_text(self):
        path = 'research/checkpoints/Case/binary.log'
        self.write(path, '')
        (self.root / path).write_bytes(b'failure\xff')
        self.write('docs/catalog/coverage_annotations.json', json.dumps({
            'coverage_documents': [],
            'reviewed_sources': {path: {'disposition': 'navigation_only', 'packages': []}}
        }))
        with self.assertRaises(UnicodeDecodeError):
            catalog.inventory()

    def test_plain_text_is_indexed_without_becoming_a_proved_theorem(self):
        outputs, summary = catalog.render()
        records = {row["path"]: row for row in json.loads(decode_source_catalog(outputs["docs/catalog/sources.json.gz"]))}
        for name in ("README.txt", "rows.txt"):
            row = records["calculation/new_structures/Case/" + name]
            self.assertEqual(row["record_kind"], "plain-text-record")
            self.assertEqual(row["status"], "plain-text-record-needs-review")
        self.assertEqual(summary["plain_text_records"], 2)
        self.assertIn('id="coverage-plain-text-records"', outputs["docs/FORMALIZATION_BACKLOG.md"])
        self.assertIn("results/Case.md", outputs["docs/COMPUTATION_INDEX.md"])
        self.assertIn("**1 reproduction folders, 3 files.**", outputs["docs/COMPUTATION_INDEX.md"])
        self.assertEqual(set(outputs), catalog.GENERATED)

    def test_plain_text_can_use_an_existing_statement_assessment(self):
        self.write("reports/PaperProofCoverage.md", "| [Readme](../calculation/new_structures/Case/README.txt) | **Computed source**: finite experiment. | No theorem asserted. |\n")
        assessment = catalog.existing_coverage()["calculation/new_structures/Case/README.txt"]
        self.assertIn("finite experiment", assessment["assessment"])

    def test_missing_assessed_source_is_an_error(self):
        self.write("reports/PaperProofCoverage.md", "| [Lost](../results/Missing.md) | **Unmapped** | Missing source. |\n")
        with self.assertRaisesRegex(ValueError, "missing source"):
            catalog.existing_coverage()

    def test_reproduction_folders_are_stable_for_files_and_directory_citations(self):
        expected = {
            "calculation/new_structures/U44/check.py": "calculation/new_structures/U44",
            "calculation/decimal_frontier/round12/k1_sat/logs/a.txt": "calculation/decimal_frontier/round12/k1_sat",
            "sprint/agent-04/results/a.txt": "sprint/agent-04",
            "calculation/mirror.py": "calculation",
        }
        for path, bundle in expected.items():
            self.assertEqual(catalog.computation_bundle(path), bundle)
        self.assertEqual(catalog.computation_bundle("calculation/new_structures/U44", directory=True),
                         "calculation/new_structures/U44")
        self.assertIsNone(catalog.computation_bundle("reports/Case.md"))


    def test_migrated_sprint_packages_group_files_and_directory_citations(self):
        packages = (
            "research/prefixes/forward-core",
            "research/prefixes/forward-invariant-census",
            "research/prefixes/enriched-state-limits",
            "research/prefixes/cycle-anatomy",
            "research/prefixes/delay-witnesses",
            "research/prefixes/statement-fidelity",
            "research/certificates/prefix-chain-audit",
        )
        for migration in (None, mock.Mock(present=True)):
            for package in packages:
                for suffix, directory in (("/run.py", False), ("/data/rows.txt", False),
                                          ("", True), ("/src/", True)):
                    with self.subTest(package=package, suffix=suffix, migrated=migration is not None):
                        self.assertEqual(catalog.computation_bundle(
                            package + suffix, directory=directory, migration=migration), package)
        self.assertEqual(catalog.computation_bundle("sprint/agent-04/results/a.txt"),
                         "sprint/agent-04")
        self.assertEqual(catalog.computation_bundle("sprint/agent-04", directory=True),
                         "sprint/agent-04")

    def test_broad_research_paths_do_not_become_computation_bundles(self):
        for migration in (None, mock.Mock(present=True)):
            for path, directory in (
                ("research", True), ("research/prefixes", True),
                ("research/certificates", True), ("research/checkpoints", True),
                ("research/prefixes/sprint-overview.md", False),
                ("research/prefixes/README.md", False),
                ("research/certificates/README.md", False),
                ("research/prefixes/unrelated/run.py", False),
                ("research/prefixes/forward-core-extra/run.py", False),
                ("research/certificates/prefix-chain-audit-extra/run.py", False),
                ("research/checkpoints/Case/run.py", False),
                ("research/orbit196/Case/run.py", False),
                ("research/prefixes/forward-core", False),
            ):
                with self.subTest(path=path, migrated=migration is not None):
                    self.assertIsNone(catalog.computation_bundle(
                        path, directory=directory, migration=migration))


    def test_compact_machine_catalogs_keep_complete_rendered_records_and_queries(self):
        self.write('reports/CompactInventory.md',
                   '# CompactInventory\nCONDITIONAL. Exact scope retains  two spaces.\n')
        compact, compact_summary = catalog.render()

        def legacy_format(value, *, compact=False):
            return json.dumps(value, ensure_ascii=False, indent=2, sort_keys=True) + '\n'

        with patch.object(catalog, 'json_text', side_effect=legacy_format):
            legacy, legacy_summary = catalog.render()
        self.assertEqual(compact_summary, legacy_summary)
        self.assertEqual(set(compact), set(legacy))
        machine_json = {
            'docs/catalog/sources.json.gz', 'docs/catalog/projects.json',
            'docs/catalog/audits.json', 'docs/catalog/duplicates.json',
            'docs/catalog/summary.json',
        }
        for path in compact:
            with self.subTest(path=path):
                if path in machine_json:
                    compact_raw = (decode_source_catalog(compact[path]) if path == SOURCE_PATH
                                   else compact[path].encode('utf-8'))
                    legacy_raw = (decode_source_catalog(legacy[path]) if path == SOURCE_PATH
                                  else legacy[path].encode('utf-8'))
                    self.assertEqual(json.loads(compact_raw), json.loads(legacy_raw))
                    self.assertLessEqual(len(compact_raw), len(legacy_raw))
                else:
                    self.assertEqual(compact[path], legacy[path])
        self.assertLess(len(decode_source_catalog(compact[SOURCE_PATH])),
                        len(decode_source_catalog(legacy[SOURCE_PATH])))
        query_inputs = ('sources.json.gz', 'projects.json', 'files.csv', 'endpoints.csv')
        observed = []
        for outputs in (legacy, compact):
            for name in query_inputs:
                path = 'docs/catalog/' + name
                catalog.atomic_write(self.root / path, outputs[path])
            observed.append(catalog.query_catalog('CompactInventory', limit=20))
        self.assertEqual(observed[0], observed[1])

    def test_migrated_package_inventory_references_and_rendered_navigation(self):
        packages = (
            "research/prefixes/forward-core",
            "research/prefixes/forward-invariant-census",
            "research/prefixes/enriched-state-limits",
            "research/prefixes/cycle-anatomy",
            "research/prefixes/delay-witnesses",
            "research/prefixes/statement-fidelity",
            "research/certificates/prefix-chain-audit",
        )
        for index, package in enumerate(packages):
            self.write(package + "/REPORT.md", "# Preserved computation\nCOMPUTED. Finite controls only.\n")
            self.write(package + "/src/run.py", "print('fixture')\n")
            self.write(package + "/data/rows.txt", "1 2 3\n")
            self.write(f"reports/DirectoryCitation{index}.md",
                       f"# Directory citation\n[Package](../{package}/).\n")
            self.write(f"reports/FileCitation{index}.md",
                       f"# File citation\n[Program](../{package}/src/run.py).\n")
        self.write("research/prefixes/sprint-overview.md", "# Historical overview\n")
        self.write("research/checkpoints/unrelated/run.py", "print('historical')\n")
        self.write("research/prefixes/unrelated/run.py", "print('unrelated')\n")
        self.write("research/certificates/README.md", "# Certificate navigation\n")
        self.write("reports/BroadResearchCitation.md",
                   "# Broad citations\nresearch/ research/prefixes/ research/certificates/ "
                   "research/prefixes/sprint-overview.md research/checkpoints/unrelated/run.py "
                   "research/prefixes/unrelated/run.py.\n")
        outputs, _ = catalog.render()
        files = {row['path']: row for row in csv.DictReader(io.StringIO(outputs['docs/catalog/files.csv']))}
        sources = {row['path']: row for row in json.loads(decode_source_catalog(outputs['docs/catalog/sources.json.gz']))}
        index = outputs['docs/COMPUTATION_INDEX.md']
        self.assertIn("**8 reproduction folders, 24 files.**", index)
        for number, package in enumerate(packages):
            with self.subTest(package=package):
                self.assertEqual(files[package + '/src/run.py']['kind'], 'computation-source')
                report = sources[package + '/REPORT.md']
                self.assertEqual(report['status'], 'computation-without-lean-mapping')
                self.assertFalse(report['complete_document_formalization_asserted'])
                directory_citation = f'reports/DirectoryCitation{number}.md'
                file_citation = f'reports/FileCitation{number}.md'
                for path in (directory_citation, file_citation):
                    self.assertEqual(sources[path]['computation_bundles'], [package])
                row = next(line for line in index.splitlines() if line.startswith('| ' + catalog.link(package) + ' |'))
                self.assertIn(' | 3 | 1 | 2 | ', row)
                for path in (package + '/REPORT.md', directory_citation, file_citation):
                    self.assertIn(catalog.link(path), row)
        self.assertEqual(sources['reports/BroadResearchCitation.md']['computation_bundles'], [])
        self.assertNotIn('| ' + catalog.link('research/prefixes') + ' |', index)
        self.assertNotIn('| ' + catalog.link('research/checkpoints/unrelated') + ' |', index)
        directory_index = outputs['docs/FILE_INDEX.md']
        self.assertIn('| `research/` |', directory_index)
        self.assertIn('| `reproduction/` |', directory_index)
        self.assertNotIn('| `sprint/` |', directory_index)


    def test_every_source_hash_uses_original_bytes_including_unextracted_pdf(self):
        pdf = 'calculation/new_structures/Case/paper.pdf'
        raw = b'%PDF-1.4\n\xff\x00binary source bytes\n'
        (self.root / pdf).write_bytes(raw); self.paths.append(pdf)
        crlf = 'calculation/new_structures/Case/original.txt'
        (self.root / crlf).write_bytes(b'First line\r\nSecond line\r\n'); self.paths.append(crlf)
        files, _, sources, *_ = catalog.inventory()
        by_path = {row['path']: row for row in files}
        for source in sources:
            with self.subTest(source=source['path']):
                self.assertEqual(source['source_sha256'], by_path[source['path']]['sha256'])
                self.assertEqual(source['source_sha256'],
                                 hashlib.sha256((self.root / source['path']).read_bytes()).hexdigest())
        record = next(row for row in sources if row['path'] == pdf)
        self.assertFalse(record['text_extracted'])
        self.assertEqual(record['status'], 'unextracted-paper-needs-review')
        self.assertNotEqual(record['source_sha256'], hashlib.sha256(b'').hexdigest())

    def test_registry_counts_do_not_create_a_source_coverage_assessment(self):
        self.write('results/PaperA.md', '# PaperA\nLEAN-VERIFIED.\n')
        self.write('reports/PaperProofCoverage.md',
                   '# Bundles\n| Bundle | Lean modules | Registered endpoints |\n'
                   '| --- | ---: | ---: |\n'
                   '| [PaperA](../lean/registry.d/PaperA.json) | 7 | 24 |\n'
                   '\n# Statements\n| [Case](../results/Case.md) | **Computed source**: finite experiment. | Separate scope. |\n')
        mapping = catalog.existing_coverage()
        self.assertNotIn('results/PaperA.md', mapping)
        self.assertIn('finite experiment', mapping['results/Case.md']['assessment'])

    def test_metadata_is_not_a_missing_theorem_and_recovery_context_is_retained(self):
        self.write('docs/audit/reference_audit.json', '{"errors":[]}\n')
        self.write('calculation/new_structures/Case/reproduction_receipt.json', '{"bounded":true}\n')
        self.write('calculation/new_structures/Case/RECOVERY.md', '# Recovery\nCOMPUTED finite replay.\n')
        files, *_ = catalog.inventory()
        rows = {row['path']: row for row in files}
        self.assertEqual(rows['docs/audit/reference_audit.json']['evidence_status'],
                         'maintenance-or-build-input')
        raw = rows['calculation/new_structures/Case/reproduction_receipt.json']
        self.assertEqual(raw['evidence_status'], 'artifact-needs-statement-mapping')
        self.assertIn('calculation/new_structures/Case/RECOVERY.md', raw['context_documents'].split(';'))

    def test_canonical_proof_redirect_has_one_underlying_source(self):
        self.write('calculation/new_structures/Case/PROOF.md', '# Canonical\nPAPER PROOF.\n')
        alias = 'calculation/alias/PROOF.md'
        self.write(alias, '# Redirect\nSee the canonical proof.\n')
        canonical = 'calculation/new_structures/Case/PROOF.md'
        self.write('docs/consolidation.json', json.dumps({'aliases': [
            {'alias': alias, 'canonical': canonical, 'kind': 'proof-redirect'}]}))
        files, _, sources, *_ = catalog.inventory()
        source = next(row for row in sources if row['path'] == alias)
        self.assertEqual(source['status'], 'source-cross-reference')
        self.assertEqual(source['canonical_source'], canonical)
        self.assertEqual(next(row for row in files if row['path'] == alias)['canonical_alias'], canonical)

    def test_four_table_rows_preserve_secondary_source_and_primary_review(self):
        self.write('reports/Case.md', '# Case companion\nPAPER PROOF.\n')
        self.write('reports/PaperProofCoverage.md',
                   '| [Case](../results/Case.md) / [report](Case.md) | **Formalized subset**: PaperA proves the finite claim. | Controls remain computational. |\n')
        self.write('reports/PaperProofLegacyAudit.md',
                   '# Existing coverage\n| Source and paper claims | Formal coverage | Scope |\n'
                   '| --- | --- | --- |\n| Case | PaperA finite endpoint. | No decimal witness is claimed. |\n')
        mapping = catalog.existing_coverage()
        self.assertEqual(len(mapping['reports/Case.md']['audit_rows']), 2)
        self.assertEqual(len(mapping['results/Case.md']['audit_rows']), 2)
        self.assertIn('Formalized subset', mapping['reports/Case.md']['assessment'])
        rows = catalog.all_audit_rows([
            {'audit_rows': mapping['reports/Case.md']['audit_rows']},
            {'audit_rows': mapping['results/Case.md']['audit_rows']}])
        self.assertEqual(len(rows), 2)
        self.assertEqual(rows[0]['sources'], ['reports/Case.md', 'results/Case.md'])


class RecoveredCatalogScopeTests(IsolatedCatalogMetadataTests):
    def test_research_checkpoints_and_verification_evidence_keep_distinct_roles(self):
        status, _ = catalog.source_status('research/Case/NOTES.md', 'A proposed construction.', set(), {}, {})
        self.assertEqual(status, 'unclassified-research-needs-review')
        self.assertEqual(catalog.context_documents('research/Case/run.log',
                         {'research/Case/CHECKPOINT.md'}), ['research/Case/CHECKPOINT.md'])
        for path in ('reports/research/P8ReturnReachability/verification.json',
                     'reports/research/V3NumericalReturn/verification.json',
                     'research/4363-t72-numeric-return/verification-excerpt.log',
                     'reports/research/W20ScalarT240/source_manifest.json',
                     'reports/research/W20OuterTriple/verification.json',
                     'reports/research/LayeredDomainCompleteness/semantic_review.json',
                     'reports/research/W20ScalarT240InnerColumns/source-migration.json',
                     'reports/research/W20Charge/source_manifest.json',
                     'reports/research/W20Joint44/precompile-manifest.json',
                     'reports/research/W20ScalarT240ScalarSuffix/repair-history.json',
                     'reports/research/W20PrefixPhysical/source_manifest.json',
                     'reports/research/W20ScalarT240PhaseMass/canonical-policy-failure.json',
                     'reports/research/W20Assembly/source_manifest.json',
                     'reports/research/Actual196ObservationObstructions/source_manifest.json',
                     'reports/research/F86UniformCaps/merged773/source_binding.json',
                     'reports/research/W20ScalarT240FourthPhysical/verification.json',
                     'reports/research/W20PairedEndSupport/source_manifest.json',
                     'reports/research/Actual196FoldedDFAMinimumStates/publication_manifest.json',
                     'docs/audit/active_integration_binding.json',
                     'research/checkpoints/f86-offline-20261224/continuation.json',
                     'research/checkpoints/494839-w20-support/manifest.json',
                     'research/checkpoints/494839-w20-outer-head/verification/build1_Tail.log'):
            self.assertEqual(catalog.file_evidence_status(path, {'kind': 'data-or-support'}, set(), {}),
                             'maintenance-or-build-input')
        self.assertEqual(catalog.file_evidence_status('research/Case/raw_results.json',
                         {'kind': 'data-or-support'}, set(), {}), 'artifact-needs-statement-mapping')
        self.assertEqual(catalog.file_evidence_status(
                         'research/checkpoints/494839-w20-outer-head/outer_pair_profiles.json',
                         {'kind': 'data-or-support'}, set(), {}), 'artifact-needs-statement-mapping')
        self.assertEqual(catalog.file_evidence_status(
                         'reports/research/W20Joint44/input-row239.json',
                         {'kind': 'data-or-support'}, set(), {}), 'artifact-needs-statement-mapping')
        self.assertEqual(catalog.file_evidence_status(
                         'research/checkpoints/494839-w20-paired-ends/cost_from_existing_tables.json',
                         {'kind': 'data-or-support'}, set(), {}), 'artifact-needs-statement-mapping')
        self.assertEqual(catalog.file_evidence_status(
                         'research/checkpoints/4363-t240-fifth/fifth-graph.json',
                         {'kind': 'data-or-support'}, set(), {}), 'artifact-needs-statement-mapping')

    def test_manual_pdf_assessment_does_not_remain_labeled_unread(self):
        source = {'path': 'paper.pdf', 'status': 'computation-without-lean-mapping',
                  'text_extracted': False, 'curated_review': {'manual_review': True}}
        description = catalog.source_review_description(source)
        self.assertIn('manual source review', description)
        self.assertNotIn('not been extracted or statement-reviewed', description)

    def test_audit_open_and_excluded_source_claims_are_not_promoted(self):
        examples = [
            ('**Open.** Need the complete path theorem.', '', 'open'),
            ('PaperA proves the flux law.', 'Factorial counts are not separately formalized.', 'partial'),
            ('PaperA proves the crossing law.', 'RLE semantics and finite-horizon experiments are outside the bundle.', 'partial'),
            ('PaperA proves the conditional checker.', 'No decimal witness is claimed.', 'scoped'),
            ('Relevant framework exists; compare the exact source statement.', '', 'review'),
        ]
        for mapping, qualification, expected in examples:
            with self.subTest(mapping=mapping, qualification=qualification):
                self.assertEqual(catalog.audit_state(mapping, qualification, {'PaperA'}), expected)

    def test_registry_origins_resolve_current_documents_and_preserve_historical_pairs(self):
        projects = {
            'Band': {'scope': 'Exact conditional band statement.',
                     'origin': {'source': ['reports/Band.md']}},
            'Named': {'scope': 'A finite theorem.', 'origin': {'source': ['REPORT_213.md']}},
            'Old': {'scope': 'Historical theorem.',
                    'origin': {'source': [['archive/ref', 'proofs/Old.lean']]}},
        }
        origins = {key: 'lean/registry.json' for key in projects}
        links = catalog.registry_origin_links(projects, origins, {'reports/Band.md', 'reports/REPORT_213.md'})
        self.assertEqual(links['reports/Band.md'][0]['project'], 'Band')
        self.assertEqual(links['reports/REPORT_213.md'][0]['project'], 'Named')
        self.assertEqual(links['reports/Band.md'][0]['scope'], projects['Band']['scope'])
        self.assertEqual(len(links), 2)
        projects['Band']['origin']['source'] = ['reports/Missing.md']
        with self.assertRaisesRegex(ValueError, 'Missing registry origin document'):
            catalog.registry_origin_links(projects, origins, {'reports/Band.md'})

    def test_unique_endpoint_index_retains_all_owners_without_guessing_definitions(self):
        projects = [
            {'name': 'One', 'registry': 'lean/registry.json', 'roots': ['P196.One.Root'],
             'endpoints': ['Shared.theorem', 'One.only'],
             'endpoint_modules': {'One.only': 'P196.One.Definition'}},
            {'name': 'Two', 'registry': 'lean/registry.d/Two.json', 'roots': ['P196.Two.Root'],
             'endpoints': ['Shared.theorem'], 'endpoint_modules': {}},
        ]
        rows = {row['endpoint']: row for row in catalog.endpoint_index(projects)}
        self.assertEqual(len(rows), 2)
        self.assertEqual(rows['Shared.theorem']['registered_projects'], 'One;Two')
        self.assertEqual(rows['Shared.theorem']['declared_definition_modules'], '')
        self.assertEqual(rows['One.only']['declared_definition_modules'], 'P196.One.Definition')



if __name__ == "__main__":
    unittest.main()
