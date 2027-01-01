"""Keep catalog presentation English without changing source identities or scope."""
import copy
import hashlib
import json
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch

import research_catalog as catalog


class CatalogDocumentationLanguageTests(unittest.TestCase):
    def setUp(self):
        temporary = tempfile.TemporaryDirectory(prefix='p196-catalog-language-')
        self.addCleanup(temporary.cleanup)
        self.root = Path(temporary.name)
        self.paths = []
        self.write('lean/registry.json', json.dumps({'projects': {}}))
        (self.root / 'lean/registry.d').mkdir()
        self.write('docs/catalog/coverage_annotations.json', json.dumps({'coverage_documents': []}))
        self.write('reports/PaperProofCoverage.md', '# Existing statement assessments\n')
        self.root_patch = patch.object(catalog, 'ROOT', self.root)
        self.git_patch = patch.object(catalog, 'git', lambda *args: ('\0'.join(self.paths) + '\0').encode())
        self.root_patch.start()
        self.git_patch.start()
        self.addCleanup(self.root_patch.stop)
        self.addCleanup(self.git_patch.stop)

    def write(self, name, text):
        target = self.root / name
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text)
        if name not in self.paths:
            self.paths.append(name)
        return target

    def registered_project(self, path='lean/registry.d/Fixture.json', scope='Finite scope only.'):
        entry = {'title': 'Finite fixture', 'scope': scope, 'draft': True,
                 'roots': ['P196.Fixture'], 'modules': ['P196.Fixture'],
                 'endpoints': ['P196.Fixture.truth'],
                 'endpoint_modules': {'P196.Fixture.truth': 'P196.Fixture'},
                 'origin': {'source': 'reports/Frozen.md', 'status': 'Source review pending.'}}
        document = {'projects': {'Fixture': entry}} if path == 'lean/registry.json' else {'Fixture': entry}
        self.write(path, json.dumps(document, ensure_ascii=False))
        self.write('lean/P196/Fixture.lean', 'namespace P196.Fixture\ntheorem truth : True := True.intro\nend P196.Fixture\n')
        return document

    def registry_translation(self, path, pointer, original, english):
        self.write('docs/registry_english.json', json.dumps({
            'schema': 1, 'translations': [{'path': path, 'pointer': pointer,
                'original_sha256': hashlib.sha256(original.encode()).hexdigest(),
                'english': english}]}))

    def frozen_document(self, original='# Scope \u548c limits\n\nLabel: UNDECIDED.\n\nTheorem: finite scope \u548c remaining obligations.\nHistorical failure \u548c no proof claim.\n'):
        name = 'reports/Frozen.md'
        companion = 'reports/Frozen.en.md'
        raw = self.write(name, original).read_bytes()
        translated = '> **English reading copy.** Original evidence is retained.\n\n' + original.replace('\u548c', 'and')
        self.write(companion, translated)
        self.write('docs/audit/documentation_language_exceptions.json', json.dumps({
            'schema': 1, 'exceptions': [{'path': name,
                'sha256': hashlib.sha256(raw).hexdigest(), 'english_companion': companion,
                'reason': 'Exact frozen source snapshot; English reading copy supplied.'}]}))
        return name, companion, raw

    @staticmethod
    def records(inventory):
        files, _, sources, *_ = inventory
        return {row['path']: row for row in files}, {row['path']: row for row in sources}

    def test_fragment_translation_changes_only_display_fields(self):
        path = 'lean/registry.d/Fixture.json'
        original_scope = 'Finite scope \u548c no infinite conclusion.'
        document = self.registered_project(path, original_scope)
        raw = (self.root / path).read_bytes()
        self.registry_translation(path, ['Fixture', 'scope'], original_scope,
                                  'Finite scope and no infinite conclusion.')
        projects, origins = catalog.load_registry()
        expected = copy.deepcopy(document['Fixture'])
        expected['scope'] = 'Finite scope and no infinite conclusion.'
        self.assertEqual(projects, {'Fixture': expected})
        self.assertEqual(origins, {'Fixture': path})
        self.assertEqual((self.root / path).read_bytes(), raw)
        self.assertEqual(document['Fixture']['scope'], original_scope)

    def test_base_registry_translation_retains_roots_endpoints_and_original_bytes(self):
        path = 'lean/registry.json'
        original_scope = 'A bound \u548c a pending conclusion.'
        document = self.registered_project(path, original_scope)
        raw = (self.root / path).read_bytes()
        self.registry_translation(path, ['projects', 'Fixture', 'scope'], original_scope,
                                  'A bound and a pending conclusion.')
        projects, origins = catalog.load_registry()
        for field in ('roots', 'modules', 'endpoints', 'endpoint_modules', 'draft', 'origin'):
            self.assertEqual(projects['Fixture'][field], document['projects']['Fixture'][field])
        self.assertEqual(origins['Fixture'], path)
        self.assertEqual((self.root / path).read_bytes(), raw)

    def test_stale_registry_translation_is_rejected(self):
        path = 'lean/registry.d/Fixture.json'
        self.registered_project(path, 'Changed scope \u548c no infinite conclusion.')
        self.registry_translation(path, ['Fixture', 'scope'], 'Original scope \u548c no infinite conclusion.',
                                  'Original scope and no infinite conclusion.')
        with self.assertRaisesRegex(ValueError, 'SHA-256|digest|checksum|hash'):
            catalog.load_registry()

    def test_companion_routes_display_text_but_retains_original_status_and_identity(self):
        self.registered_project()
        original = ('# Scope \u548c limits\n\nLabel: UNDECIDED.\n\n'
                    'Theorem: Fixture finite scope \u548c remaining obligations.\n'
                    'Historical failure \u548c no proof claim.\n')
        self.write('reports/Frozen.md', original)
        _, before = self.records(catalog.inventory())
        path, companion, raw = self.frozen_document(original)
        files, after = self.records(catalog.inventory())
        record = after[path]
        for field in ('path', 'status', 'author_labels', 'declared_labels', 'candidate_projects',
                      'candidate_project_evidence', 'origin_mappings', 'classification_basis',
                      'complete_document_formalization_asserted'):
            self.assertEqual(record[field], before[path][field], field)
        self.assertEqual(record['source_sha256'], hashlib.sha256(raw).hexdigest())
        self.assertEqual(record['source_sha256'], files[path]['sha256'])
        self.assertEqual(record['text_source_path'], companion)
        self.assertEqual(record['text_source_sha256'], files[companion]['sha256'])
        self.assertEqual(record['title'], 'Scope and limits')
        self.assertNotIn('\u548c', json.dumps(record, ensure_ascii=False))
        self.assertTrue(record['prose_extracted'])
        for key in ('scope_and_open_passages', 'failure_and_correction_passages'):
            for passage in record[key]:
                self.assertEqual(passage['text_source_line'], passage['line'] + 2)
        self.assertEqual(record['claim_headings'][0]['line_in_original_body'], 5)
        self.assertEqual(record['claim_headings'][0]['text_source_line'], 7)
        self.assertEqual((self.root / path).read_bytes(), raw)
        self.assertIn(companion, catalog.source_review_description(record))

    def test_changed_frozen_source_cannot_inherit_the_reading_copy_binding(self):
        path, _, _ = self.frozen_document()
        with (self.root / path).open('a') as stream:
            stream.write('Changed source.\n')
        with self.assertRaisesRegex(ValueError, 'Frozen source SHA-256 changed'):
            catalog.inventory()

    def test_line_mismatch_cannot_create_misleading_excerpt_locations(self):
        _, companion, _ = self.frozen_document()
        with (self.root / companion).open('a') as stream:
            stream.write('An extra unmapped prose line.\n')
        with self.assertRaisesRegex(ValueError, 'preserve source body line correspondence'):
            catalog.inventory()

    def test_lean_snapshot_keeps_bytes_status_and_record_without_comment_excerpts(self):
        path = 'research/checkpoints/Example/Draft.lean.txt'
        raw = ('/-\n# Pending \u548c finite\nLabel: UNDECIDED.\n'
               'Theorem: a scope \u548c an unresolved condition.\n-/\n'
               'theorem example : True := True.intro\n')
        self.write(path, raw)
        files, records = self.records(catalog.inventory())
        record = records[path]
        self.assertEqual(record['content_type'], 'lean-source-snapshot')
        self.assertEqual(record['record_kind'], 'plain-text-record')
        self.assertFalse(record['prose_extracted'])
        self.assertTrue(record['text_extracted'])
        self.assertEqual(record['status'], catalog.source_status(path, raw, set(), {}, {})[0])
        self.assertEqual(record['source_sha256'], hashlib.sha256(raw.encode()).hexdigest())
        self.assertEqual(record['source_sha256'], files[path]['sha256'])
        self.assertEqual(record['title'], 'Draft.lean')
        for field in ('scope_and_open_passages', 'failure_and_correction_passages',
                      'label_evidence', 'claim_headings'):
            self.assertEqual(record[field], [])
        self.assertNotIn('\u548c', json.dumps(record, ensure_ascii=False))
        self.assertEqual((self.root / path).read_text(), raw)

    def test_ordinary_text_document_keeps_its_existing_excerpts_and_source_identity(self):
        path = 'research/checkpoints/Example/notes.txt'
        raw = '# Ordinary notes\nAn unresolved finite condition.\n'
        self.write(path, raw)
        files, records = self.records(catalog.inventory())
        record = records[path]
        self.assertEqual(record['title'], 'Ordinary notes')
        self.assertEqual(record['scope_and_open_passages'], [{'line': 2, 'text': 'An unresolved finite condition.'}])
        self.assertNotIn('content_type', record)
        self.assertNotIn('text_source_path', record)
        self.assertEqual(record['source_sha256'], files[path]['sha256'])

    def test_presentation_note_does_not_hide_existing_fallback_scope(self):
        source = {'path': 'reports/Frozen.md', 'status': 'paper-without-lean-mapping',
                  'text_source_path': 'reports/Frozen.en.md',
                  'coverage_assessment': {'assessment': 'Only a bounded statement is covered.'},
                  'candidate_projects': []}
        description = catalog.source_review_description(source)
        self.assertIn('Only a bounded statement is covered.', description)
        self.assertIn('reports/Frozen.en.md', description)

    def test_subject_fragment_preserves_explicit_identity_and_reading_copy_navigation(self):
        path = 'lean/registry.d/boundaries/uniform-caps/finite-example.json'
        scope = 'Finite scope \u548c no infinite conclusion.'
        document = self.registered_project(path, scope)
        original, companion, _ = self.frozen_document()
        raw = (self.root / path).read_bytes()
        self.registry_translation(path, ['Fixture', 'scope'], scope,
                                  'Finite scope and no infinite conclusion.')
        inventory = catalog.inventory()
        project = inventory[1][0]
        _, sources = self.records(inventory)
        self.assertEqual(project['name'], 'Fixture')
        self.assertEqual(project['registry'], path)
        self.assertEqual(project['display_name'], 'Finite example')
        self.assertEqual(project['subject'], 'boundaries/uniform-caps')
        self.assertEqual(project['citation_anchor'], 'fixture')
        self.assertEqual(project['status'], 'registered-draft')
        self.assertEqual(project['scope'], 'Finite scope and no infinite conclusion.')
        for field in ('roots', 'modules', 'endpoints', 'endpoint_modules', 'origin'):
            self.assertEqual(project[field], document['Fixture'][field], field)
        description = catalog.source_review_description(sources[original], {'Fixture': project})
        self.assertIn('[Finite example](DRAFT_INDEX.md#fixture)', description)
        self.assertIn(companion, description)
        self.assertEqual((self.root / path).read_bytes(), raw)

    def test_subject_fragments_cannot_hide_duplicate_explicit_project_keys(self):
        self.registered_project('lean/registry.d/boundaries/first-result.json')
        self.registered_project('lean/registry.d/carry/second-result.json')
        with self.assertRaisesRegex(ValueError, 'Duplicate registered project: Fixture'):
            catalog.load_registry()

    def test_translated_scope_cannot_change_raw_source_relationships(self):
        path = 'lean/registry.d/boundaries/uniform-caps/finite-example.json'
        scope = 'Conditional scope \u548c reports/RawProof.md only.'
        self.registered_project(path, scope)
        raw = (self.root / path).read_bytes()
        self.write('reports/Frozen.md', '# Origin evidence\nNo complete-paper claim.\n')
        self.write('reports/RawProof.md', '# Raw scope source\nConditional claim only.\n')
        self.write('reports/NovelProof.md', '# Other source\nUnresolved claim only.\n')
        observations = []
        for displayed in ('Conditional scope and reports/RawProof.md only.',
                          'Conditional scope and reports/NovelProof.md only.'):
            with self.subTest(displayed=displayed):
                self.registry_translation(path, ['Fixture', 'scope'], scope, displayed)
                inventory = catalog.inventory()
                project = inventory[1][0]
                _, sources = self.records(inventory)
                self.assertEqual(project['scope'], displayed)
                self.assertEqual(project['registry_named_sources'], ['reports/RawProof.md'])
                self.assertIn('Fixture', sources['reports/RawProof.md']['candidate_projects'])
                self.assertNotIn('Fixture', sources['reports/NovelProof.md']['candidate_projects'])
                self.assertEqual(sources['reports/Frozen.md']['origin_mappings'][0]['scope'], displayed)
                fields = ('status', 'candidate_projects', 'candidate_project_evidence',
                          'classification_basis', 'source_sha256')
                observations.append({name: {field: sources[name][field] for field in fields}
                                     for name in ('reports/Frozen.md', 'reports/RawProof.md',
                                                  'reports/NovelProof.md')})
                self.assertEqual((self.root / path).read_bytes(), raw)
        self.assertEqual(observations[0], observations[1])


    def test_trailing_blank_lines_preserve_catalog_evidence_coordinates(self):
        base = ('# Scope \u548c limits\n\nLabel: UNDECIDED.\n\n'
                'Theorem: finite scope \u548c remaining obligations.\n'
                'Historical failure \u548c no proof claim.')
        for ending in ('', '\n', '\n\n', '\n\n\n\n'):
            with self.subTest(ending=repr(ending)):
                original = base + ending
                path, companion, raw = self.frozen_document(original)
                files, sources = self.records(catalog.inventory())
                record = sources[path]
                self.assertEqual(record['source_sha256'], hashlib.sha256(raw).hexdigest())
                self.assertEqual(record['text_source_sha256'], files[companion]['sha256'])
                self.assertFalse(record['complete_document_formalization_asserted'])
                self.assertEqual((self.root / path).read_bytes(), raw)
                display = (self.root / companion).read_text().splitlines()
                for key, line_key in (
                    ('scope_and_open_passages', 'line'),
                    ('failure_and_correction_passages', 'line'),
                    ('label_evidence', 'line_in_original_body'),
                    ('claim_headings', 'line_in_original_body'),
                ):
                    self.assertTrue(record[key], key)
                    for row in record[key]:
                        expected = original.splitlines()[row[line_key] - 1].strip().replace('\u548c', 'and')
                        self.assertEqual(row['text'], expected)
                        self.assertEqual(row['text_source_line'], row[line_key] + 2)
                        self.assertEqual(display[row['text_source_line'] - 1].strip(), expected)

    def test_trailing_blank_line_difference_is_still_rejected(self):
        _, companion, _ = self.frozen_document('# Scope \u548c limits\n\n')
        target = self.root / companion
        target.write_text(target.read_text().rstrip('\n') + '\n')
        with self.assertRaisesRegex(ValueError, 'preserve source body line correspondence'):
            catalog.inventory()

    def test_coverage_banner_and_final_blank_keep_both_numbering_contracts(self):
        annotation = ('<!-- organization:coverage start -->\n'
                      'Generated coverage annotation.\n'
                      '<!-- organization:coverage end -->\n\n')
        claim = 'Theorem: scope \u548c remaining obligation.'
        original = annotation + '# Scope\n\n' + claim + '\n\n'
        companion = ('> **English reading copy.** Historical source retained.\n\n'
                     + original.replace('\u548c', 'and'))
        record = {
            'path': 'reports/Frozen.md', 'status': 'UNDECIDED',
            'source_sha256': hashlib.sha256(original.encode()).hexdigest(),
            'claim_headings': [{'line_in_original_body': 3, 'text': claim}],
            'scope_and_open_passages': [{'line': 7, 'text': claim}],
        }
        old_identity = record['source_sha256']
        catalog.readable_source_fields(
            record, original, companion, 'reports/Frozen.en.md',
            hashlib.sha256(companion.encode()).hexdigest())
        self.assertEqual(record['status'], 'UNDECIDED')
        self.assertEqual(record['source_sha256'], old_identity)
        for key, line_key, original_line in (
            ('claim_headings', 'line_in_original_body', 3),
            ('scope_and_open_passages', 'line', 7),
        ):
            row = record[key][0]
            self.assertEqual(row[line_key], original_line)
            self.assertEqual(row['text_source_line'], 9)
            self.assertEqual(companion.splitlines()[8], row['text'])
            self.assertEqual(row['text'], claim.replace('\u548c', 'and'))

    def test_empty_reading_body_retains_identity_and_status(self):
        companion = '> **English reading copy.** Empty preserved source.\n\n'
        record = {'path': 'reports/Empty.md', 'status': 'UNDECIDED',
                  'source_sha256': hashlib.sha256(b'').hexdigest()}
        identity = record.copy()
        catalog.readable_source_fields(
            record, '', companion, 'reports/Empty.en.md',
            hashlib.sha256(companion.encode()).hexdigest())
        for key, value in identity.items():
            self.assertEqual(record[key], value)
        self.assertEqual(record['title'], 'Empty')




    def test_leading_blank_lines_preserve_catalog_evidence_coordinates(self):
        base = ('# Scope \u548c limits\n\nLabel: UNDECIDED.\n\n'
                'Theorem: finite scope \u548c remaining obligations.\n'
                'Historical failure \u548c no proof claim.\n')
        for leading in ('', '\n', '\n\n', '\n\n\n\n', ' \n\t\n'):
            with self.subTest(leading=repr(leading)):
                original = leading + base
                path, companion, raw = self.frozen_document(original)
                files, sources = self.records(catalog.inventory())
                record = sources[path]
                self.assertEqual(record['source_sha256'], hashlib.sha256(raw).hexdigest())
                self.assertEqual(record['text_source_sha256'], files[companion]['sha256'])
                self.assertFalse(record['complete_document_formalization_asserted'])
                self.assertEqual((self.root / path).read_bytes(), raw)
                display = (self.root / companion).read_text().splitlines()
                for key, line_key in (
                    ('scope_and_open_passages', 'line'),
                    ('failure_and_correction_passages', 'line'),
                    ('label_evidence', 'line_in_original_body'),
                    ('claim_headings', 'line_in_original_body'),
                ):
                    self.assertTrue(record[key], key)
                    for row in record[key]:
                        expected = original.splitlines()[row[line_key] - 1].strip().replace('\u548c', 'and')
                        self.assertEqual(row['text'], expected)
                        self.assertEqual(row['text_source_line'], row[line_key] + 2)
                        self.assertEqual(display[row['text_source_line'] - 1].strip(), expected)

    def test_blank_only_source_preserves_each_original_line(self):
        for original in ('\n', '\n\n', ' \n\t\n'):
            with self.subTest(original=repr(original)):
                companion = '> **English reading copy.** Preserved source.\n\n' + original
                record = {'path': 'reports/Blank.md', 'status': 'UNDECIDED',
                          'source_sha256': hashlib.sha256(original.encode()).hexdigest()}
                original_identity = record.copy()
                catalog.readable_source_fields(
                    record, original, companion, 'reports/Blank.en.md',
                    hashlib.sha256(companion.encode()).hexdigest())
                for key, value in original_identity.items():
                    self.assertEqual(record[key], value)
                self.assertEqual(record['title'], 'Blank')

    def test_extra_leading_blank_line_is_rejected(self):
        for original in ('# Scope \u548c limits\n', '\n\n# Scope \u548c limits\n'):
            with self.subTest(original=repr(original)):
                _, companion, _ = self.frozen_document(original)
                target = self.root / companion
                banner, body = target.read_text().split('\n\n', 1)
                target.write_text(banner + '\n\n\n' + body)
                with self.assertRaisesRegex(ValueError, 'preserve source body line correspondence'):
                    catalog.inventory()

    def test_missing_original_leading_blank_line_is_rejected(self):
        _, companion, _ = self.frozen_document('\n\n# Scope \u548c limits\n')
        target = self.root / companion
        banner, body = target.read_text().split('\n\n', 1)
        self.assertTrue(body.startswith('\n\n'))
        target.write_text(banner + '\n\n' + body[1:])
        with self.assertRaisesRegex(ValueError, 'preserve source body line correspondence'):
            catalog.inventory()

    def test_unbannered_copy_keeps_leading_line_coordinates(self):
        original = '\n\nTheorem: finite scope \u548c unresolved condition.\n'
        companion = original.replace('\u548c', 'and')
        record = {'path': 'reports/Frozen.md', 'status': 'UNDECIDED',
                  'source_sha256': hashlib.sha256(original.encode()).hexdigest(),
                  'claim_headings': [{'line_in_original_body': 3,
                                      'text': original.splitlines()[2]}]}
        catalog.readable_source_fields(
            record, original, companion, 'reports/Frozen.en.md',
            hashlib.sha256(companion.encode()).hexdigest())
        row = record['claim_headings'][0]
        self.assertEqual(row['line_in_original_body'], 3)
        self.assertEqual(row['text_source_line'], 3)
        self.assertEqual(row['text'], companion.splitlines()[2])
        self.assertEqual(record['status'], 'UNDECIDED')


if __name__ == '__main__':
    unittest.main()
