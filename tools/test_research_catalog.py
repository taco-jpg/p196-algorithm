"""Regression tests for complete, non-destructive catalog generation."""
import copy
import gzip
import hashlib
import io
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest import mock
import warnings
import zipfile

import research_catalog as catalog
import check_references


class CatalogBoundaryTests(unittest.TestCase):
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
                 mock.patch.object(catalog, 'load_registry', return_value=(projects, {'Fixture': 'lean/registry.json'})):
                with self.assertRaisesRegex(ValueError, 'Missing repository Lean imports'): catalog.inventory()

    def test_only_named_generated_outputs_skip_fingerprinting(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory); source = root / 'docs/catalog/extra.json'
            source.parent.mkdir(parents=True); source.write_bytes(b'{"unique":true}\n')
            with mock.patch.object(catalog, 'ROOT', root), \
                 mock.patch.object(catalog, 'git', return_value=b'docs/catalog/extra.json\0'), \
                 mock.patch.object(catalog, 'load_registry', return_value=({}, {})), \
                 mock.patch.object(catalog, 'existing_coverage', return_value={}), \
                 mock.patch.object(catalog.source_coverage, 'enrich_sources', return_value={}):
                files, *_ = catalog.inventory()
            row = next(r for r in files if r['path'] == 'docs/catalog/extra.json')
            self.assertEqual(row['sha256'], hashlib.sha256(source.read_bytes()).hexdigest())
            self.assertEqual(len([r for r in files if not r['sha256']]), len(catalog.GENERATED))


if __name__ == '__main__': unittest.main()
