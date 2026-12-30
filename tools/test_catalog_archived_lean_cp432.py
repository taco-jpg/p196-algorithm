"""Exact CP432 raw source custody: rejected originals and uninvoked successors only."""
import collections
import copy
import json
from pathlib import Path
import tempfile
import unittest

import catalog_archived_lean as archive
from frozen_test_inputs import fixture_root


class CP432ArchiveTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        original = fixture_root("catalogue-cp432")
        manifest = json.loads((original / archive.MANIFEST).read_bytes())
        self.entry = copy.deepcopy(next(row for row in manifest['checkpoints'] if row.get('layout') == archive.CP432_LAYOUT))
        files = list(self.entry['git_blobs']) + [archive.CP432_ROOT + '/' + n for n in archive.CP432_EVIDENCE]
        for name in files:
            self.write(name, (original / name).read_bytes())
        self.save()

    def write(self, name, raw):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(raw)

    def save(self):
        self.write(archive.MANIFEST, json.dumps({'schema': 1, 'checkpoints': [self.entry]}).encode())

    def paths(self):
        return {p.relative_to(self.root).as_posix() for p in self.root.rglob('*') if p.is_file()}

    def load(self):
        return archive.load(self.root, self.paths())

    def test_exact_48_current_original_records_remain_inert(self):
        result = self.load()
        self.assertEqual(set(result), set(self.entry['git_blobs']))
        self.assertEqual(collections.Counter(role for role, _ in result.values()),
                         {'archived-inert-attempt': 15, 'archived-inert-source-only': 33})
        self.assertEqual(archive.partition(self.paths(), set(), result), set())
        refs = [(p, m) for p, (_, imports) in result.items() for m in imports]
        archive.check_imports(refs, set(), result, lambda m: 'lean/' + m.replace('.', '/') + '.lean')

    def test_changed_original_or_successor_fails_even_if_repinned(self):
        for role in ('archived-inert-attempt', 'archived-inert-source-only'):
            name = next(name for name, r in self.entry['roles'].items() if r == role)
            raw = (self.root/name).read_bytes()
            self.write(name, raw+b'\n')
            self.entry['git_blobs'][name] = archive.git_blob(raw+b'\n')
            self.save()
            with self.assertRaisesRegex(ValueError, 'CP432 original raw bytes/role differ'):
                self.load()
            self.write(name, raw)
            self.entry['git_blobs'][name] = archive.git_blob(raw)
            self.save()

    def test_rejected_original_cannot_be_promoted(self):
        name = next(name for name, role in self.entry['roles'].items() if role == 'archived-inert-attempt')
        self.entry['roles'][name] = 'archived-original-checked-source'
        self.save()
        with self.assertRaisesRegex(ValueError, 'CP432 original raw bytes/role differ'):
            self.load()

    def test_modified_batch_cannot_forge_native_pass_even_if_manifest_repinned(self):
        rel = 'original43/BATCH_RECEIPT.json'
        name = archive.CP432_ROOT + '/' + rel
        body = json.loads((self.root/name).read_bytes())
        next(row for row in body['results'] if row['status'] == 'REJECTED')['status'] = 'PASS'
        raw = json.dumps(body).encode()
        self.write(name, raw)
        self.entry['evidence_git_blobs'][rel] = archive.git_blob(raw)
        self.save()
        with self.assertRaisesRegex(ValueError, 'CP432 checkpoint/evidence pins differ'):
            self.load()

    def test_changed_packet_or_historical_revision_evidence_fails(self):
        for rel in ('semantic43_copied/INDEX.json', 'root61_fifteen_refined_current/EXACT_REVISIONS.json'):
            name = archive.CP432_ROOT + '/' + rel
            raw = (self.root/name).read_bytes()
            self.write(name, raw+b' ')
            with self.assertRaisesRegex(ValueError, 'CP432 original evidence bytes differ'):
                self.load()
            self.write(name, raw)

    def test_missing_source_or_extra_manifest_raw_fails_closed(self):
        name = next(iter(self.entry['git_blobs']))
        raw = (self.root/name).read_bytes()
        (self.root/name).unlink()
        with self.assertRaisesRegex(ValueError, 'missing pinned file'):
            self.load()
        self.write(name, raw)
        name = archive.CP432_ROOT + '/unreviewed.lean'
        self.write(name, b'')
        self.entry['roles'][name] = 'archived-inert-source-only'
        self.entry['git_blobs'][name] = archive.git_blob(b'')
        self.save()
        with self.assertRaisesRegex(ValueError, 'CP432 exact raw inventory differs'):
            self.load()

    def test_active_boundary_and_unknown_raw(self):
        result = self.load()
        name = next(iter(result))
        with self.assertRaisesRegex(ValueError, 'archive overlaps active registry'):
            archive.partition(self.paths(), {name}, result)
        with self.assertRaisesRegex(ValueError, 'Missing repository Lean imports'):
            archive.check_imports([('lean/P196/Active.lean', 'P196.W20ScalarT240.Terminal61EightTwelveFifteenClosedAlgebra')],
                                  {'lean/P196/Active.lean'}, result, lambda _m: name)
        with self.assertRaisesRegex(ValueError, 'outside pinned checkpoint closure'):
            archive.check_imports([(name, 'P196.Unpinned')], set(), result, lambda _m: '')
        self.write(archive.CP432_ROOT + '/other.lean', b'')
        with self.assertRaisesRegex(ValueError, 'Lean registry mismatch'):
            archive.partition(self.paths(), set(), result)


    def test_physical_subject_routes_preserve_exact_original_scope(self):
        before = self.load()
        for original in sorted(self.paths() - {archive.MANIFEST}):
            current = archive.current_path(set(), original)
            self.assertNotEqual(current, original)
            raw = (self.root / original).read_bytes()
            self.write(current, raw)
            (self.root / original).unlink()
        after = self.load()
        self.assertEqual(after, {archive.current_path(set(), name): value
                                 for name, value in before.items()})
        self.assertEqual(archive.partition(self.paths(), set(), after), set())
        original = next(iter(self.entry['git_blobs']))
        current = archive.current_path(set(), original)
        self.write(original, (self.root / current).read_bytes())
        with self.assertRaisesRegex(ValueError, 'ambiguous original/current archive path'):
            self.load()


if __name__ == '__main__':
    unittest.main()
