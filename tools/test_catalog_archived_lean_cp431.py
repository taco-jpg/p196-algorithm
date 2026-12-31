"""Original CP431 evidence must remain inert and content-bound."""
import copy
import json
from pathlib import Path
import tempfile
import unittest

import catalog_archived_lean as archive
from frozen_test_inputs import fixture_root


class CP431ArchiveTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        original = fixture_root("catalogue-cp431")
        manifest = json.loads((original / archive.MANIFEST).read_bytes())
        self.entry = copy.deepcopy(next(row for row in manifest['checkpoints'] if row.get('layout') == archive.CP431_LAYOUT))
        files = list(self.entry['git_blobs']) + [archive.CP431_ROOT + '/' + n for n in archive.CP431_EVIDENCE]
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

    def test_actual_six_source_only_no_active_registration(self):
        result = self.load()
        self.assertEqual(set(result), set(self.entry['git_blobs']))
        self.assertEqual(len(result), 6)
        self.assertEqual({role for role, _ in result.values()}, {'archived-inert-source-only'})
        self.assertEqual(archive.partition(self.paths(), set(), result), set())
        refs = [(p, m) for p, (_, imports) in result.items() for m in imports]
        archive.check_imports(refs, set(), result, lambda m: 'lean/' + m.replace('.', '/') + '.lean')

    def test_any_source_byte_change_fails(self):
        name = next(iter(self.entry['git_blobs']))
        raw = (self.root/name).read_bytes()
        self.write(name, raw+b'\n')
        self.entry['git_blobs'][name] = archive.git_blob(raw+b'\n')
        self.save()
        with self.assertRaisesRegex(ValueError, 'CP431 historical source bytes/role differ'):
            self.load()

    def test_evidence_repin_cannot_forge_acceptance(self):
        name = 'CHECKPOINT.json'
        path = archive.CP431_ROOT + '/' + name
        data = json.loads((self.root/path).read_bytes())
        data['new_subjects'][0]['status'] = 'PASS'
        altered = json.dumps(data).encode()
        self.write(path, altered)
        self.entry['evidence_git_blobs'][name] = archive.git_blob(altered)
        self.save()
        with self.assertRaisesRegex(ValueError, 'CP431 checkpoint/evidence pins differ'):
            self.load()

    def test_peer_review_mutation_fails(self):
        path = archive.CP431_ROOT + '/root61_ten_peer/REVIEW.json'
        self.write(path, (self.root/path).read_bytes()+b' ')
        with self.assertRaisesRegex(ValueError, 'CP431 original evidence bytes differ'):
            self.load()

    def test_role_cannot_be_promoted(self):
        name = next(iter(self.entry['roles']))
        self.entry['roles'][name] = 'archived-original-checked-source'
        self.save()
        with self.assertRaisesRegex(ValueError, 'CP431 historical source bytes/role differ'):
            self.load()

    def test_missing_raw_or_unknown_raw_fails_closed(self):
        name = next(iter(self.entry['git_blobs']))
        raw = (self.root/name).read_bytes()
        (self.root/name).unlink()
        with self.assertRaisesRegex(ValueError, 'missing pinned file'):
            self.load()
        self.write(name, raw)
        self.write(archive.CP431_ROOT + '/unreviewed.lean', b'')
        with self.assertRaisesRegex(ValueError, 'Lean registry mismatch'):
            archive.partition(self.paths(), set(), self.load())

    def test_active_import_cannot_use_inert_copy_and_closure_is_bounded(self):
        result = self.load()
        name = next(iter(result))
        with self.assertRaisesRegex(ValueError, 'archive overlaps active registry'):
            archive.partition(self.paths(), {name}, result)
        with self.assertRaisesRegex(ValueError, 'Missing repository Lean imports'):
            archive.check_imports([('lean/P196/Active.lean', 'P196.W20ScalarT240.Terminal57FiveSeventeenIncomingActual')],
                                  {'lean/P196/Active.lean'}, result, lambda _m: name)
        with self.assertRaisesRegex(ValueError, 'outside pinned checkpoint closure'):
            archive.check_imports([(name, 'P196.Unpinned')], set(), result, lambda _m: '')

    def test_manifest_extra_path_cannot_be_classified(self):
        name = archive.CP431_ROOT + '/other.lean'
        self.entry['git_blobs'][name] = archive.git_blob(b'')
        self.entry['roles'][name] = archive.CP431_ROLE
        self.write(name,b'')
        self.save()
        with self.assertRaisesRegex(ValueError, 'CP431 manifest contains unclassified paths'):
            self.load()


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



    def test_specific_phase_routes_precede_the_general_source_progress_route(self):
        root = "research/boundaries/terminal-carry/terminal-57-and-61/source-history/frozen-original/source-progress"
        for old, new in (("root61_eleven_fifteen", "phase-sixty-one-eleven-fifteen"),
                         ("root61_ten_peer", "phase-sixty-one-twelve-ten-review")):
            with self.subTest(old=old):
                original = archive.CP431_ROOT + "/" + old + "/REVIEW.json"
                current = root + "/" + new + "/REVIEW.json"
                self.assertEqual(archive.current_path(set(), original), current)
                self.assertEqual(archive.current_path({original}, original), original)
                self.assertEqual(archive.current_path({current}, original), current)
                with self.assertRaisesRegex(ValueError, "ambiguous original/current archive path"):
                    archive.current_path({original, current}, original)
        self.assertEqual(archive.current_path(set(), archive.CP431_ROOT + "/CHECKPOINT.json"),
                         root + "/CHECKPOINT.json")


if __name__ == '__main__':
    unittest.main()
