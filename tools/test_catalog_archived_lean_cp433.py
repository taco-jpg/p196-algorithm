"""Exact CP433 source-only inputs do not receive original43 proof credit."""
import copy
import json
from pathlib import Path
import tempfile
import unittest
import catalog_archived_lean as archive
from frozen_test_inputs import fixture_root

class CP433ArchiveTests(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory(); self.addCleanup(temp.cleanup)
        self.root = Path(temp.name); original = fixture_root("catalogue-cp433")
        manifest = json.loads((original/archive.MANIFEST).read_bytes())
        self.entry = copy.deepcopy(next(x for x in manifest['checkpoints'] if x.get('layout') == archive.CP433_LAYOUT))
        for name in list(self.entry['git_blobs']) + [archive.CP433_ROOT+'/'+x for x in archive.CP433_EVIDENCE]:
            self.write(name, (original/name).read_bytes())
        self.save()

    def write(self, name, raw):
        p=self.root/name; p.parent.mkdir(parents=True,exist_ok=True); p.write_bytes(raw)

    def save(self):
        self.write(archive.MANIFEST,json.dumps({'schema':1,'checkpoints':[self.entry]}).encode())

    def paths(self):
        return {p.relative_to(self.root).as_posix() for p in self.root.rglob('*') if p.is_file()}

    def load(self):
        return archive.load(self.root,self.paths())

    def test_actual_five_exact_source_only_and_active_boundary(self):
        rows=self.load(); self.assertEqual(len(rows),5)
        self.assertEqual({x[0] for x in rows.values()},{'archived-inert-source-only'})
        self.assertEqual(archive.partition(self.paths(),set(),rows),set())
        path=next(iter(rows))
        with self.assertRaisesRegex(ValueError,'archive overlaps active registry'):
            archive.partition(self.paths(),{path},rows)
        with self.assertRaisesRegex(ValueError,'Missing repository Lean imports'):
            archive.check_imports([('lean/P196/Active.lean','P196.Archived')],{'lean/P196/Active.lean'},rows,lambda _m:path)

    def test_source_repin_or_role_promotion_fails(self):
        name=next(iter(self.entry['git_blobs']));raw=(self.root/name).read_bytes()
        self.write(name,raw+b'\n');self.entry['git_blobs'][name]=archive.git_blob(raw+b'\n');self.save()
        with self.assertRaisesRegex(ValueError,'CP433 historical raw bytes/role differ'):self.load()
        self.write(name,raw);self.entry['git_blobs'][name]=archive.git_blob(raw)
        self.entry['roles'][name]='archived-original-checked-source';self.save()
        with self.assertRaisesRegex(ValueError,'CP433 historical raw bytes/role differ'):self.load()

    def test_evidence_repin_cannot_promote_legacy_timeout_repair(self):
        name='legacy39_zero_repair/INDEX.json';path=archive.CP433_ROOT+'/'+name
        data=json.loads((self.root/path).read_bytes());data['status']='PASS';raw=json.dumps(data).encode()
        self.write(path,raw);self.entry['evidence_git_blobs'][name]=archive.git_blob(raw);self.save()
        with self.assertRaisesRegex(ValueError,'CP433 checkpoint/evidence pins differ'):self.load()

    def test_missing_or_extra_raw_path_fails(self):
        name=next(iter(self.entry['git_blobs']));raw=(self.root/name).read_bytes();(self.root/name).unlink()
        with self.assertRaisesRegex(ValueError,'missing pinned file'):self.load()
        self.write(name,raw);self.write(archive.CP433_ROOT+'/extra.lean',b'')
        with self.assertRaisesRegex(ValueError,'Lean registry mismatch'):
            archive.partition(self.paths(),set(),self.load())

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


if __name__=='__main__':unittest.main()
