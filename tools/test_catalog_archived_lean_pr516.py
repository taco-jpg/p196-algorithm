"""PR516 exact historical receipt, classification, and active-boundary tests."""
import collections
import json
from pathlib import Path
import tempfile
import unittest

import catalog_archived_lean as archive


class Earlier100ArchiveTests(unittest.TestCase):
    roots = ['research/checkpoints/' + n for n in (
        'earlier100-second-column', 'earlier100-ten-sixteen-two607',
        'earlier100-u18-ancestry607', 'earlier100-u18-f5-607')]
    expected = {
        'author-native checked source; independent specification review': 3,
        'independently replayed source': 11,
        'inert attempt/diagnostic source': 14,
        'inert earlier source-only snapshot (same bytes later checked)': 2,
        'inert historical accepted-provider copy': 1,
        'inert historical duplicate input': 2,
        'inert native-stage input copy': 6,
        'original audit input': 3,
        'original audit input (scoped independent receipt)': 11,
    }

    def setUp(self):
        tmp = tempfile.TemporaryDirectory()
        self.addCleanup(tmp.cleanup)
        self.root = Path(tmp.name)
        self.paths = set()
        files = []
        for role, count in self.expected.items():
            for _ in range(count):
                index = len(files)
                path = self.roots[index % len(self.roots)] + f'/fixture{index}.lean'
                raw = f'import P196.Provider{index}\n-- fixture\n'.encode()
                self.write(path, raw)
                files.append(dict(path=path, role=role, bytes=len(raw),
                                  sha256=archive.digest(raw), git_blob=archive.git_blob(raw),
                                  imports=[f'P196.Provider{index}']))
        self.entry = dict(layout='earlier100-archive516-v1', root=self.roots[0],
                          roots=self.roots,
                          original_head='4789a79820f276fb070458f719352aa8654484b6',
                          observed_head='e6048383e2d3319ef87ca42c023a4f754cef378f',
                          receipt='docs/audit/earlier100-516-archive-custody.json',
                          git_blobs={f['path']: f['git_blob'] for f in files})
        self.receipt = dict(schema=1, pr=516, original_head=self.entry['original_head'],
                            observed_head=self.entry['observed_head'],
                            scope='archive-only; no active proof promotion',
                            roots=self.roots, role_counts=self.expected, files=files,
                            owner_receipt='https://github.com/taco-jpg/p196-algorithm/pull/516#issuecomment-8200989045',
                            independent_receipt='https://github.com/taco-jpg/p196-algorithm/pull/516#issuecomment-8175223732')
        self.save()

    def write(self, path, raw):
        f = self.root / path
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_bytes(raw)
        self.paths.add(path)

    def save(self):
        raw = json.dumps(self.receipt).encode()
        self.write(self.entry['receipt'], raw)
        self.entry['receipt_sha256'] = archive.digest(raw)
        self.write(archive.MANIFEST, json.dumps(dict(schema=1,checkpoints=[self.entry])).encode())

    def test_exact_roles_and_active_boundary(self):
        archived = archive.load(self.root, self.paths)
        self.assertEqual(len(archived),53)
        role_counts = collections.Counter(r[0] for r in archived.values())
        self.assertEqual(role_counts['archived-independently-checked-source'],11)
        self.assertEqual(role_counts['archived-author-checked-source'],3)
        self.assertEqual(role_counts['archived-original-audit-input'],14)
        self.assertEqual(archive.partition(self.paths,set(),archived),set())
        path = self.receipt['files'][0]['path']
        with self.assertRaises(ValueError):
            archive.partition(self.paths,{path},archived)
        with self.assertRaises(ValueError):
            archive.check_imports([('lean/P196/Active.lean','P196.Imported')],
                                  {'lean/P196/Active.lean'},archived,lambda _:path)

    def test_source_identity_is_pinned(self):
        row = self.receipt['files'][0]
        self.write(row['path'],b'import P196.Changed\n')
        with self.assertRaises(ValueError):
            archive.load(self.root,self.paths)

    def test_role_count_and_lexical_imports_fail_closed(self):
        row = self.receipt['files'][0]
        original = row['role']
        row['role']='independently replayed source'
        self.save()
        with self.assertRaises(ValueError):
            archive.load(self.root,self.paths)
        row['role']=original
        row['imports']=['P196.Invented']
        self.save()
        with self.assertRaises(ValueError):
            archive.load(self.root,self.paths)


if __name__ == '__main__':
    unittest.main()
