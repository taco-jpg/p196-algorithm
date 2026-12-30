"""Original duplicate bytes and later reviewed shared-source repair are distinct."""
import copy
import hashlib
from pathlib import Path
import tempfile
import unittest
from unittest.mock import patch
import audit_preservation as audit


class HistoricalCanonicalTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        patcher = patch.object(audit, 'ROOT', self.root)
        patcher.start()
        self.addCleanup(patcher.stop)
        self.original = b'original source path\n'
        self.current = b'relocated source path\n'
        self.wrapper = b'run canonical source\n'
        self.orig_blob = audit.git_blob(self.original)
        self.baseline = [{'original_path': p, 'git_blob_sha1': self.orig_blob, 'git_mode': '100644'}
                         for p in ['canonical.py', 'alias.py']]
        self.history = {'baseline_commit': '1'*40, 'original_git_blob': self.orig_blob,
                        'preserved_at': 'history/original.py.txt', 'current_sha256': self.sha(self.current)}
        self.receipt = {'baseline_commit': '1'*40, 'changes': [self.edit('canonical.py', self.current),
                                                             self.edit('alias.py', self.wrapper)],
                        'canonicalized_duplicates': [{'canonical': 'canonical.py', 'redirect': 'alias.py',
                                                       'kind': 'python-exec', 'original_sha256': self.sha(self.original),
                                                       'historical_canonical': self.history}],
                        'preserved_originals': [{'original_path': 'canonical.py', 'original_git_blob': self.orig_blob,
                                                 'preserved_at': self.history['preserved_at']}]}
        self.put('canonical.py', self.current)
        self.put('alias.py', self.wrapper)
        self.put(self.history['preserved_at'], self.original)

    @staticmethod
    def sha(data): return hashlib.sha256(data).hexdigest()

    def put(self, name, data):
        path = self.root / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)

    def edit(self, path, data):
        return {'path': path, 'current_path': path, 'original_git_blob': self.orig_blob,
                'current_sha256': self.sha(data), 'reason': 'reviewed fixture'}

    def errors(self): return audit.audit(self.baseline, self.receipt)[0]

    def test_original_and_current_both_match(self):
        self.assertEqual(self.errors(), [])

    def test_exact_original_archive_tampered(self):
        self.put(self.history['preserved_at'], b'tampered')
        self.assertTrue(self.errors())

    def test_current_canonical_hash_tampered(self):
        self.put('canonical.py', b'tampered')
        self.assertTrue(self.errors())

    def test_history_must_be_baseline_bound(self):
        self.history['baseline_commit'] = '2'*40
        self.assertTrue(self.errors())

    def test_original_alias_identity_distinct(self):
        self.baseline[1]['git_blob_sha1'] = audit.git_blob(b'different')
        self.assertTrue(self.errors())

    def test_requires_explicit_preservation_row(self):
        self.receipt['preserved_originals'] = []
        self.assertTrue(self.errors())

    def test_old_exact_canonical_check_remains_strict(self):
        del self.receipt['canonicalized_duplicates'][0]['historical_canonical']
        self.assertTrue(any('no longer preserves original bytes' in x for x in self.errors()))
        self.receipt['changes'].pop(0)
        self.put('canonical.py', self.original)
        self.assertEqual(self.errors(), [])

    def test_extra_history_field_rejected(self):
        self.history['extra'] = 'not a waiver'
        self.assertTrue(self.errors())

if __name__ == '__main__': unittest.main()
