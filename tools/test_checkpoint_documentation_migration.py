"""Retain archived prose identity across distinct source and current reading copies."""
import copy
import hashlib
from types import SimpleNamespace
import unittest

import checkpoint_migration as adapter


def identity(raw):
    return {'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob_sha1': hashlib.sha1(b'blob '+str(len(raw)).encode()+b'\0'+raw).hexdigest(),
            'bytes': len(raw), 'mode': '100644'}


class DocumentationHistoryMigrationTests(unittest.TestCase):
    def setUp(self):
        self.old_document = 'research/checkpoints/original-case/README.md'
        self.current_document = 'research/prefixes/case/provenance/README.md'
        self.old_manifest = 'research/checkpoints/original-case/manifest.json'
        self.current_manifest = 'research/prefixes/case/provenance/evidence.json'
        self.mapping = {self.old_document:self.current_document,
                        self.old_manifest:self.current_manifest}
        self.migration = SimpleNamespace(
            document={'base_commit':'5'*40},
            resolve=lambda path:self.mapping.get(path,path))
        self.archived = identity(b'Original retained prose before translation.\n')
        source_copy = identity(b'English reading copy with original-path link.\n')
        current_copy = identity(b'English reading copy with relocated subject link.\n')
        manifest = identity(b'{"status":"paper-proof"}\n')
        self.before = {self.old_document:source_copy, self.old_manifest:manifest}
        self.now = {self.current_document:current_copy, self.current_manifest:manifest}
        self.row = {
            'manifest':self.old_manifest, 'declared_path':'README.md',
            'resolved_path':self.old_document, 'status':'verified-historical-documentation',
            'role':'retained-checkpoint-file', 'expected_sha256':self.archived['sha256'],
            'snapshot_sha256':self.archived['sha256'], 'snapshot_bytes':self.archived['bytes'],
            'snapshot_git_blob_sha1':self.archived['git_blob_sha1'],
            'archive_path':'docs/audit/history/documentation_originals.tar.gz',
            'archive_sha256':'a'*64, 'archive_member':self.old_document,
            'recorded_source_commit':'2'*40,
            'actual_sha256':source_copy['sha256'], 'bytes':source_copy['bytes'],
            'compiler_acceptance_claimed':False, 'canonical_acceptance_claimed':False,
            'detail':'Original archive and translated reading copy are separately bound.'}

    def translate(self, row, post=False):
        result={name:[] for name in adapter._COLLECTIONS}
        result['records']=[row]
        result['structured_data']={'errors':[]}
        if post:
            adapter._translate_post_baseline(result,'6'*40,{'paths':self.mapping},
                                             self.migration,self.now,self.before)
        else:
            adapter._translate_historical(result,self.migration,self.now,self.before)
        return result

    def assert_archive_separate(self, row):
        self.assertEqual(row['snapshot_sha256'],self.archived['sha256'])
        self.assertEqual(row['snapshot_bytes'],self.archived['bytes'])
        self.assertEqual(row['snapshot_git_blob_sha1'],self.archived['git_blob_sha1'])
        self.assertEqual(row['archive_member'],self.old_document)
        self.assertEqual(row['recorded_source_commit'],'2'*40)
        self.assertNotIn('snapshot_commit',row)
        self.assertEqual(row['actual_sha256'],self.now[self.current_document]['sha256'])
        self.assertNotEqual(row['actual_sha256'],row['snapshot_sha256'])
        self.assertEqual(row['status'],'verified-historical-documentation')
        self.assertEqual(row['resolved_path'],self.current_document)
        self.assertFalse(row['compiler_acceptance_claimed'])
        self.assertFalse(row['canonical_acceptance_claimed'])

    def test_baseline_archive_digest_survives_two_distinct_reading_copies(self):
        result=self.translate(self.row)
        self.assert_archive_separate(self.row)
        self.assertEqual(self.row['baseline_identity']['sha256'],self.before[self.old_document]['sha256'])
        self.assertEqual(result['status_counts'],{'verified-historical-documentation':1})

    def test_post_baseline_archive_digest_is_not_relabelled_as_source_commit_bytes(self):
        self.translate(self.row,post=True)
        self.assert_archive_separate(self.row)
        self.assertEqual(self.row['historical_source_identity']['commit'],'6'*40)
        self.assertEqual(self.row['historical_source_identity']['sha256'],self.before[self.old_document]['sha256'])

    def test_failed_document_checks_remain_failed_in_both_contexts(self):
        for post in (False,True):
            with self.subTest(post=post):
                row=copy.deepcopy(self.row)
                row['status']='digest-mismatch'
                result=self.translate(row,post)
                self.assertEqual(row['status'],'digest-mismatch')
                self.assertEqual(result['status_counts'],{'digest-mismatch':1})
                self.assertFalse(row['compiler_acceptance_claimed'])
                self.assertFalse(row['canonical_acceptance_claimed'])

    def test_preexisting_older_git_snapshot_identity_remains_exact(self):
        for post in (False,True):
            with self.subTest(post=post):
                row=copy.deepcopy(self.row)
                row.update(status='verified-historical-git',snapshot_commit='1'*40,
                           snapshot_path=self.old_document)
                self.translate(row,post)
                self.assertEqual(row['snapshot_commit'],'1'*40)
                self.assertEqual(row['snapshot_sha256'],self.archived['sha256'])
                self.assertEqual(row['snapshot_git_blob_sha1'],self.archived['git_blob_sha1'])


if __name__ == '__main__':
    unittest.main()
