"""Exact historical duplicate aliases retain baseline identity through path relocation."""
import hashlib
import tempfile
import unittest
from pathlib import Path
from unittest.mock import patch
import audit_preservation as ap

class MovedHistoricalAliasTests(unittest.TestCase):
    def setUp(self):
        self.temp=tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root=Path(self.temp.name)
        self.original=b"original canonical contents\n"
        self.current=b"reviewed path-only canonical contents\n"
        self.redirect=b"compatibility wrapper\n"
        self.old_c="old/canonical.py";self.old_r="old/redirect.py"
        self.new_c="topic/canonical.py";self.new_r="topic/redirect.py"
        self.archive="history/original.py.txt"
        for p,b in ((self.new_c,self.current),(self.new_r,self.redirect),(self.archive,self.original)):
            f=self.root/p;f.parent.mkdir(parents=True,exist_ok=True);f.write_bytes(b)
        self.identity=ap.git_blob(self.original)
        self.baseline=[{"original_path":x,"git_mode":"100644","git_blob_sha1":self.identity} for x in (self.old_c,self.old_r)]
        self.ledger={"baseline_commit":"a"*40,
          "path_mappings":[{"original_prefix":old,"current_prefix":new,"reason":"exact mathematical subject path"} for old,new in ((self.old_c,self.new_c),(self.old_r,self.new_r))],
          "changes":[{"path":old,"current_path":new,"original_git_blob":self.identity,"current_sha256":hashlib.sha256(b).hexdigest(),"reason":"reviewed path-only change"} for old,new,b in ((self.old_c,self.new_c,self.current),(self.old_r,self.new_r,self.redirect))],
          "canonicalized_duplicates":[{"canonical":self.new_c,"redirect":self.new_r,"original_sha256":hashlib.sha256(self.original).hexdigest(),"historical_canonical":{"baseline_commit":"a"*40,"original_git_blob":self.identity,"preserved_at":self.archive,"current_sha256":hashlib.sha256(self.current).hexdigest()}}],
          "preserved_originals":[{"original_path":self.old_c,"original_git_blob":self.identity,"preserved_at":self.archive}]}
    def check(self):
        with patch.object(ap,"ROOT",self.root):
            return ap.audit(self.baseline,self.ledger)[0]
    def test_both_paths_moved_valid_exact_baseline_identity(self):
        self.assertEqual(self.check(),[])
    def test_wrong_redirect_original_identity_is_rejected(self):
        self.baseline[1]["git_blob_sha1"]="0"*40
        self.assertTrue(any("Historical canonical" in x for x in self.check()))
    def test_historical_original_tamper_is_rejected(self):
        (self.root/self.archive).write_bytes(b"tampered")
        self.assertTrue(any("Historical canonical" in x for x in self.check()))
if __name__=="__main__":unittest.main()
