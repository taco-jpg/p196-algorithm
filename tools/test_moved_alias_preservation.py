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

class ComponentPathMappingTests(unittest.TestCase):
    def setUp(self):
        self.temp = tempfile.TemporaryDirectory()
        self.addCleanup(self.temp.cleanup)
        self.root = Path(self.temp.name)
        self.json_old = "old/case.json"
        self.jsonl_old = "old/case.jsonl"
        self.json_new = "topic/case.json"
        self.jsonl_new = "topic/case.jsonl"
        self.json_raw = b'{"value": 1}\n'
        self.jsonl_raw = b'{"value": 2}\n{"value": 3}\n'
        for path, raw in ((self.json_new, self.json_raw), (self.jsonl_new, self.jsonl_raw)):
            p = self.root / path
            p.parent.mkdir(parents=True, exist_ok=True)
            p.write_bytes(raw)
        self.baseline = [
            {"original_path": path, "git_mode": "100644", "git_blob_sha1": ap.git_blob(raw)}
            for path, raw in ((self.json_old, self.json_raw), (self.jsonl_old, self.jsonl_raw))]
        self.ledger = {"changes": [], "path_mappings": [
            {"original_prefix": old, "current_prefix": new, "reason": "subject relocation"}
            for old, new in ((self.json_old, self.json_new), (self.jsonl_old, self.jsonl_new))]}

    def check(self):
        with patch.object(ap, "ROOT", self.root):
            return ap.audit(self.baseline, self.ledger)[0]

    def test_json_and_jsonl_are_distinct_exact_file_mappings(self):
        self.assertEqual(self.check(), [])

    def test_missing_jsonl_mapping_does_not_inherit_json_mapping(self):
        self.ledger["path_mappings"].pop()
        self.assertIn("Original research file missing or replaced by a link: " + self.jsonl_old,
                      self.check())

    def test_slash_terminated_directory_maps_children(self):
        self.ledger["path_mappings"] = [
            {"original_prefix": "old/", "current_prefix": "topic/", "reason": "directory relocation"}]
        self.assertEqual(self.check(), [])

    def test_directory_without_trailing_slash_maps_children(self):
        self.ledger["path_mappings"] = [
            {"original_prefix": "old", "current_prefix": "topic", "reason": "directory relocation"}]
        self.assertEqual(self.check(), [])

    def test_real_directory_and_file_overlap_remains_rejected(self):
        self.ledger["path_mappings"].append(
            {"original_prefix": "old/", "current_prefix": "topic/", "reason": "ambiguous duplicate"})
        errors = self.check()
        self.assertIn("Ambiguous path mapping: " + self.json_old, errors)
        self.assertIn("Ambiguous path mapping: " + self.jsonl_old, errors)

    def test_tampered_jsonl_still_fails_original_identity(self):
        (self.root / self.jsonl_new).write_bytes(b'{"tampered":true}\n')
        self.assertIn("Undocumented content edit: " + self.jsonl_old, self.check())

if __name__=="__main__":unittest.main()
