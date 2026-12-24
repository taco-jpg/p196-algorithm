#!/usr/bin/env python3
"""Focused pre-push artifact validation fixtures; no network or repository writes."""
import copy
import importlib.util
from pathlib import Path
import unittest

path=Path(__file__).with_name("preserve_artifact_blobs.py")
spec=importlib.util.spec_from_file_location("artifact_preserver",path)
M=importlib.util.module_from_spec(spec)
spec.loader.exec_module(M)

class PrePushReceiptTests(unittest.TestCase):
    def setUp(self):
        self.request={"source_commit":"a"*40,"expected_main":"b"*40,"run_id":7,"run_attempt":1}
        self.preflight={"status":"SOURCE_LEASE_PREFLIGHT_PASS","source_commit":"a"*40,"expected_main":"b"*40}
        self.result={"status":"STARTED","source_commit":"a"*40,"expected_main":"b"*40,
                     "run_id":"7","run_attempt":"1","main_updates":0,"modules":85,"endpoints":172,
                     "accepted_exact_reuses":85,"fresh_replays":0,
                     "gates_passed":["tests","write","check","references","checkpoints","preservation"]}
    def test_original_pre_push_shape(self):
        M.validate_publication_receipts(self.preflight,self.result,self.request)
    def test_changed_source_rejected(self):
        self.result["source_commit"]="c"*40
        with self.assertRaises(ValueError): M.validate_publication_receipts(self.preflight,self.result,self.request)
    def test_different_main_rejected(self):
        self.preflight["expected_main"]="c"*40
        with self.assertRaises(ValueError): M.validate_publication_receipts(self.preflight,self.result,self.request)
    def test_actual_or_ambiguous_push_rejected(self):
        for key,value in [("main_update_attempts",1),("publication_commit","c"*40),("push_returncode",1)]:
            row=copy.deepcopy(self.result); row[key]=value
            with self.assertRaises(ValueError): M.validate_publication_receipts(self.preflight,row,self.request)
    def test_status_and_run_rejected(self):
        for key,value in [("status","PUSH_OUTCOME_UNCONFIRMED"),("run_id","8"),("run_attempt","2")]:
            row=copy.deepcopy(self.result); row[key]=value
            with self.assertRaises(ValueError): M.validate_publication_receipts(self.preflight,row,self.request)
    def test_incomplete_gates_or_scope_rejected(self):
        for key,value in [("gates_passed",["tests"]),("fresh_replays",1),("endpoints",171),("main_updates",1)]:
            row=copy.deepcopy(self.result); row[key]=value
            with self.assertRaises(ValueError): M.validate_publication_receipts(self.preflight,row,self.request)

if __name__=="__main__":
    unittest.main()
