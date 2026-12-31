#!/usr/bin/env python3
"""Synthetic local-entry guards; no native subprocess."""
import importlib.util
from pathlib import Path
import tempfile
import unittest
S=importlib.util.spec_from_file_location("local_adapter",Path(__file__).with_name("local_adapter.py"))
A=importlib.util.module_from_spec(S);S.loader.exec_module(A)
class Guards(unittest.TestCase):
    def setUp(self):self.t={"source":"test-source-not-a-real-candidate","module":"Test.Only"}
    def test_no_reservation_rejected(self):
        with self.assertRaises(A.LocalError):A.reservation(None,self.t)
    def test_changed_reservation_rejected(self):
        with self.assertRaises(A.LocalError):A.reservation(b"RESERVED_NOT_ENTERED",self.t)
    def test_consumed_source_rejected(self):
        with self.assertRaises(A.LocalError):A.unconsumed(self.t,[self.t["source"]],[])
    def test_accepted_module_rejected(self):
        with self.assertRaises(A.LocalError):A.unconsumed(self.t,[],[{"module":"Test.Only","source":{}}])
    def test_unconsumed_fixture_allowed(self):A.unconsumed(self.t,[],[])
    def test_missing_exact_pair_rejected(self):
        with tempfile.TemporaryDirectory() as t:
            with self.assertRaises(FileNotFoundError):A.exact(Path(t)/"missing.olean",A.pin(b"fixture"))
    def test_changed_pair_rejected(self):
        with tempfile.TemporaryDirectory() as t:
            p=Path(t)/"fixture.olean";p.write_bytes(b"changed")
            with self.assertRaises(A.LocalError):A.exact(p,A.pin(b"original"))
    def test_exact_pair_fixture_allowed(self):
        with tempfile.TemporaryDirectory() as t:
            p=Path(t)/"fixture.olean";p.write_bytes(b"synthetic")
            A.exact(p,A.pin(b"synthetic"))
    def test_consumption_exclusive_preserved(self):
        with tempfile.TemporaryDirectory() as t:
            p,pin=A.consume_once(Path(t),self.t,{"status":"SYNTHETIC_TEST_ONLY"})
            with self.assertRaises(FileExistsError):A.consume_once(Path(t),self.t,{"status":"SECOND"})
            self.assertEqual(A.pin(p.read_bytes()),pin)
    def test_unselected_target_rejected(self):
        with self.assertRaises(A.LocalError):A.selection("another-target")
if __name__=="__main__":unittest.main(verbosity=2)
