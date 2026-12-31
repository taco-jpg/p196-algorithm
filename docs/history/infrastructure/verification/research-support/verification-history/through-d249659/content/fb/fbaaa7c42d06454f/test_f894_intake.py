#!/usr/bin/env python3
"""Pure checks of the exact f894 successor. No native action or real source entry."""
import copy
import importlib.util
import json
from pathlib import Path
import tempfile
import unittest
import sys
sys.dont_write_bytecode=True
ROOT=Path(__file__).resolve().parents[1]
def module(name,path):
    s=importlib.util.spec_from_file_location(name,path)
    m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
A=module("f894_local_adapter",ROOT/"controls/local_adapter.py")
H=module("f894_source_successor",ROOT/"controls/source_successor.py")
class SuccessorPureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.C,cls.CP=A.configuration(A.pin((ROOT/"CONFIG.local.json").read_bytes())["sha256"])
        cls.D,cls.P,cls.O,cls.spec,cls.providers,cls.old=A.original(cls.C,"d790")
        cls.raw={k:(ROOT/d["path"]).read_bytes() for k,d in cls.C["source_repair"]["files"].items()}
    def test_positive_complete_intake(self):
        a=A.authority(self.C,A.selection("d790"),self.providers)
        self.assertEqual(a["local_consumption_union"],761)
        self.assertEqual(a["provider_overlap"],0)
        self.assertEqual(len(self.providers),124)
        self.assertEqual(self.spec["source_git_sha1"],H.SOURCE)
        self.assertEqual([len(self.spec["source_queries"]),0,len(self.spec["imported_axiom_queries"]),len(self.spec["audit_queries"])],[0,0,2,2])
    def test_extra_source_change_rejected(self):
        r=dict(self.raw);r["source"]+=b"\n"
        with self.assertRaises(A.LocalError):H.exact_source_delta(r,A.need,A.pin)
    def test_original_source_change_rejected(self):
        r=dict(self.raw);r["historical_source"]+=b"\n"
        with self.assertRaises(A.LocalError):H.exact_source_delta(r,A.need,A.pin)
    def test_extra_repair_edit_rejected(self):
        r=dict(self.raw);d=json.loads(r["repair_delta"]);d["edits"].append(d["edits"][0])
        r["repair_delta"]=json.dumps(d).encode()
        with self.assertRaises(A.LocalError):H.exact_source_delta(r,A.need,A.pin)
    def test_changed_provider_rejected(self):
        r=dict(self.raw);p=json.loads(r["selected_plan"]);p["providers"].pop(next(iter(p["providers"])))
        r["selected_plan"]=json.dumps(p).encode()
        with self.assertRaises(A.LocalError):H.exact_plan_delta(r,A.need,A.pin)
    def test_changed_graph_rejected(self):
        r=dict(self.raw);p=json.loads(r["selected_plan"]);p["graph"][H.MODULE].append("Unqualified.Pending")
        r["selected_plan"]=json.dumps(p).encode()
        with self.assertRaises(A.LocalError):H.exact_plan_delta(r,A.need,A.pin)
    def test_original_failure_not_relabeled(self):
        r=dict(self.raw);p=json.loads(r["original_export"]);p["accepted"]=True
        r["original_export"]=json.dumps(p).encode()
        with self.assertRaises(A.LocalError):H.original_failure(r,A.need,A.pin)
    def test_original_outcome_tamper_rejected(self):
        r=dict(self.raw);p=json.loads(r["original_file_LEAN_VERIFICATION.json"]);p["accepted_modules"]=[H.MODULE]
        r["original_file_LEAN_VERIFICATION.json"]=json.dumps(p).encode()
        with self.assertRaises(A.LocalError):H.original_failure(r,A.need,A.pin)
    def test_absent_reservation_rejected(self):
        with self.assertRaises(A.LocalError):A.reservation(b"",A.selection("d790"))
    def test_consumed_successor_rejected(self):
        with self.assertRaises(A.LocalError):A.unconsumed(A.selection("d790"),[H.SOURCE],[])
    def test_old_consumed_source_rejected(self):
        old=dict(A.selection("d790"));old["source"]=H.ORIGINAL
        ids=json.loads((ROOT/self.C["current"]["consumed"]["path"]).read_bytes())["consumed_source_ids"]
        with self.assertRaises(A.LocalError):A.unconsumed(old,ids,[])
    def test_accepted_module_rejected(self):
        with self.assertRaises(A.LocalError):A.unconsumed(A.selection("d790"),[],[{"module":H.MODULE,"source":{}}])
    def test_missing_or_wrong_exact_input_rejected(self):
        with tempfile.TemporaryDirectory(prefix="f894-pure-fixture-") as directory:
            p=Path(directory)/"fixture";expected=A.pin(b"unchanged")
            with self.assertRaises(FileNotFoundError):A.exact(p,expected)
            p.write_bytes(b"changed")
            with self.assertRaises(A.LocalError):A.exact(p,expected)
    def test_literal_native_and_entry_block(self):
        old=(ROOT/"historical/D790_local_adapter.py").read_text()
        new=(ROOT/"controls/local_adapter.py").read_text()
        self.assertEqual(old[old.index("    def execute(self):"):],new[new.index("    def execute(self):"):])
        self.assertEqual(A.STAGES,["compile","default_replay","imported_axiom_audit","full_literal_audit"])
if __name__=="__main__":unittest.main(verbosity=2)
