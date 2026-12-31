#!/usr/bin/env python3
"""Pure C72-v2 exact repair/authority tests; no compiler or real source entry."""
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
A=module("c72_v2_adapter",ROOT/"controls/local_adapter.py")
H=module("c72_v2_source",ROOT/"controls/source_successor.py")
class C72RepairPureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.C,cls.CP=A.configuration(A.pin((ROOT/"CONFIG.local.json").read_bytes())["sha256"])
        cls.D,cls.P,cls.O,cls.spec,cls.providers,cls.old=A.original(cls.C,"c72")
        cls.raw={k:(ROOT/d["path"]).read_bytes() for k,d in cls.C["source_repair"]["files"].items()}
    def test_exact_positive_intake_and_current73_authority(self):
        a=A.authority(self.C,A.selection("c72"),self.providers)
        self.assertEqual(a["local_consumption_union"],763)
        self.assertEqual(a["externally_reserved_count"],73)
        self.assertEqual(a["provider_overlap"],0)
        self.assertEqual(len(self.providers),124)
        self.assertEqual(self.spec["source_git_sha1"],H.SOURCE)
        self.assertEqual([len(self.spec["source_queries"]),0,len(self.spec["imported_axiom_queries"]),len(self.spec["audit_queries"])],[0,0,4,4])
    def test_exact_four_hunks_and_plan(self):
        H.exact_source_delta(self.raw,A.need,A.pin)
        H.exact_plan_delta(self.raw,A.need,A.pin)
    def test_extra_source_edit_rejected(self):
        r=dict(self.raw);r["source"]+=b"\n#eval 0\n"
        with self.assertRaises(A.LocalError):H.exact_source_delta(r,A.need,A.pin)
    def test_repair_hunk_change_rejected(self):
        r=dict(self.raw);d=json.loads(r["repair_delta"]);d["edits"][0]["after"]+=" "
        r["repair_delta"]=json.dumps(d).encode()
        with self.assertRaises(A.LocalError):H.exact_source_delta(r,A.need,A.pin)
    def test_provider_row_change_rejected(self):
        r=dict(self.raw);p=json.loads(r["selected_plan"]);p["providers"].pop(next(iter(p["providers"])))
        r["selected_plan"]=json.dumps(p).encode()
        with self.assertRaises(A.LocalError):H.exact_plan_delta(r,A.need,A.pin)
    def test_pending_graph_change_rejected(self):
        r=dict(self.raw);p=json.loads(r["selected_plan"]);p["graph"][H.MODULE].append("Unqualified.Pending")
        r["selected_plan"]=json.dumps(p).encode()
        with self.assertRaises(A.LocalError):H.exact_plan_delta(r,A.need,A.pin)
    def test_original_actual_failure_and_complete_export(self):
        result=H.original_failure(self.raw,A.need,A.pin)
        self.assertEqual(len(result["stages"]),1)
        self.assertEqual(result["accepted_modules"],[])
        self.assertEqual(result["not_run_required_stages"],H.LATER)
    def test_original_missing_log_rejected(self):
        r=dict(self.raw)
        r["original_file_logs/01_P196.Direct196Overflow.BFifteenZeroNineGrowingCuts_compile.log"]=b""
        with self.assertRaises(A.LocalError):H.original_failure(r,A.need,A.pin)
    def test_peer_result_change_rejected(self):
        r=dict(self.raw);p=json.loads(r["repair_peer"]);p["passed"]=75
        r["repair_peer"]=json.dumps(p).encode()
        with self.assertRaises(A.LocalError):H.exact_peer(r,A.need,A.pin)
    def test_absent_reservation_rejected(self):
        with self.assertRaises(A.LocalError):A.reservation(b"",A.selection("c72"))
    def test_consumed_fresh_or_original_rejected(self):
        with self.assertRaises(A.LocalError):A.unconsumed(A.selection("c72"),[H.SOURCE],[])
        target=dict(A.selection("c72"));target["source"]=H.ORIGINAL
        ids=json.loads((ROOT/self.C["current"]["consumed"]["path"]).read_bytes())["consumed_source_ids"]
        with self.assertRaises(A.LocalError):A.unconsumed(target,ids,[])
    def test_missing_or_wrong_exact_input_rejected(self):
        with tempfile.TemporaryDirectory(prefix="c72v2-pure-fixture-") as directory:
            p=Path(directory)/"fixture";expected=A.pin(b"unchanged")
            with self.assertRaises(FileNotFoundError):A.exact(p,expected)
            p.write_bytes(b"changed")
            with self.assertRaises(A.LocalError):A.exact(p,expected)
    def test_single_entry_fixture_is_exclusive(self):
        with tempfile.TemporaryDirectory(prefix="c72v2-entry-fixture-") as directory:
            A.consume_once(directory,A.selection("c72"),{"fixture":True})
            with self.assertRaises(FileExistsError):
                A.consume_once(directory,A.selection("c72"),{"fixture":True})
    def test_literal_native_and_resource_envelope(self):
        old=(ROOT/"historical/C72_local_adapter.py").read_text()
        new=(ROOT/"controls/local_adapter.py").read_text()
        def tail(s):return s[s.index("    def execute(self):"):]
        self.assertEqual(tail(old),tail(new))
        self.assertEqual(A.STAGES,["compile","default_replay","imported_axiom_audit","full_literal_audit"])
        self.assertEqual(A.LIMITS,{"memory_bytes":8589934592,"cpu_seconds":600,"wall_seconds":600,"stack_bytes":67108864,
                                 "output_file_bytes":67108864,"tooling_file_bytes":536870912,"cpu_count":1})
        self.assertFalse((A.CONSUMPTION/(H.SOURCE+".json")).exists())
        self.assertEqual(tuple(A.SELECTED),("c72",))
if __name__=="__main__":unittest.main(verbosity=2)
