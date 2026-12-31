#!/usr/bin/env python3
"""Pure D790 intake and guard tests; no Lean, checker, provider execution or real entry."""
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
A=module("d790_local_adapter",ROOT/"controls/local_adapter.py")
H=module("d790_source_intake",ROOT/"controls/source_successor.py")
class D790PureTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.C,cls.CP=A.configuration(A.pin((ROOT/"CONFIG.local.json").read_bytes())["sha256"])
        cls.D,cls.P,cls.O,cls.spec,cls.providers,cls.old=A.original(cls.C,"d790")
        cls.raw={k:(ROOT/d["path"]).read_bytes() for k,d in cls.C["source_repair"]["files"].items()}
        cls.plan=json.loads(cls.raw["selected_plan"])
        cls.oldplan=A.read(cls.P/"SELECTED124_DEPENDENCY_PLAN.json")
        cls.original=A.read(cls.P/"TARGETS.json")[0]
    def test_exact_positive_intake_and_authority(self):
        authority=A.authority(self.C,A.selection("d790"),self.providers)
        self.assertEqual(authority["local_consumption_union"],760)
        self.assertEqual(authority["provider_overlap"],0)
        self.assertEqual(len(self.providers),124)
        self.assertEqual([len(self.spec["source_queries"]),0,len(self.spec["imported_axiom_queries"]),len(self.spec["audit_queries"])],[0,0,2,2])
    def test_pending_provider_rejected(self):
        p=copy.deepcopy(self.plan);p["pending_provider_count"]=1
        with self.assertRaises(A.LocalError):H.exact_plan(p,self.oldplan,self.raw,A.need,A.pin)
    def test_inherited_provider_change_rejected(self):
        p=copy.deepcopy(self.plan);p["providers"].pop(next(iter(p["providers"])))
        with self.assertRaises(A.LocalError):H.exact_plan(p,self.oldplan,self.raw,A.need,A.pin)
    def test_dependency_graph_change_rejected(self):
        p=copy.deepcopy(self.plan);p["graph"][H.MODULE].append("Unqualified.Pending")
        with self.assertRaises(A.LocalError):H.exact_plan(p,self.oldplan,self.raw,A.need,A.pin)
    def test_source_query_injection_rejected(self):
        r=dict(self.raw);r["source"]+=b"\n#eval 0\n"
        with self.assertRaises(A.LocalError):H.descriptor(self.original,r,A.need,A.pin)
    def test_audit_query_order_change_rejected(self):
        r=dict(self.raw);text=r["audit"].decode();a,b=H.ENDPOINTS
        text=text.replace("#print axioms "+a,"#print axioms TEMP").replace("#print axioms "+b,"#print axioms "+a).replace("#print axioms TEMP","#print axioms "+b)
        r["audit"]=text.encode()
        with self.assertRaises(A.LocalError):H.descriptor(self.original,r,A.need,A.pin)
    def test_absent_reservation_rejected(self):
        with self.assertRaises(A.LocalError):A.reservation(b"",A.selection("d790"))
    def test_consumed_source_rejected(self):
        with self.assertRaises(A.LocalError):A.unconsumed(A.selection("d790"),[H.SOURCE],[])
    def test_accepted_module_rejected(self):
        with self.assertRaises(A.LocalError):A.unconsumed(A.selection("d790"),[],[{"module":H.MODULE,"source":{}}])
    def test_missing_or_wrong_exact_input_rejected(self):
        with tempfile.TemporaryDirectory(prefix="d790-pure-fixture-") as directory:
            p=Path(directory)/"fixture";expected=A.pin(b"unchanged")
            with self.assertRaises(FileNotFoundError):A.exact(p,expected)
            p.write_bytes(b"changed")
            with self.assertRaises(A.LocalError):A.exact(p,expected)
    def test_unselected_source_rejected(self):
        with self.assertRaises(A.LocalError):A.selection("a0")
        self.assertEqual(tuple(A.SELECTED),("d790",))
    def test_literal_native_gate_and_entry_block(self):
        old=(ROOT/"historical/E1_local_adapter.py").read_text()
        new=(ROOT/"controls/local_adapter.py").read_text()
        def block(s):return s[s.index("    def execute(self):"):s.index("def main():")]
        self.assertEqual(block(old),block(new))
        self.assertEqual(A.STAGES,["compile","default_replay","imported_axiom_audit","full_literal_audit"])
if __name__=="__main__":unittest.main(verbosity=2)
