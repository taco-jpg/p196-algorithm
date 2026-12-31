#!/usr/bin/env python3
"""Bounded proof-delta guard checks; no Lean execution."""
import copy,importlib.util,json,unittest
from pathlib import Path
ROOT=Path(__file__).resolve().parents[1]
def module(name):
 s=importlib.util.spec_from_file_location(name,ROOT/"controls"/(name+".py"))
 m=importlib.util.module_from_spec(s);s.loader.exec_module(m);return m
A=module("local_adapter");H=module("source_successor")
class ExactRepair(unittest.TestCase):
 @classmethod
 def setUpClass(cls):
  cls.old=Path("/workspace/scratch/p196-a0-bootstrap-5c8c105226cc-v1/frozen/source/P196/Direct196Overflow/BThreeZeroEighteenSixTenReturn.lean.txt").read_bytes()
  cls.new=(ROOT/"inputs/repair/source.lean.txt").read_bytes()
  cls.delta=json.loads((ROOT/"inputs/repair/delta.json").read_bytes())
 def test_exact_forward_inverse(self):H.apply_source_delta(self.old,self.new,self.delta,A.need,A.pin)
 def test_changed_successor_rejected(self):
  with self.assertRaises(A.LocalError):H.apply_source_delta(self.old,self.new+b" ",self.delta,A.need,A.pin)
 def test_missing_original_rejected(self):
  with self.assertRaises(A.LocalError):H.apply_source_delta(b"",self.new,self.delta,A.need,A.pin)
 def test_third_edit_rejected(self):
  d=copy.deepcopy(self.delta);d["edits"].append(d["edits"][0])
  with self.assertRaises(A.LocalError):H.apply_source_delta(self.old,self.new,d,A.need,A.pin)
 def test_unmatched_proof_edit_rejected(self):
  d=copy.deepcopy(self.delta);d["edits"][0]["before"]="not an original proof block"
  with self.assertRaises(A.LocalError):H.apply_source_delta(self.old,self.new,d,A.need,A.pin)
if __name__=="__main__":unittest.main(verbosity=2)
