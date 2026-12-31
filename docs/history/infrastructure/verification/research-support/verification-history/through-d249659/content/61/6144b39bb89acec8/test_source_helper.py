#!/usr/bin/env python3
"""Bounded actual consumer-intake checks; no native subprocess or provider execution."""
import copy,hashlib,importlib.util,json,unittest
from pathlib import Path
W=Path(__file__).resolve().parent
S=importlib.util.spec_from_file_location("selected_source_helper",W/"source_successor.py")
H=importlib.util.module_from_spec(S);S.loader.exec_module(H)
def pin(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def need(c,m):
 if not c:raise RuntimeError(m)
inp=(W/"SOURCE_HELPER_INPUTS.json").read_bytes()
need(pin(inp)["git_blob"]=="fdb26caa3b15a3e76519cced7d79b4dbdaf7be3b","Test fixture identity differs")
I=json.loads(inp);B=json.loads(I["base_plan"])
R={i:{k:v.encode() for k,v in rs.items()} for i,rs in I["targets"].items()}
def encoded(x):return (json.dumps(x,indent=2)+"\n").encode()
class TestConsumerScope(unittest.TestCase):
 def test_both_exact_selections(self):
  for i,F in H.CASES.items():
   raw=R[i];t=H.exact_plan(i,F,B,raw,need,pin);H.source_peer(i,F,raw,need,pin)
   spec=H.descriptor(i,F,I["original_spec"],raw,need,pin)
   self.assertEqual(spec["source_git_sha1"],t["source"]["git_blob"])
   self.assertEqual([len(spec["source_queries"]),0,len(spec["imported_axiom_queries"]),len(spec["audit_queries"])],[0,0,F["queries"],F["queries"]])
   self.assertEqual(spec["required_leaf_stage_order"],I["original_spec"]["required_leaf_stage_order"])
   self.assertEqual(spec["provider_scope"]["accepted"],125)
   self.assertEqual(spec["provider_scope"]["historical_accepted"],124)
   self.assertFalse(spec["provider_scope"]["provider_execution_permitted"])
 def test_source_change_rejected(self):
  raw=dict(R["646137"]);raw["source"]+=b"\n"
  with self.assertRaises(RuntimeError):H.exact_plan("646137",H.CASES["646137"],B,raw,need,pin)
 def test_inherited_provider_change_rejected(self):
  raw=dict(R["646137"]);p=json.loads(raw["selected_plan"]);m=next(m for m in p["providers"] if m!=H.PARENT);p["providers"][m]["source"]["sha256"]="0"*64;raw["selected_plan"]=encoded(p)
  with self.assertRaises(RuntimeError):H.exact_plan("646137",H.CASES["646137"],B,raw,need,pin)
 def test_pending_supplier_rejected(self):
  raw=dict(R["646137"]);p=json.loads(raw["selected_plan"]);p["pending_providers"]={H.PARENT:{"status":"PENDING"}};raw["selected_plan"]=encoded(p)
  with self.assertRaises(RuntimeError):H.exact_plan("646137",H.CASES["646137"],B,raw,need,pin)
 def test_changed_local_object_rejected(self):
  raw=dict(R["646137"]);p=json.loads(raw["selected_plan"]);p["providers"][H.PARENT]["object"]["bytes"]+=1;raw["selected_plan"]=encoded(p)
  with self.assertRaises(RuntimeError):H.exact_plan("646137",H.CASES["646137"],B,raw,need,pin)
 def test_wrong_consumer_rejected(self):
  with self.assertRaises(RuntimeError):H.exact_plan("646137",H.CASES["646137"],B,R["41e334"],need,pin)
 def test_missing_peer_body_rejected(self):
  raw=dict(R["646137"]);del raw["peer_ACTUAL.json"]
  with self.assertRaises(RuntimeError):H.source_peer("646137",H.CASES["646137"],raw,need,pin)
 def test_changed_peer_report_rejected(self):
  raw=dict(R["41e334"]);p=json.loads(raw["peer_REPORT.json"]);p["components"][0]["source"]["git_blob"]="0"*40;raw["peer_REPORT.json"]=encoded(p)
  with self.assertRaises(RuntimeError):H.source_peer("41e334",H.CASES["41e334"],raw,need,pin)
 def test_unreviewed_query_rejected(self):
  raw=dict(R["646137"]);raw["source"]+=b"\n#print axioms Unreviewed\n"
  with self.assertRaises(RuntimeError):H.descriptor("646137",H.CASES["646137"],I["original_spec"],raw,need,pin)
if __name__=="__main__":
 unittest.main(verbosity=2)
