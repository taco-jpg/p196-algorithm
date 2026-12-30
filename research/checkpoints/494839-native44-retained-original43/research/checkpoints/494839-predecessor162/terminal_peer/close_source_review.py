#!/usr/bin/env python3
"""Metadata-only closure of the reviewed successor; no primitive replay."""
from pathlib import Path
import json,hashlib
R=Path("/workspace/scratch/494839441414/frontier_terminal65_source_review")
def pin(b):
 return {"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest(),"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def main():
 if (R/"SUCCESSOR_COMPARISON.json").exists():raise RuntimeError("closure already exists")
 a=json.loads((R/"COMPARISON.json").read_text())
 if pin((R/"COMPARISON.json").read_bytes())["git_blob"]!="3952145394f74ea92297bceb1f2267e75ec13c3a":raise RuntimeError("old comparison changed")
 failures=a["failures"]
 assert len(failures)==19
 assert sum(x["category"]=="called declaration field pin" for x in failures)==18
 assert [x for x in failures if x["category"]!="called declaration field pin"]==[{"category":"stage distinct exact length","detail":53}]
 b0=json.loads((R/"boundary.json").read_text()); b1=json.loads((R/"current_boundary.json").read_text())
 checks=[]
 def ck(name,ok):
  checks.append({"name":name,"pass":bool(ok)})
  if not ok:raise RuntimeError(name)
 api=json.loads((R/"api.json").read_text())
 for r in api["called_complete_declarations"]:
  for k in ["full","type","body"]:ck(r["qualified_name"]+"."+k,pin(r[k].encode())==r[k+"_pin"])
 old=(R/"program.js").read_text();new=(R/"current_program.js").read_text();d=json.loads((R/"multiplicity_inverse.json").read_text())
 before,after=d["region"]["before"],d["region"]["after"]
 ck("old whole source",pin(old.encode())==d["prior"])
 ck("new whole source",pin(new.encode())==d["current"])
 ck("unique exact patch",old.count(before)==1 and new.count(after)==1)
 ck("whole forward",old.replace(before,after)==new)
 ck("whole inverse",new.replace(after,before)==old)
 for k in ["inputs","field_origin","algorithm_limits","driver_requirements"]:ck("unchanged boundary "+k,b0[k]==b1[k])
 scope=dict(b1["mathematical_scope"]); mult=scope.pop("index_multiplicity")
 ck("unchanged mathematical scope",scope==b0["mathematical_scope"])
 ck("exact multiplicity annotation",mult=={"phase53_indexed_rows":143,"phase53_distinct_values":86,"original_terminal_keys":219,"all_indices_preserved":True})
 f=next(r for r in b1["inputs"]if r["argument"]=="flat")
 raw=Path(f["path"]).read_bytes();ck("same exact saved flat",pin(raw)==f["pin"])
 flat=json.loads(raw);multiplicities=[]
 for s in flat["source_stages"]:
  if not 53<=s["phase"]<=65:continue
  count=len(s["states"]);unique=len(set(map(tuple,s["states"])))
  expected=86 if s["phase"]==53 else count
  ck("current multiplicity assertion "+str(s["phase"]),unique==expected)
  multiplicities.append({"phase":s["phase"],"indexed_rows":count,"distinct_physical_rows":unique})
 ck("unchanged exact2252 primitive records",len(a["primitive_records"])==2252)
 ck("no primitive comparison failure",not any(x["category"] in ["complete exact primitive plus head edge","saved edge target exact"]for x in failures))
 out={"schema":"p196-terminal65-independent-successor-comparison-v1","status":"PASS","current_program":pin(new.encode()),"current_boundary":pin((R/"current_boundary.json").read_bytes()),"prior_original_comparison":pin((R/"COMPARISON.json").read_bytes()),"utility":pin(Path(__file__).read_bytes()),"checks":checks,"new_metadata_checks":len(checks),"inherited_original_checks":a["check_count"],"resolved_original_flags":{"reviewer_field_pin_convention":18,"actual_source_input_assertion":1},"multiplicities":multiplicities,"primitive_records_inherited":2252,"primitive_reexecution":0,"query_invocations":0,"Lean_invocations":0}
 (R/"SUCCESSOR_COMPARISON.json").write_text(json.dumps(out,indent=2)+"\n")
 print(json.dumps({"status":"PASS","new_metadata_checks":len(checks),"inherited_checks":a["check_count"],"primitive_reexecution":0}))
if __name__=="__main__":main()
