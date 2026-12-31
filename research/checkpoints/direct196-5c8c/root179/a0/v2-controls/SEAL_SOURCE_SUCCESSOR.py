#!/usr/bin/env python3
"""Seal the prepared local successor without entering the native lane."""
from pathlib import Path
import ast,hashlib,json
W=Path("/workspace/scratch/p196-local-firstentry-5c8c105226cc-v2")
V=Path("/workspace/scratch/p196-local-firstentry-5c8c105226cc-v1")
P=Path("/workspace/scratch/p196-a0-bootstrap-5c8c105226cc-v1/frozen")
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def read(p):return json.loads(p.read_bytes())
def enc(x):return (json.dumps(x,indent=2,sort_keys=True)+"\n").encode()
def save(n,b):
 p=W/n;p.parent.mkdir(parents=True,exist_ok=True)
 with p.open("xb") as f:f.write(b)
def functions(s):
 out={}
 for x in ast.parse(s).body:
  if isinstance(x,ast.FunctionDef):out[x.name]=ast.get_source_segment(s,x)
  if isinstance(x,ast.ClassDef):
   for y in x.body:
    if isinstance(y,ast.FunctionDef):out[x.name+"."+y.name]=ast.get_source_segment(s,y)
 return out
old=(V/"controls/local_adapter.py").read_text();new=(W/"controls/local_adapter.py").read_text()
a,b=functions(old),functions(new)
checks={}
for name in ("exact","safe","unique","new","unconsumed","consume_once","selection","authority","runtime","pairs",
 "pure_tests","run","main","LocalRun.__init__","LocalRun.save","LocalRun.execute"):
 checks["literal_"+name]=a[name]==b[name]
plan=read(W/"inputs/repair/SELECTED124_DEPENDENCY_PLAN.json");oldplan=read(P/"SELECTED124_DEPENDENCY_PLAN.json")
checks["all124_rows_literal"]=plan["providers"]==oldplan["providers"] and len(plan["providers"])==124
checks["graph_literal"]=plan["graph"]==oldplan["graph"] and plan["topological_order"]==oldplan["topological_order"]
checks["counts_literal"]=(plan["provider_count"],plan["node_count"],plan["project_import_edges"])==(124,125,193)
T=read(W/"inputs/repair/SELECTED_TARGET.json");T0=read(P/"TARGETS.json")[0]
checks["target_only_three_metadata_fields"]=set(k for k in T if T[k]!=T0[k])=={"source_pin","source_git_sha1","source_plan_git_sha1"}
R=read(W/"contexts/a0/READY.json")
checks["ready_original9"]=R["original_pure_tests"]["tests"]==9 and R["original_pure_tests"]["reused_existing_actual_evidence"] is True
checks["ready_runtime_exact1497"]=len(R["runtime_records"])==1497
checks["ready_exact124pairs"]=len(R["restored_accepted_objects"])==124
checks["ready_new_source"]=R["source"]=="5a810e0f284330b9b08299990785dd83349735ea"
checks["ready_native0"]=R["native_actions"]==R["provider_builds"]==R["provider_replays"]==0
cons=Path("/workspace/scratch/5c8c105226cc/local_first_entry_consumption")
checks["old_source_remains_consumed"]=pin((cons/"3c9a58a9b06971dcd8228fa4a5c798704f44dbde.json").read_bytes())["git_blob"]=="538a010ec6b64e3a79904ebe9582fb8dc677cf87"
checks["new_source_unentered"]=not (cons/(R["source"]+".json")).exists()
checks["native_result_absent"]=not (W/"contexts/a0/evidence/LEAN_VERIFICATION.json").exists()
checks["target_object_absent"]=not (W/"contexts/a0/work/objects/P196/Direct196Overflow/BThreeZeroEighteenSixTenReturn.olean").exists()
checks["original_adapter_immutable"]=pin((V/"controls/local_adapter.py").read_bytes())["git_blob"]=="6bcb204a0f42cccbb0e55473ed0d3ebb3a6b2a51"
checks["original_config_immutable"]=pin((V/"CONFIG.local.json").read_bytes())["git_blob"]=="5f292db30d73a3368d0bec96e13ea82c91b1dc41"
assert all(checks.values()),checks
report={"schema":"p196.local-a0-proof-successor.author.v1","status":"PURE_READY_DISTINCT_CONTROL_PEER_PENDING_NATIVE_NOT_RUN",
 "passed":sum(checks.values()),"failed":0,"checks":checks,
 "original_control_packet":"a86b124963b3a2027c329915011176cb070a95ad","original_control_peer":"49ee96c9d434161931f17f9adab5e7c57a905bd2",
 "original_failure_packet":"17013837ec552f38ce803eaec18dfc960329bfc0",
 "source_delta_peer":"718de4a46814568b1ae1fb5030d2c54582ab1052",
 "config":pin((W/"CONFIG.local.json").read_bytes()),"adapter":pin((W/"controls/local_adapter.py").read_bytes()),
 "helper":pin((W/"controls/source_successor.py").read_bytes()),"ready":pin((W/"contexts/a0/READY.json").read_bytes()),
 "actual_local_tests":read(W/"author/PURE_TESTS.json"),"actual_preparation":read(W/"author/PREPARE_RESULT.json"),
 "native_actions":0,"provider_builds":0,"provider_replays":0,
 "qualification":"Current Root public reservation and two original local entries are separate from the retained external1053/732 snapshot. The original disabled receiver packet/124 closure is checked literally before selecting the exact proof-only source successor. Original source-review prose remains historical; the complete new scoped peer and reversible delta supply the explicit new source compatibility. Root alone invokes."}
save("AUTHOR_REPORT.json",enc(report))
rows=[]
for p in sorted(W.rglob("*")):
 if not p.is_file():continue
 rel=str(p.relative_to(W))
 if rel.startswith("contexts/") and not (rel.endswith("/READY.json") or rel.endswith("/PREPARATION_STARTED.json") or "/evidence/" in rel):continue
 if rel.startswith("export/") or rel.endswith(".pyc"):continue
 b=p.read_bytes();row={"path":rel+".txt" if rel.endswith(".lean") else rel,"local_path":str(p),"mode":"100644",**pin(b)}
 if rel.endswith(".lean"):row["materialized_relative_path"]=rel
 rows.append(row)
save("INPUTS.json",enc({"schema":"p196.local-successor.complete-inputs.v1","files":rows,"native_actions":0}))
print(json.dumps({"report":pin((W/"AUTHOR_REPORT.json").read_bytes()),"ready":report["ready"],"passed":report["passed"],"files":len(rows)}))
