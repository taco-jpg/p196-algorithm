#!/usr/bin/env python3
"""Prepare the exact a0 proof-only successor; no Lean or provider execution."""
from pathlib import Path
import copy,hashlib,json
W=Path("/workspace/scratch/p196-local-firstentry-5c8c105226cc-v2")
V1=Path("/workspace/scratch/p196-local-firstentry-5c8c105226cc-v1")
P=Path("/workspace/scratch/p196-a0-bootstrap-5c8c105226cc-v1/frozen")
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def enc(v):return (json.dumps(v,indent=2,sort_keys=True)+"\n").encode()
def put(rel,b):
 p=W/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,rel
 else:
  with p.open("xb") as f:f.write(b)
 return {"path":rel,"pin":pin(b)}
C=json.loads((V1/"CONFIG.local.json").read_bytes())
assert pin((V1/"CONFIG.local.json").read_bytes())["git_blob"]=="5f292db30d73a3368d0bec96e13ea82c91b1dc41"
delta=json.loads((W/"inputs/repair/delta.json").read_bytes())
pm=json.loads((W/"inputs/repair/peer/path_map.json").read_bytes())
selected=delta["successor"]
assert selected["git_blob"]=="5a810e0f284330b9b08299990785dd83349735ea"
assert pin((W/"inputs/repair/source.lean.txt").read_bytes())==selected
for key in ("registry","consumed","adoption","canonical"):
 d=C["current"][key];b=(V1/d["path"]).read_bytes();assert pin(b)==d["pin"];put(d["path"],b)
repair={}
for name,rel in [("source","inputs/repair/source.lean.txt"),("delta","inputs/repair/delta.json"),
                 ("peer_map","inputs/repair/peer/path_map.json")]:
 repair[name]={"path":rel,"pin":pin((W/rel).read_bytes())}
for r in pm["files"]:
 rel="inputs/repair/peer/"+r["name"];assert pin((W/rel).read_bytes())==r["pin"]
 repair["peer_"+r["name"]]={"path":rel,"pin":r["pin"]}
oldjoin=(V1/"inputs/current/join.json").read_bytes()
repair["original_join"]=put("inputs/original/current_join.json",oldjoin)
ev=V1/"contexts/a0/evidence"
old_files={"original_outcome":ev/"LEAN_VERIFICATION.json","original_completion":ev/"COMPLETION.json",
 "original_log":ev/"logs/01_P196.Direct196Overflow.BThreeZeroEighteenSixTenReturn_compile.log",
 "original_entry":Path("/workspace/scratch/5c8c105226cc/local_first_entry_consumption/3c9a58a9b06971dcd8228fa4a5c798704f44dbde.json")}
for name,path in old_files.items():repair[name]=put("inputs/original/"+name+(".log" if name=="original_log" else ".json"),path.read_bytes())
oldplan_raw=(P/"SELECTED124_DEPENDENCY_PLAN.json").read_bytes()
oldplan=json.loads(oldplan_raw);plan=copy.deepcopy(oldplan)
assert plan["provider_count"]==124 and plan["node_count"]==125 and plan["project_import_edges"]==193
assert plan["targets"][0]["source"]==delta["original"]
plan["targets"][0]["source"]=selected
plan["source_repair"]={"original_plan":pin(oldplan_raw),"delta":repair["delta"]["pin"],
 "distinct_peer":repair["peer_map"]["pin"],"original_outcome":repair["original_outcome"]["pin"],
 "original_entry":repair["original_entry"]["pin"],
 "qualification":"Only the target source pin is replaced through the exact reversible two-proof delta. All provider rows, imports, graph, original source peer, audits and query contracts remain literal historical records."}
repair["selected_plan"]=put("inputs/repair/SELECTED124_DEPENDENCY_PLAN.json",enc(plan))
target=json.loads((P/"TARGETS.json").read_bytes())[0]
target["source_pin"]=[selected["bytes"],selected["sha256"]];target["source_git_sha1"]=selected["git_blob"]
target["source_plan_git_sha1"]=repair["selected_plan"]["pin"]["git_blob"]
repair["selected_target"]=put("inputs/repair/SELECTED_TARGET.json",enc(target))
join=json.loads(oldjoin)
registry=json.loads((W/"inputs/current/registry.json").read_bytes())
consumed=json.loads((W/"inputs/current/consumed.json").read_bytes())
assert selected["git_blob"] not in consumed["consumed_source_ids"]
assert not any(r["module"]==target["module"] or r["source"]["git_blob"]==selected["git_blob"] for r in registry)
con=Path("/workspace/scratch/5c8c105226cc/local_first_entry_consumption")
assert not (con/(selected["git_blob"]+".json")).exists()
join["schema"]="p196.root972.a0-proof-successor-current-join.v1"
join["targets"]=[{"module":target["module"],"source":selected["git_blob"],"sha256":selected["sha256"],
                 "consumed":False,"accepted":False}]
join["original_join"]=repair["original_join"]["pin"]
join["source_repair"]=repair["delta"]["pin"]
join["local_original_entries"]=[
 {"source":"3c9a58a9b06971dcd8228fa4a5c798704f44dbde","status":"FAILED_STRICT_CONSUMED",
  "entry":repair["original_entry"]["pin"],"outcome":repair["original_outcome"]["pin"]},
 {"source":"bef9e986b1492d774274e3febf196b1e97e9e4a7","status":"LOCAL_FOUR_GATE_VERIFIED",
  "entry":pin((con/"bef9e986b1492d774274e3febf196b1e97e9e4a7.json").read_bytes()),
  "authority":"3a2fc5c46ae69a1d02705c37155754912fb10923"}]
join["qualification"]="Separate exact successor join against the retained CP501 external1053/732 snapshot and current local original entries. Old join and both original entries are immutable. Original comment-census metadata is historical; the new public reservation is separately pinned. No canonical promotion or private-task assertion."
C["current"]["join"]=put("inputs/current/join.json",enc(join))
C["current"]["reservation"]={"path":"inputs/current/reservation.md","pin":pin((W/"inputs/current/reservation.md").read_bytes())}
assert C["current"]["reservation"]["pin"]["git_blob"]=="611c153cdf50926f0248b87e5bc776976093bd40"
C["targets"]={"a0":C["targets"]["a0"]};C["selection_order"]=["a0"];C["adapter_pin"]=None
C["source_repair"]={"helper_pin":pin((W/"controls/source_successor.py").read_bytes()),"files":repair}
C["qualification"]="Fresh singleton for exact reviewed5a810 proof-only repair. Original consumed3c9a packet/controls/outcome and accepted late333 are immutable; no unchanged-source reentry. Original124 providers, runtime, queries, resources and all four stages remain unchanged. Root alone invokes."
summary={"status":"SOURCE_SUCCESSOR_INPUTS_ASSEMBLED_NATIVE_NOT_RUN","selected_source":selected,
 "selected_plan":repair["selected_plan"]["pin"],"selected_target":repair["selected_target"]["pin"],
 "join":C["current"]["join"]["pin"],"original_config":pin((V1/"CONFIG.local.json").read_bytes()),
 "original_adapter":pin((V1/"controls/local_adapter.py").read_bytes()),"native_actions":0}
put("ASSEMBLY.json",enc(summary))
print(json.dumps({"config_draft":C,"assembly":summary},sort_keys=True))
