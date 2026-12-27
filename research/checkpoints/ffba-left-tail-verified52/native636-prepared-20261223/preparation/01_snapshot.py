from pathlib import Path
import hashlib,json,re,copy,difflib,ast
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91")
B=R/"native635_reconstructed/sealed_author"
O=R/"native636"
BASE="9df3bf616add0d8539184959d627095923b93bb9"
TREE="57a89605138472eed9e0bce7ab668d06495c1f43"
PREFIX="research/checkpoints/ffba-left-tail-verified52/"
CP="native636-five-exclusion-runtime-controls-20261223"
PP="original635-selected317-byte-provider-20261223"
def pin(raw):
 return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def emit(rel,raw):
 if isinstance(raw,str):raw=raw.encode()
 p=O/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==raw, "Different existing "+rel
 else:p.write_bytes(raw)
 assert p.read_bytes()==raw
 return pin(raw)
def put(rel,obj):return emit(rel,json.dumps(obj,indent=2,ensure_ascii=False)+"\n")
def load(p):return json.loads(Path(p).read_bytes())
checks=[]
def ck(name,value):
 checks.append({"id":name,"pass":bool(value)})
 assert value,name
def copyfile(src,dst):return emit(dst,Path(src).read_bytes())
candidate=load(R/"native635_original_intake/execution_candidate_binding.json")
ck("executed candidate",candidate["candidate"]=="4a4d07c5fa53e70c05009dd16b7774d251cf9864")
obs=candidate["candidate_file_readbacks"]
snap={}
for section,names in {
 "provider":["copy_original634_selected313.py","copy634_spec.json","selected313_pairs.json"],
 "controls":["run_new_targets.py","restore_runtime36.py","workflow.template.yml.txt","target_plan.json","controls_manifest.json","provider_catalog.json","accepted313_closure.json","source_selection.json","inherited67_workflow_inventory.json","trusted_build.py","install_runtime36.py","validate_static.py","action_pins.json","historical_inventory_downloader.py"]
}.items():
 directory={"provider":"original634-selected313-byte-provider-20261223","controls":"native635-five-ten-sources-runtime-controls-20261223"}[section]
 for name in names:
  raw=(B/section/name).read_bytes();expected=obs[PREFIX+directory+"/"+name];p=pin(raw)
  ck("actual635 "+section+"/"+name,p["bytes"]==expected["bytes"] and p["sha256"]==expected["sha256"] and p["git_blob"]==expected.get("git_blob",expected.get("git_blob_sha")))
  snap[section+"/"+name]=emit("preparation/baseline/"+section+"/"+name,raw)
copyfile(R/"native635_original_intake/execution_candidate_binding.json","preparation/baseline/executed635_candidate_binding.json")
normal=[]
for name,expected in [("native635_cap_full_review.json","76ef7a3feea69b3e42dcfd3d9a3e973e5c5160deb9493c5d0f79c0d7d5dec9d4"),("native635_cap_binding.json","23d380f64ebaa7c843cb90e606ec52fbec1fadda76e5f40340570738815d2843")]:
 p=O/"preparation/adopted_peers"/name;raw=p.read_bytes()
 if pin(raw)["sha256"]!=expected and raw.endswith(b"\n") and pin(raw[:-1])["sha256"]==expected:
  normal.append({"path":str(p.relative_to(O)),"first_saved":pin(raw),"correction":"Remove one extra LF introduced by initial copy write; exact fetched bytes restored."});p.write_bytes(raw[:-1]);raw=raw[:-1]
 ck("full prior peer "+name,pin(raw)["sha256"]==expected)
 emit("controls/adopted_peers/"+name,raw);emit("provider/adopted_peers/"+name,raw)
for src,dst in [
 ("five_exclusion_b847_repair/RootEightPhaseFortyThreeSevenFiveExclusion.lean","controls/source/RootEightPhaseFortyThreeSevenFiveExclusion.lean"),
 ("five_exclusion_b847_repair/history/failed_b847.lean.txt","preparation/source_repair/history/failed_b847.lean.txt"),
 ("five_exclusion_b847_repair/repair_delta.json","preparation/source_repair/repair_delta.json"),
 ("five_exclusion_b847_repair/COMPLETE_AUTHOR_MAP.json","preparation/source_repair/COMPLETE_AUTHOR_MAP.json"),
 ("five_exclusion_b847_repair_tail_peer/review.json","controls/adopted_peers/target_01_repair_tail53.json"),
 ("five_exclusion_b847_repair_tail_peer/LOCAL_BINDING.json","controls/adopted_peers/target_01_repair_tail_binding.json"),
 ("five_exclusion_b847_repair_tail_peer/adopted_peers/complete_cap366_report.json","controls/adopted_peers/target_01_prior_cap366.json")
]:copyfile(R/src,dst)
put("preparation/baseline_snapshot.json",{"schema":"p196-native636-exact635-baseline/v1","status":"PASS","base652":BASE,"tree":TREE,"candidate":candidate["candidate"],"files":snap,"checks":checks,"copy_write_history":normal,"subject_execution":False})
print(json.dumps({"copied":len(snap),"checks":len(checks),"base652":BASE,"subject_execution":False}))
