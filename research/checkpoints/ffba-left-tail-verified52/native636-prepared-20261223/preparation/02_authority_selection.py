from pathlib import Path
import hashlib,json,re,copy
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91");B=R/"native635_reconstructed/sealed_author";O=R/"native636"
BASE="9df3bf616add0d8539184959d627095923b93bb9";TREE="57a89605138472eed9e0bce7ab668d06495c1f43"
def pin(raw):return {"bytes":len(raw),"sha256":hashlib.sha256(raw).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(raw)).encode()+b"\0"+raw).hexdigest()}
def load(p):return json.loads(Path(p).read_bytes())
def emit(rel,raw):
 if isinstance(raw,str):raw=raw.encode()
 p=O/rel;p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==raw,rel
 else:p.write_bytes(raw)
 return pin(raw)
def put(rel,obj):return emit(rel,json.dumps(obj,indent=2,ensure_ascii=False)+"\n")
plan=load(B/"controls/target_plan.json");core=load(R/"native635_original_intake/core652.json");acc=load(R/"native635_original_intake/acceptance.json")
assert len(core["pairs"])==core["accepted_count"]==652 and acc["accepted_ordinals"]==[649,650,651,652]
assert core["pairs"][:648]==load(B/"controls/core648.json")["pairs"]
assert acc["new_pairs"]==core["pairs"][648:] and acc["whole_batch_passed"] is False and acc["whole_batch_acceptance"] is False
src=(O/"controls/source/RootEightPhaseFortyThreeSevenFiveExclusion.lean").read_bytes()
assert pin(src)["sha256"]=="4ba50cfdf25d8a2a35672e7a0879fdbaccd99d062a9f566acf899d54e2c31797"
imports=re.findall(r"^import[ \t]+([A-Za-z_][A-Za-z_0-9.']*)[ \t]*$",src.decode(),re.M)
catalog={x["module"]:(i+1,x) for i,x in enumerate(core["pairs"])};seen=set()
def visit(m):
 if not m.startswith("P196.") or m in seen:return
 assert m in catalog;seen.add(m)
 for d in catalog[m][1]["imports"]:visit(d)
for m in imports:visit(m)
pairs=[dict(ordinal=i+1,**r) for i,r in enumerate(core["pairs"]) if r["module"] in seen]
prior=load(B/"provider/selected313_pairs.json");priorby={r["module"]:r for r in prior}
assert len(pairs)==317 and seen==set(priorby)|{r["module"] for r in core["pairs"][648:]}
assert core["pairs"][613]["module"] not in seen
root="p196_native635_five_ten_sources_remaining/lean";prefix="/home/runner/work/_temp/"
originals={x["module"]:x for x in acc["successful_targets"]};plans={x["module"]:x for x in plan["targets"][:4]}
selected=[]
for row in pairs:
 m=row["module"];new=m in originals
 item=copy.deepcopy(priorby[m]) if not new else copy.deepcopy(row)
 item["provenance"]="ORIGINAL635_ACCEPTED_PREFIX_TARGET" if new else "ORIGINAL635_SELECTED313_INPUT"
 item["original_location"]=root
 for kind,ext in [("source",".lean"),("object",".olean")]:
  relative=m.replace(".","/")+ext
  size=(plans[m]["source_bytes"] if kind=="source" else originals[m]["object_bytes"]) if new else priorby[m][kind]["bytes"]
  item[kind]={"relative":relative,"original_absolute_path":prefix+root+"/"+relative,"archive_suffix":root+"/"+relative,"full_archive_member":None,"bytes":size,"sha256":row[kind+"_sha256"],"mode":"0444"}
 for k in ["ordinal","module","imports","source_sha256","object_sha256"]:assert item[k]==row[k]
 selected.append(item)
assert sum(r[k]["bytes"] for r in selected for k in ("source","object"))==230679447
closure={"schema":"p196-native636-accepted317-import-closure/v1","authority_count":652,"authority_commit":BASE,"target_modules":[plan["targets"][4]["module"]],"pairs":pairs,"pair_count":317,"accepted614_included":False,"exact_old313_plus_ordinals":[649,650,651,652],"accepted_replay":False}
closurepin=put("controls/accepted317_closure.json",closure)
emit("provider/root_authority/accepted317_closure.json",(O/"controls/accepted317_closure.json").read_bytes())
put("provider/selected317_pairs.json",selected)
copies={
 "provider/core652.json":R/"native635_original_intake/core652.json",
 "provider/original635_acceptance.json":R/"native635_original_intake/acceptance.json",
 "provider/retained_artifact_metadata.json":R/"native635_original_intake/retained_artifact_metadata.json",
 "provider/original635_target_plan.json":B/"controls/target_plan.json",
 "provider/prior_selected313_pairs.json":B/"provider/selected313_pairs.json",
 "provider/prior_copy634_spec.json":B/"provider/copy634_spec.json",
 "provider/history/copy_original634_selected313.py":B/"provider/copy_original634_selected313.py",
 "provider/evidence/original_candidate_binding.json":R/"native635_original_intake/execution_candidate_binding.json",
 "provider/evidence/original_workflow.yml.txt":B/"controls/workflow.template.yml.txt",
 "provider/evidence/original_run_new_targets.py.txt":B/"controls/run_new_targets.py",
 "provider/evidence/original_restore_runtime36.py.txt":B/"controls/restore_runtime36.py",
 "provider/historical_inventory_downloader.py":B/"provider/historical_inventory_downloader.py",
 "controls/core652.json":R/"native635_original_intake/core652.json",
 "controls/adopted_authority/current_native_acceptance.json":R/"native635_original_intake/acceptance.json",
 "controls/inherited68_workflow_inventory.json":R/"native635_original_intake/actual68_workflow_inventory.json",
 "preparation/actual_base_publication_authentication.json":R/"native635_original_intake/PUBLICATION_AUTHENTICATION.json"
}
for dst,path in copies.items():emit(dst,path.read_bytes())
for name in ["trusted_build.py","install_runtime36.py","validate_static.py","action_pins.json","historical_inventory_downloader.py"]:emit("controls/"+name,(B/"controls"/name).read_bytes())
scope={"schema":"p196-native636-root-authorized-scope-binding/v1","status":"INACTIVE_SOURCE_ONLY","authority_count":652,"candidate_base":BASE,"candidate_base_tree":TREE,"target_count":1,"audits":8,"accepted_pairs":317,"selected_proof_bodies":634,"selected_proof_bytes":230679447,"selected_bodies":635,"runtime_bytes":560416578,"selected_total_bytes":791096025,"source":pin(src),"closure":closurepin,"original_artifact":{"id":17947780056,"bytes":1026860409,"sha256":"6d96b204c6ee535e75b9134c442fae030851c1576d235f5d27a445e189338ce7"},"resources":plan["resources"],"actual_inherited_workflows":68,"branch":"ci/ffba-five-exclusion-repair636-20261223","workflow":".github/workflows/ffba-five-exclusion-native636.yml","root_sole_activation_and_original_owner":True,"accepted614_included":False,"publication_authentication":pin((R/"native635_original_intake/PUBLICATION_AUTHENTICATION.json").read_bytes())}
for section in ["controls","provider"]:put(section+"/root_authority/ROOT_SCOPE.json",scope)
print(json.dumps({"closure":closurepin,"selected":pin((O/"provider/selected317_pairs.json").read_bytes()),"pairs":len(pairs),"selected_proof_bytes":230679447,"copied_texts":len(copies)+5,"base":BASE,"subject_execution":False},indent=2))
