from pathlib import Path
import hashlib,json,re
R=Path("/workspace/scratch/ffba608bf883/ffba_recovery91");O=R/"native636";B=R/"native635_reconstructed/sealed_author";C=O/"controls";P=O/"provider"
rows=[]
def ck(n,v):rows.append({"id":n,"pass":bool(v)})
def load(p):return json.loads(Path(p).read_bytes())
def pin(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def checkpin(label,p,expected):
 actual=pin(Path(p).read_bytes())
 ck(label,actual["bytes"]==expected["bytes"] and actual["sha256"]==expected["sha256"] and ("git_blob" not in expected or expected["git_blob"]==actual["git_blob"]))
def identity_row(r):return (r["path"],r.get("sha",r.get("git_blob",r.get("git_blob_sha"))),r.get("size",r.get("bytes")))
def run():
 plan=load(C/"target_plan.json");spec=load(P/"copy635_spec.json");manifest=load(C/"controls_manifest.json");inputs=load(C/"provider_inputs/original635.json")
 actual={p.relative_to(C).as_posix() for p in C.rglob("*") if p.is_file() and p.name not in ["controls_manifest.json","workflow.template.yml.txt","SECTION_MANIFEST.json"]}
 ck("exact control manifest membership",actual=={x["path"] for x in manifest["files"]})
 for item in manifest["files"]:checkpin("control bound "+item["path"],C/item["path"],item)
 actualp={p.relative_to(P).as_posix() for p in P.rglob("*") if p.is_file() and p.name!="SECTION_MANIFEST.json"}
 ck("exact provider input membership",actualp=={x["path"] for x in inputs["files"]})
 for item in inputs["files"]:checkpin("provider bound "+item["path"],P/item["path"],item)
 for name,item in spec["input_pins"].items():checkpin("spec input bound "+name,P/name,item)
 checkpin("spec selected manifest",P/spec["selected_manifest"]["path"],spec["selected_manifest"])
 provider=plan["providers"][0]
 ck("single fixed provider",len(plan["providers"])==1 and provider["id"]=="original635" and provider["packet_directory"]=="original635-selected317-byte-provider-20261223")
 ck("provider script pin",pin((P/provider["script"]).read_bytes())["sha256"]==provider["script_sha256"])
 ck("provider input manifest pin",pin((C/provider["input_manifest_file"]).read_bytes())["sha256"]==provider["input_manifest_sha256"])
 ck("plan core pin",pin((C/plan["authority"]["core_file_in_packet"]).read_bytes())["sha256"]==plan["authority"]["core_sha256"])
 ck("plan closure pin",pin((C/plan["authority"]["closure_file"]).read_bytes())["sha256"]==plan["authority"]["closure_sha256"])
 ck("plan catalog pin",pin((C/plan["provider_catalog"]["file"]).read_bytes())["sha256"]==plan["provider_catalog"]["sha256"])
 ck("plan current acceptance pin",pin((C/plan["authority"]["current_native_acceptance_file"]).read_bytes())["sha256"]==plan["authority"]["current_native_acceptance_sha256"])
 ck("scope exact base",load(C/"root_authority/ROOT_SCOPE.json")["candidate_base"]=="9df3bf616add0d8539184959d627095923b93bb9")
 receipt=provider["receipt_expected"]
 for key in ["new_acceptance_claim","original635_gate_or_intake_reexecuted","ready_for_new_proof_gate","archive_prefix_previously_observed"]:ck("typed false receipt field "+key,type(receipt[key]) is bool and receipt[key] is False)
 ck("literal zero-counter policy",provider["zero_counters"]==load(B/"controls/target_plan.json")["providers"][0]["zero_counters"])
 ck("exact receipt counts",receipt["copied_pairs"]==receipt["copied_source_files"]==receipt["copied_object_files"]==317 and receipt["opened_archive_member_bodies"]==635 and receipt["selected_pair_bytes"]==230679447 and receipt["selected_bytes"]==791096025)
 inv=load(C/"inherited68_workflow_inventory.json");pub=load(O/"preparation/actual_base_publication_authentication.json")
 ck("Root actual68 evidence raw list",isinstance(inv,list) and len(inv)==68 and pub["actual68_workflow_inventory"]==inv)
 ck("Root actual publication",pub["commit"]=="9df3bf616add0d8539184959d627095923b93bb9" and pub["tree"]=="57a89605138472eed9e0bce7ab668d06495c1f43" and pub["accepted_count"]==652)
 ck("actual commit tree binding",pub["actual_commit"]["sha"]==pub["commit"] and pub["actual_commit"]["tree"]["sha"]==pub["tree"])
 ck("exact base unique workflow paths",len({x["path"] for x in inv})==68)
 for x in inv:
  ck("actual inherited workflow "+x["path"],x["type"]=="file" and x["url"].endswith("ref="+pub["commit"]) and x["git_url"].endswith(x["sha"]) and re.fullmatch(r"[0-9a-f]{40}",x["sha"]) is not None)
 ck("636 workflow absent before candidate",not any(x["path"]==".github/workflows/ffba-five-exclusion-native636.yml" for x in inv))
 previous=load(B/"controls/inherited67_workflow_inventory.json")["files"]
 now={x["path"]:identity_row(x) for x in inv};old={x["path"]:identity_row(x) for x in previous}
 ck("literal67 inherited path-sha-size identities",all(now.get(k)==v for k,v in old.items()) and len(old)==67)
 oldwf=pin((B/"controls/workflow.template.yml.txt").read_bytes())
 ck("actual635 exact added workflow",now[".github/workflows/ffba-five-ten-sources-native635.yml"]==(".github/workflows/ffba-five-ten-sources-native635.yml",oldwf["git_blob"],oldwf["bytes"]))
 ck("only635 added to prior67",set(now)-set(old)=={".github/workflows/ffba-five-ten-sources-native635.yml"})
 for sec in ["controls","provider"]:ck("current catalog copies agree "+sec,(O/sec/"core652.json").read_bytes()==(R/"native635_original_intake/core652.json").read_bytes())
 ck("prior complete Cap3701 report",pin((C/"adopted_peers/native635_cap_full_review.json").read_bytes())["sha256"]=="76ef7a3feea69b3e42dcfd3d9a3e973e5c5160deb9493c5d0f79c0d7d5dec9d4")
 ck("source review binding",pin((C/plan["targets"][0]["source_review"]["path"]).read_bytes())["sha256"]==plan["targets"][0]["source_review"]["sha256"])
 ck("provider and control authority scope same",(C/"root_authority/ROOT_SCOPE.json").read_bytes()==(P/"root_authority/ROOT_SCOPE.json").read_bytes())
 ck("actual source proof closure count",len(load(C/"accepted317_closure.json")["pairs"])==len(load(P/"selected317_pairs.json"))==317)
error=None
try:run()
except Exception as e:error={"type":type(e).__name__,"message":str(e)};ck("adapter completed",False)
result={"schema":"p196-native636-author-complete-binding-validation/v1","status":"PASS" if all(x["pass"] for x in rows) and error is None else "FAIL","checks":rows,"check_count":len(rows),"error":error,"subject_imports":0,"subject_execution":0,"fresh_remote_reads":0}
p=O/"preparation/validation/binding_checks.json";p.parent.mkdir(parents=True,exist_ok=True);p.write_text(json.dumps(result,indent=2)+"\n")
print(json.dumps({"status":result["status"],"checks":len(rows),"failures":[r for r in rows if not r["pass"]],"error":error}))
raise SystemExit(0 if result["status"]=="PASS" else 1)
