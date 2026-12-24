#!/usr/bin/env python3
"""Verify original accepted complete-original1110 evidence without invoking Lean or a checker."""
import hashlib,io,json,re,tarfile,zipfile
from pathlib import Path,PurePosixPath
def ident(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def gitblob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def save(p,b):p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b)
def js(v):return (json.dumps(v,sort_keys=True,indent=2)+"\n").encode()
AX=re.compile(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",re.S)
ALLOW={"propext","Classical.choice","Quot.sound"}
def axioms(b,eps):
 text=b.decode();found=AX.findall(text);ans={n:[x.strip() for x in a.split(",") if x.strip()] for n,a in found}
 assert len(found)==len(ans)==len(eps) and set(ans)==set(eps) and not AX.sub("",text).strip()
 assert all(set(a)<=ALLOW for a in ans.values());return ans
def main():
 p=Path(__file__).resolve().parent
 source="8f5f0c315dba1027c583ba2cec0045900be6955a";permanent="8dd9619bff4f26bb273cb1f21f0467f6acc1c51a"
 original=(p/"original_artifact.zip").read_bytes()
 assert ident(original)=={"bytes":26696291,"sha256":"70f67472ccaf997b54fdd16c5b95bb0ba52b6071964823fd1c41fc674910fd37"}
 base="_temp/r8-original1110-run/";published="p196-algorithm/p196-algorithm/reports/research/Direct196Original1110/cohorts/"+source+"/"
 expected_sources={
  "OriginalOverflowNineRuns": "8806c5af5fb80794724a948749cf1cadad75766441641b0cc507b1ebd6679052",
  "Original1110Grammar": "8a27e52b8b990aa1e1ed14b66eea1eaf2532f5dc8b2d101279fb6b0d043fd7cd",
  "Original1110Canonical": "6bfe1652a006a16675fc0e5901cfa27ab54a49cc01321638ecd275ff87031aa7",
  "OriginalFourStepLanguages": "f7c114d2e2cb746290c521fa805b45aafd349a454d3b7a960bf532669489cab5"
}
 members=[];receipts=[];target_rows=[];stages=[]
 with zipfile.ZipFile(io.BytesIO(original)) as z:
  names=set(z.namelist());assert len(names)==285
  for n in sorted(names):
   b=z.read(n);members.append({"path":n,**ident(b)})
  control_raw=z.read(base+"evidence/control.json");control=json.loads(control_raw)
  assert ident(control_raw)["sha256"]=="4b24d52daeb849b13b9f59b2b01487db27add128ee627d0eb6b38d683a98034f"
  raw=z.read(base+"evidence/result.json");result=json.loads(raw)
  assert result["status"]=="FOUR_SOURCE_SIX_ENDPOINT_STRICT_STANDALONE_PASS"
  assert result["source_commit"]==source and result["run_id"]=="51680522118" and result["run_attempt"]=="1"
  assert result["new_module_count"]==4 and result["new_endpoint_count"]==6 and result["native_processes"]==9
  assert result["old_compiles"]==result["old_replays"]==0 and result["original_module_count"]==82
  assert result["control_sha256"]==ident(control_raw)["sha256"]
  assert result["toolchain"]=="leanprover/lean4:v4.19.0" and result["checker_commit"]=="e11f65c651edd58d68ba260015d2bfde5102cd7f"
  assert result["runtime"]==control["runtime"] and result["all_original_bytes_unchanged"] and result["all_new_object_bytes_unchanged_after_replay"]
  limits={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200}
  assert result["limits"]==limits and len(result["cpu_affinity"])==1 and result["canonical_verifier_or_policy_changes"] is False
  eps=[e for t in control["targets"] for e in t["endpoints"]];assert len(set(eps))==6
  audit=z.read(base+"ImportedExpandedAudit.lean")
  assert ident(audit)=={"bytes":5018,"sha256":"13f7a896990e75d41de8db64ed058f98e952d8d6f9d1019c9c573a1c7b55fb7c"}
  assert re.findall(r"(?m)^import (\S+)$",audit.decode())==[t["module"] for t in control["targets"]]
  assert len(re.findall(r"(?m)^example\b",audit.decode()))==6
  assert re.findall(r"(?m)^#print axioms (\S+)$",audit.decode())==eps
  observed=axioms(z.read(base+"cohort_audit/evidence/audit.log"),eps);assert observed==result["axioms"]
  assert all(set(observed[e])==ALLOW for e in eps)
  snapshots=json.loads(z.read(base+"evidence/snapshots.json"));assert len(snapshots)==result["snapshot_file_count"]==802
  assert [r["stage"] for r in result["records"]]==["compile","replay"]*4+["audit"]
  native_root=result["records"][0]["cwd"].removesuffix("/work/new_sources")+"/"
  assert native_root.endswith("/r8-original1110-run/")
  compiler="/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
  checker="/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
  for i,(t,accepted) in enumerate(zip(control["targets"],result["targets"])):
   module=t["module"];short=module.split(".")[-1];rel=module.replace(".","/")
   src=z.read(base+"work/new_sources/"+rel+".lean");obj=z.read(base+"work/new_lib/"+rel+".olean")
   assert ident(src)=={k:t[k] for k in ["bytes","sha256"]} and ident(src)["sha256"]==expected_sources[short]==accepted["source_sha256"]
   assert ident(obj)=={"bytes":accepted["object_bytes"],"sha256":accepted["object_sha256"]}
   assert accepted["module"]==module and accepted["endpoints"]==t["endpoints"] and accepted["status"]=="STRICT_COMPILE_SAME_OBJECT_REPLAY_EXPANDED_IMPORTED_AUDIT_PASS"
   assert snapshots[native_root+"work/new_sources/"+rel+".lean"]==ident(src)["sha256"]
   assert snapshots[native_root+"work/new_lib/"+rel+".olean"]==ident(obj)["sha256"]
   for j,stage in enumerate(["compile","replay"]):
    name=base+"targets/"+module+"/evidence/"+stage
    rr=json.loads(z.read(name+".json"));log=z.read(name+".log")
    assert rr=={k:v for k,v in result["records"][2*i+j].items() if k!="module"}
    assert rr["status"]=="PASS" and rr["exit_code"]==0 and rr["limits"]==limits and rr["LEAN_NUM_THREADS"]=="1"
    assert rr["LEAN_PATH"]==native_root+"work/new_lib"
    assert rr["source_sha256"]==ident(src)["sha256"] and rr["object_sha256"]==ident(obj)["sha256"]
    assert rr["audit_source_sha256"]==ident(audit)["sha256"] and rr["log_sha256"]==ident(log)["sha256"]
    if stage=="compile":
     assert rr["command"]==[compiler,"-DwarningAsError=true","-j1","-o",native_root+"work/new_lib/"+rel+".olean",native_root+"work/new_sources/"+rel+".lean"]
     assert axioms(log,t["endpoints"])=={e:observed[e] for e in t["endpoints"]}
    else:
     assert rr["command"]==[checker,"-v",module]
     assert rr["input_object_sha256"]==rr["object_sha256"] and log.decode()=="replaying "+module+"\n"
    stages.append({"module":module,"stage":stage,"seconds":rr["seconds"],"exit_code":0,"log_sha256":rr["log_sha256"]})
   target_rows.append({**accepted,"source_bytes":len(src),"source_git_blob":gitblob(src),
     "object_git_blob":gitblob(obj),"compile_seconds":stages[-2]["seconds"],"replay_seconds":stages[-1]["seconds"],
     "trace_present":False,"original_proof_commit":permanent})
   save(p/"new_accepted_module_cache"/(rel+".lean"),src);save(p/"new_accepted_module_cache"/(rel+".olean"),obj)
  rr=json.loads(z.read(base+"cohort_audit/evidence/audit.json"));log=z.read(base+"cohort_audit/evidence/audit.log")
  assert rr==result["records"][-1] and rr["status"]=="PASS" and rr["exit_code"]==0 and rr["limits"]==limits and rr["LEAN_NUM_THREADS"]=="1"
  assert rr["command"]==[compiler,"-DwarningAsError=true","-j1",native_root+"ImportedExpandedAudit.lean"]
  assert rr["input_object_sha256"]==rr["object_sha256"]==result["targets"][-1]["object_sha256"]
  assert rr["audit_source_sha256"]==ident(audit)["sha256"] and rr["log_sha256"]==ident(log)["sha256"]
  stages.append({"stage":"expanded_imported_audit","seconds":rr["seconds"],"exit_code":0,"log_sha256":rr["log_sha256"]})
  dmraw=z.read(base+"evidence/dependency_manifest.json");dm=json.loads(dmraw)
  assert ident(dmraw)["sha256"]==control["packet_files"]["dependency_manifest.json"]["sha256"]=="5ef9146269b19fb3288debc30b92570030bc726d35aa503de8ff5da42f7d8a2b"
  assert len(dm["module_bindings"])==82
  trace_bindings=0
  for row in dm["module_bindings"]:
   src=z.read(base+row["source_path"]);obj=z.read(base+"work/new_lib/"+row["module"].replace(".","/")+".olean")
   assert ident(src)=={"bytes":row["source_bytes"],"sha256":row["source_sha256"]}
   assert ident(obj)=={"bytes":row["object_bytes"],"sha256":row["object_sha256"]}
   assert snapshots[native_root+row["source_path"]]==row["source_sha256"]
   assert snapshots[native_root+row["object_path"]]==row["object_sha256"]
   assert snapshots[native_root+"work/new_lib/"+row["module"].replace(".","/")+".olean"]==row["object_sha256"]
   if row.get("trace_path"):
    assert snapshots[native_root+row["trace_path"]]==row["trace_sha256"];trace_bindings+=1
  assert trace_bindings==75
  runtime=json.loads(z.read("_temp/r8-runtime-hydration.json"))
  assert runtime["status"]=="EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH" and runtime["artifact_id"]==17786433755
  assert runtime["manifest_sha256"]==control["runtime"]["manifest_sha256"] and runtime["export_receipt_sha256"]==control["runtime"]["export_receipt_sha256"]
  assert runtime["artifact_sha256"]==control["runtime_hydration"]["artifact_sha256"] and runtime["bundle_sha256"]==control["runtime_hydration"]["bundle_sha256"]
  assert runtime["native_processes_launched"]==runtime["runtime_builds"]==runtime["p196_compilations"]==runtime["p196_replays"]==0
  assert runtime["source_workflow_catalogue_failure_preserved"] is True
  pre=json.loads(z.read("_temp/r8-original1110-preflight/evidence/preparation.json"));assert pre["snapshot_file_count"]==789 and pre["native_processes"]==0
  assert len(target_rows)==4
  published_rows=[]
  for name in ["accepted_new_module_cache.tar.gz","accepted_new_module_cache_manifest.json","verification.json"]:
   b=z.read(published+name);save(p/"published"/name,b);published_rows.append({"path":name,**ident(b),"git_blob":gitblob(b)})
  archive=z.read(published+"accepted_new_module_cache.tar.gz")
  assert ident(archive)=={"bytes":361474,"sha256":"54d63d8d3048ae25c49435a1bc215d2240cf48aff8af4d56827e58722030b8c7"}
  assert gitblob(archive)=="e1c1ee1e3ecd946caeafb5eb408a66078195b52f"
  assert z.read(published+"verification.json")==raw
  manifest=json.loads(z.read(published+"accepted_new_module_cache_manifest.json"))
  assert manifest["source_commit"]==source and manifest["module_count"]==4 and manifest["audited_endpoint_count"]==6
  assert manifest["targets"]==result["targets"] and manifest["publish_to_main"] is False
  expected={r["path"]:r for r in manifest["archive_members"]};assert len(expected)==32
  with tarfile.open(fileobj=io.BytesIO(archive),mode="r:gz") as tar:
   actual={}
   for member in tar:
    rel=PurePosixPath(member.name);assert member.isfile() and not rel.is_absolute() and ".." not in rel.parts
    b=tar.extractfile(member).read();assert ident(b)=={k:expected[member.name][k] for k in ["bytes","sha256"]}
    actual[member.name]=b
   assert set(actual)==set(expected)
   assert actual["ImportedExpandedAudit.lean"]==audit and actual["evidence/result.json"]==raw and actual["evidence/control.json"]==control_raw
   for t in control["targets"]:
    rel=t["module"].replace(".","/")
    assert actual["sources/"+rel+".lean"]==z.read(base+"work/new_sources/"+rel+".lean")
    assert actual["lib/"+rel+".olean"]==z.read(base+"work/new_lib/"+rel+".olean")
  for name in sorted(names):
   if (name.startswith(base+"evidence/") or name.startswith(base+"targets/") or name.startswith(base+"cohort_audit/")
       or name==base+"ImportedExpandedAudit.lean" or name.startswith("_temp/r8-original1110-preflight/")
       or name=="_temp/r8-runtime-hydration.json"):
    b=z.read(name);save(p/"original_receipts"/name,b);receipts.append({"archive_member":name,**ident(b)})
  full_types=re.findall(r"(?ms)^(example\b.*?)(?=^(?:example\b|#print axioms ))",audit.decode());assert len(full_types)==6
  type_evidence={"status":"ACTUAL_STRICT_IMPORTED_EXPANDED_TYPE_AUDIT_PASS","audit_source":ident(audit),
   "statements":[{"endpoint":ep,"full_expanded_example":stmt,"observed_axioms":observed[ep]} for ep,stmt in zip(eps,full_types)]}
  save(p/"endpoint_type_evidence.json",js(type_evidence))
  save(p/"new4_object_identities.json",js({"status":result["status"],"source_commit":source,"permanent_proof_commit":permanent,"modules":target_rows}))
  original_manifest={"schema":"original1110-accepted-original-artifact-member-manifest-v1",
    "artifact_id":17805694587,"run_id":51680522118,"job_id":159754563642,"source_commit":source,
    "original_zip":ident(original),"member_count":len(members),"archive_members":members}
  save(p/"original_zip_manifest.json",js(original_manifest))
  intake={"schema":"original1110-accepted-original-evidence-intake-v1","status":"EXACT_ORIGINAL_4_COMPILE_4_REPLAY_6_EXPANDED_ENDPOINT_AUDITS_VERIFIED",
    "artifact_id":17805694587,"run_id":51680522118,"job_id":159754563642,"source_commit":source,
    "permanent_proof_commit":permanent,"permanent_tree":"835db726b0e288eca9b34023567cb8b1f5aecbe1",
    "permanent_path":"reports/research/Direct196Original1110/cohorts/"+source,
    "original_zip":ident(original),"published_files":published_rows,"native_processes":9,
    "strict_compiles":4,"official_same_object_replays":4,"combined_expanded_audit_processes":1,
    "full_statement_audits":6,"accepted_endpoint_count":6,"old_compiles":0,"old_replays":0,
    "old_source_object_bindings_verified":82,"old_trace_snapshot_bindings_verified":75,
    "original_preparation_snapshots":789,"final_snapshots":802,"immutable_audit_source":ident(audit),
    "observed_axioms":observed,"stages":stages,"native_seconds_total":sum(s["seconds"] for s in stages),
    "source_object_cache":target_rows,"raw_receipts":receipts,
    "published_cache_all32_members_verified":True,"intake_native_processes":0,
    "reference_mutations":0,"mathematical_status":"Four new modules and six endpoints are accepted for their stated scopes; P196 remains unresolved.",
    "dependency_credit":"82 original dependencies retain existing acceptance. No original dependency was recompiled or replayed.",
    "runtime_qualification":"The original runtime export is accepted; its unrelated original catalogue failure remains preserved."}
  save(p/"artifact_intake.json",js(intake))
  print(json.dumps({"status":intake["status"],"new_targets":4,"full_type_audits":6,"old_bindings":82,
    "stage_seconds":stages,"native_seconds_total":intake["native_seconds_total"],"permanent_commit":permanent,
    "published_files":published_rows,"intake_identity":ident(js(intake))},indent=2))
if __name__=="__main__":main()
