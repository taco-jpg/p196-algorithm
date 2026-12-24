#!/usr/bin/env python3
"""Verify original accepted0110 evidence without invoking Lean or a checker."""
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
 source="2419c4bcb4dabaff5607f40c953f1839aeef39d0";permanent="f317a3b923687cdd387ce9b8178ea5de933eaf86"
 original=(p/"original_artifact.zip").read_bytes()
 assert ident(original)=={"bytes":26865086,"sha256":"a414a09987a3c78184ae49057a5d639cf26fb671271d88747a13869170aba7d5"}
 base="_temp/r8-1110-run/";published="p196-algorithm/p196-algorithm/reports/research/Direct196Incoming1110/cohorts/"+source+"/"
 expected_sources={"Incoming1110LowRuns":"e635a31a53552e6f8bcbf893356c255ccad03bd0cb1215772dd040a2bedb0413","Incoming1110MixedRuns":"3a0284e97df002af0dab973dbac4507a6daf8ef068eb69cd65b2d591929537f7","Incoming1110LowDouble":"77ac2102e8cd3439c8f90c1f2a05d4d4665b6eadfb6f94398ffa8a6578aba5c7","Incoming1110RunGuard":"6d2461a262cd536feff57c2d135eca2ac699fd3e4c7c85d19661f0ac8c790374","Incoming1110Canonical":"9abe83bb54aa92660d747754f42baf2f5c5896d09844fb7d568fc91d3d584f97"}
 members=[];receipts=[];target_rows=[];stages=[]
 with zipfile.ZipFile(io.BytesIO(original)) as z:
  names=set(z.namelist());assert len(names)==256
  for n in sorted(names):
   b=z.read(n);members.append({"path":n,**ident(b)})
  control_raw=z.read(base+"evidence/control.json");control=json.loads(control_raw)
  assert ident(control_raw)["sha256"]=="6e6ee44bdb4381f7b366e1aa35e502d396d5652657713b74b66795ba46cbbe9a"
  raw=z.read(base+"evidence/result.json");result=json.loads(raw)
  assert result["status"]=="FIVE_SOURCE_SEVEN_ENDPOINT_STRICT_STANDALONE_PASS"
  assert result["source_commit"]==source and result["run_id"]=="51678274338" and result["run_attempt"]=="1"
  assert result["new_module_count"]==5 and result["new_endpoint_count"]==7 and result["native_processes"]==11
  assert result["old_compiles"]==result["old_replays"]==0 and result["original_module_count"]==78
  assert result["control_sha256"]==ident(control_raw)["sha256"]
  assert result["toolchain"]=="leanprover/lean4:v4.19.0" and result["checker_commit"]=="e11f65c651edd58d68ba260015d2bfde5102cd7f"
  assert result["runtime"]==control["runtime"] and result["all_original_bytes_unchanged"] and result["all_new_object_bytes_unchanged_after_replay"]
  limits={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200}
  assert result["limits"]==limits and len(result["cpu_affinity"])==1 and result["canonical_verifier_or_policy_changes"] is False
  eps=[e for t in control["targets"] for e in t["endpoints"]];assert len(set(eps))==7
  audit=z.read(base+"ImportedExpandedAudit.lean")
  assert ident(audit)=={"bytes":6648,"sha256":"789c26a21a8fa8a4c4b1886b4f654d51ca366b73862aa0e90460fad205d67dd0"}
  assert re.findall(r"(?m)^import (\S+)$",audit.decode())==[t["module"] for t in control["targets"]]
  assert len(re.findall(r"(?m)^example\b",audit.decode()))==7
  assert re.findall(r"(?m)^#print axioms (\S+)$",audit.decode())==eps
  observed=axioms(z.read(base+"cohort_audit/evidence/audit.log"),eps);assert observed==result["axioms"]
  assert all(set(observed[e])==ALLOW for e in eps)
  snapshots=json.loads(z.read(base+"evidence/snapshots.json"));assert len(snapshots)==result["snapshot_file_count"]==766
  assert [r["stage"] for r in result["records"]]==["compile","replay"]*5+["audit"]
  native_root=result["records"][0]["cwd"].removesuffix("/work/new_sources")+"/"
  assert native_root.endswith("/r8-1110-run/")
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
  assert ident(dmraw)["sha256"]==control["packet_files"]["dependency_manifest.json"]["sha256"]=="260879a2223d2c1b62f05cfa728031c4fee7823fdb4fa9c35cbe58b92098505d"
  assert len(dm["module_bindings"])==78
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
  pre=json.loads(z.read("_temp/r8-1110-preflight/evidence/preparation.json"));assert pre["snapshot_file_count"]==751 and pre["native_processes"]==0
  assert len(target_rows)==5
  published_rows=[]
  for name in ["accepted_new_module_cache.tar.gz","accepted_new_module_cache_manifest.json","verification.json"]:
   b=z.read(published+name);save(p/"published"/name,b);published_rows.append({"path":name,**ident(b),"git_blob":gitblob(b)})
  archive=z.read(published+"accepted_new_module_cache.tar.gz")
  assert ident(archive)=={"bytes":938319,"sha256":"99b2f8437540479c25ddde6470ac8606123f0a5c9d11aacbca7c63a13824a032"}
  assert gitblob(archive)=="e0218727d2cedf7ae508866b602f42292e9e3f5b"
  assert z.read(published+"verification.json")==raw
  manifest=json.loads(z.read(published+"accepted_new_module_cache_manifest.json"))
  assert manifest["source_commit"]==source and manifest["module_count"]==5 and manifest["audited_endpoint_count"]==7
  assert manifest["targets"]==result["targets"] and manifest["publish_to_main"] is False
  expected={r["path"]:r for r in manifest["archive_members"]};assert len(expected)==38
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
       or name==base+"ImportedExpandedAudit.lean" or name.startswith("_temp/r8-1110-preflight/")
       or name=="_temp/r8-runtime-hydration.json"):
    b=z.read(name);save(p/"original_receipts"/name,b);receipts.append({"archive_member":name,**ident(b)})
  full_types=re.findall(r"(?ms)^(example\b.*?)(?=^(?:example\b|#print axioms ))",audit.decode());assert len(full_types)==7
  type_evidence={"status":"ACTUAL_STRICT_IMPORTED_EXPANDED_TYPE_AUDIT_PASS","audit_source":ident(audit),
   "statements":[{"endpoint":ep,"full_expanded_example":stmt,"observed_axioms":observed[ep]} for ep,stmt in zip(eps,full_types)]}
  save(p/"endpoint_type_evidence.json",js(type_evidence))
  save(p/"new5_object_identities.json",js({"status":result["status"],"source_commit":source,"permanent_proof_commit":permanent,"modules":target_rows}))
  original_manifest={"schema":"incoming1110-accepted-original-artifact-member-manifest-v1",
    "artifact_id":17805937674,"run_id":51678274338,"job_id":159747129755,"source_commit":source,
    "original_zip":ident(original),"member_count":len(members),"archive_members":members}
  save(p/"original_zip_manifest.json",js(original_manifest))
  intake={"schema":"incoming1110-accepted-original-evidence-intake-v1","status":"EXACT_ORIGINAL_5_COMPILE_5_REPLAY_7_EXPANDED_ENDPOINT_AUDITS_VERIFIED",
    "artifact_id":17805937674,"run_id":51678274338,"job_id":159747129755,"source_commit":source,
    "permanent_proof_commit":permanent,"permanent_tree":"ca0fe60748e67b8910dbc4a064af313ebbb62f3f",
    "permanent_path":"reports/research/Direct196Incoming1110/cohorts/"+source,
    "original_zip":ident(original),"published_files":published_rows,"native_processes":11,
    "strict_compiles":5,"official_same_object_replays":5,"combined_expanded_audit_processes":1,
    "full_statement_audits":7,"accepted_endpoint_count":7,"old_compiles":0,"old_replays":0,
    "old_source_object_bindings_verified":78,"old_trace_snapshot_bindings_verified":75,
    "original_preparation_snapshots":751,"final_snapshots":766,"immutable_audit_source":ident(audit),
    "observed_axioms":observed,"stages":stages,"native_seconds_total":sum(s["seconds"] for s in stages),
    "source_object_cache":target_rows,"raw_receipts":receipts,
    "published_cache_all38_members_verified":True,"intake_native_processes":0,
    "reference_mutations":0,"mathematical_status":"Five new modules and seven endpoints are accepted for their stated scopes; P196 remains unresolved.",
    "dependency_credit":"78 original dependencies retain existing acceptance. No original dependency was recompiled or replayed.",
    "runtime_qualification":"The original runtime export is accepted; its unrelated original catalogue failure remains preserved."}
  save(p/"artifact_intake.json",js(intake))
  print(json.dumps({"status":intake["status"],"new_targets":5,"full_type_audits":7,"old_bindings":78,
    "stage_seconds":stages,"native_seconds_total":intake["native_seconds_total"],"permanent_commit":permanent,
    "published_files":published_rows,"intake_identity":ident(js(intake))},indent=2))
if __name__=="__main__":main()
