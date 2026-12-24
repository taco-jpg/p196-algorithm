#!/usr/bin/env python3
"""Prepare exact original82 dependency inputs; no compiler, checker or ref actions."""
import hashlib,importlib.util,io,json,sys,tarfile
from pathlib import Path,PurePosixPath
sys.dont_write_bytecode=True
def ident(b):return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest()}
def gitblob(b):return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def js(v):return (json.dumps(v,sort_keys=True,indent=2)+"\n").encode()
def put(p,b):
 p.parent.mkdir(parents=True,exist_ok=True)
 if p.exists():assert p.read_bytes()==b,"Owned destination already contains different bytes: "+str(p)
 else:p.write_bytes(b)
def main():
 root=Path(__file__).resolve().parent;cp=root.parent;old=cp/"standalone0110_staging";packet=root/"packet"
 prior=json.loads((old/"packet/control.json").read_text())
 original78_raw=(old/"packet/dependency_manifest.json").read_bytes()
 assert ident(original78_raw)["sha256"]=="260879a2223d2c1b62f05cfa728031c4fee7823fdb4fa9c35cbe58b92098505d"
 original78=json.loads(original78_raw);assert len(original78["module_bindings"])==78
 copied=[]
 for name in ["bundles/n152_original_dependency_bundle.tar.gz","bundles/actualprefix_original_dependency_bundle.tar.gz",
 "manifests/accepted32_archive_manifest.json","manifests/n152_bundle_manifest.json","manifests/actualprefix_bundle_manifest.json",
 "helpers/successor_gate.py","helpers/lean_source.py","helpers/consumer_runtime_hydrate.py"]:
  b=(old/"packet"/name).read_bytes();assert ident(b)=={k:prior["packet_files"][name][k] for k in ["bytes","sha256"]}
  put(packet/name,b);copied.append({"path":name,**ident(b),"git_blob":gitblob(b)})
 put(packet/"manifests/original78_dependency_manifest.json",original78_raw)
 spec=importlib.util.spec_from_file_location("original82_source_policy",packet/"helpers/lean_source.py")
 policy=importlib.util.module_from_spec(spec);spec.loader.exec_module(policy)
 accepted=old/"accepted_native_03/published"
 archive_raw=(accepted/"accepted_new_module_cache.tar.gz").read_bytes()
 assert ident(archive_raw)=={"bytes":533434,"sha256":"aea5416b431552dec8a5075c8f7d7005e3c60380e2f2710a66d75a8a5cfe133d"}
 assert gitblob(archive_raw)=="bb0bff1df95b554acf954a84ab94cfbdf3c7251c"
 manifest_raw=(accepted/"accepted_new_module_cache_manifest.json").read_bytes();manifest=json.loads(manifest_raw)
 assert ident(manifest_raw)=={"bytes":9362,"sha256":"b1b70f194a4e0156c6bc46643656e332dd6237dc7a8c11652748a850befc81ac"}
 result_raw=(accepted/"verification.json").read_bytes();result=json.loads(result_raw)
 assert ident(result_raw)=={"bytes":16388,"sha256":"81406319ea64bdbf329c9f1c848b3a06088a5b0aab6362c32d3910e4c5b6cdcf"}
 assert result["status"]=="FOUR_SOURCE_FIVE_ENDPOINT_STRICT_STANDALONE_PASS" and result["new_module_count"]==4 and result["new_endpoint_count"]==5 and result["native_processes"]==9
 source="23570d84b6093edc5b02efbd62f43db56752afcc";receipt="1d6a3bb6c60f647acb370be7ec09d8793e653788"
 assert result["source_commit"]==manifest["source_commit"]==source and result["run_id"]=="51676643061"
 assert result["old_compiles"]==result["old_replays"]==0
 assert result["toolchain"]==prior["toolchain"] and result["checker_commit"]==prior["checker_commit"] and result["runtime"]==prior["runtime"]
 for name,b in [("accepted_new_module_cache.tar.gz",archive_raw),("accepted_new_module_cache_manifest.json",manifest_raw),("verification.json",result_raw)]:
  put(packet/"bundles/original0110"/name,b)
 expected={r["path"]:r for r in manifest["archive_members"]};entries={}
 with tarfile.open(fileobj=io.BytesIO(archive_raw),mode="r:gz") as tar:
  for member in tar:
   path=PurePosixPath(member.name);assert member.isfile() and not path.is_absolute() and ".." not in path.parts
   b=tar.extractfile(member).read();assert ident(b)=={k:expected[member.name][k] for k in ["bytes","sha256"]};entries[member.name]=b
 assert len(entries)==32 and set(entries)==set(expected)
 assert entries["evidence/result.json"]==result_raw
 audit=entries["ImportedExpandedAudit.lean"]
 assert ident(audit)=={"bytes":3757,"sha256":"b9bff92a80c66d3a8cc61e1ef1bd661552ad12751acd2e769023442f9ae0dacf"}
 controller=json.loads(entries["evidence/control.json"]);new_bindings=[]
 for target,accepted_row in zip(controller["targets"],result["targets"]):
  module=target["module"];rel=module.replace(".","/");src=entries["sources/"+rel+".lean"];obj=entries["lib/"+rel+".olean"]
  assert ident(src)=={k:target[k] for k in ["bytes","sha256"]} and ident(src)["sha256"]==accepted_row["source_sha256"]
  assert ident(obj)=={"bytes":accepted_row["object_bytes"],"sha256":accepted_row["object_sha256"]}
  compile_path="targets/"+module+"/evidence/compile.json";replay_path="targets/"+module+"/evidence/replay.json"
  comp=json.loads(entries[compile_path]);replay=json.loads(entries[replay_path])
  assert comp["status"]==replay["status"]=="PASS" and comp["exit_code"]==replay["exit_code"]==0
  assert comp["source_sha256"]==replay["source_sha256"]==ident(src)["sha256"]
  assert comp["object_sha256"]==replay["input_object_sha256"]==replay["object_sha256"]==ident(obj)["sha256"]
  assert comp["command"][1:3]==["-DwarningAsError=true","-j1"] and replay["command"][-2:]==["-v",module]
  assert ident(entries[replay_path[:-4]+"log"])["sha256"]==replay["log_sha256"]
  imports=policy.imports(src.decode());assert imports==target["imports"]
  row={"module":module,"origin":"original0110_accepted_strict_standalone",
   "status":"original_strict_compile_official_same_object_replay_expanded_audit_bound",
   "credit":"Original accepted0110 proof credit retained; no new dependency compilation or replay",
   "source_path":"accepted_imports/original0110/sources/"+rel+".lean","source_sha256":ident(src)["sha256"],
   "source_bytes":len(src),"source_git_blob":gitblob(src),
   "object_path":"accepted_imports/original0110/lib/"+rel+".olean","object_sha256":ident(obj)["sha256"],"object_bytes":len(obj),
   "trace_path":None,"trace_sha256":None,"trace_bytes":None,"trace_present":False,
   "original_official_accepted_key":None,"computed_original_object_trace_key":None,
   "all_imports":imports,"imports":[x for x in imports if x.startswith("P196.")],"external_imports":[x for x in imports if not x.startswith("P196.")],
   "original_source_commit":source,"original_proof_commit":receipt,"original_run":51676643061,"original_job":159741703312,
   "original_actions_artifact":17804323178,"original_cache_git_blob":"bb0bff1df95b554acf954a84ab94cfbdf3c7251c",
   "original_compile_receipt_path":"accepted_imports/original0110/"+compile_path,"original_compile_receipt_sha256":ident(entries[compile_path])["sha256"],
   "original_official_replay_receipt_path":"accepted_imports/original0110/"+replay_path,"original_official_replay_receipt_sha256":ident(entries[replay_path])["sha256"],
   "original_expanded_audit_source_path":"accepted_imports/original0110/ImportedExpandedAudit.lean","original_expanded_audit_source_sha256":ident(audit)["sha256"],
   "original_imported_audit_receipt_path":"accepted_imports/original0110/cohort_audit/evidence/audit.json",
   "original_imported_audit_receipt_sha256":ident(entries["cohort_audit/evidence/audit.json"])["sha256"],
   "original_imported_audit_log_sha256":ident(entries["cohort_audit/evidence/audit.log"])["sha256"],
   "endpoints":accepted_row["endpoints"],"observed_axioms":{ep:result["axioms"][ep] for ep in accepted_row["endpoints"]},
   "legacy_compile_warning_as_error_claim":True}
  new_bindings.append(row)
  put(root/"accepted_original0110"/("sources/"+rel+".lean"),src)
  put(root/"accepted_original0110"/("lib/"+rel+".olean"),obj)
 for name,b in entries.items():
  if not name.startswith("sources/") and not name.startswith("lib/"):put(root/"accepted_original0110"/name,b)
 assert len(new_bindings)==4
 old_names={r["module"] for r in original78["module_bindings"]}
 assert not old_names&{r["module"] for r in new_bindings}
 bindings=sorted(original78["module_bindings"]+new_bindings,key=lambda r:r["module"])
 names={r["module"] for r in bindings};assert len(names)==len(bindings)==82
 for row in bindings:assert all(m in names for m in row["imports"]),row["module"]
 assert [r for r in bindings if r["module"] in old_names]==original78["module_bindings"]
 archives=json.loads((old/"original_archives.json").read_text())
 assert archives==prior["original_archives"]
 archives.append({"kind":"accepted_original0110","archive_path":"bundles/original0110/accepted_new_module_cache.tar.gz",
   "manifest_path":"bundles/original0110/accepted_new_module_cache_manifest.json","destination":"accepted_imports/original0110",
   "pin":{**ident(archive_raw),"git_blob":gitblob(archive_raw)},
   "original_receipt_commit":receipt,"original_source_commit":source,"original_run":51676643061,
   "remote_path":"reports/research/Direct196Original0110/cohorts/"+source+"/accepted_new_module_cache.tar.gz"})
 put(root/"original_archives.json",js(archives))
 dm={"schema":"p196-original82-accepted-dependency-pool-v1","status":"EXACT_EXISTING78_PLUS_ACCEPTED_ORIGINAL0110_FOUR_NO_NEW_NATIVE_WORK",
  "module_count":82,"module_bindings":bindings,"original_module_count":82,
  "original78_manifest":{"path":"manifests/original78_dependency_manifest.json",**ident(original78_raw)},
  "original32_root_acceptances":32,"original32_source_bound_compiled_dependencies":42,
  "original73_officially_replayed_dependencies":3,"original_full92_accepted_ActualPrefix":1,
  "original0110_strict_standalone_dependencies":4,
  "object_search_roots":original78["object_search_roots"]+["accepted_imports/original0110/lib"],
  "pre_and_post_native_source_object_snapshot_entries":164,"genuine_original_trace_pairs":75,"trace_free_original_standalone_modules":7,
  "all_archive_members_also_snapshotted":True,"old_compilations_allowed":False,"old_replays_allowed":False,
  "canonical_verifier_or_policy_changes":False,"native_execution_performed":False,
  "consumer_gate_scope":"Owned by root; no new module roster or native process count is asserted by this dependency pool.",
  "restoration":"Restore all four exact archives at their specified destinations, then materialize original objects into one shared module root. Do not concatenate separate P196 object roots.",
  "receipt_policy":"The new four entries retain original official replay and full imported-type audit receipts. No Lake trace or trace-derived acceptance key is synthesized."}
 put(packet/"dependency_manifest.json",js(dm))
 copied_archive_assets=[{"path":str(p.relative_to(packet)),**ident(p.read_bytes()),"git_blob":gitblob(p.read_bytes())}
   for p in sorted(packet.rglob("*")) if p.is_file()]
 report={"schema":"original82-dependency-preparation-intake-v1","status":"COMPLETE_EXACT_ORIGINAL82_POOL_NO_NATIVE_WORK",
  "module_count":82,"source_object_entries":164,"old78_bindings_verbatim":True,"added_existing_accepted_modules":4,
  "added_modules":new_bindings,"original_new4_archive":{"source_commit":source,"proof_commit":receipt,
   "run_id":51676643061,"job_id":159741703312,"actions_artifact":17804323178,
   "archive_path":"packet/bundles/original0110/accepted_new_module_cache.tar.gz",
   **ident(archive_raw),"git_blob":gitblob(archive_raw),"archive_members":len(entries)},
  "full_original_imported_audit":{"source":ident(audit),"five_expanded_endpoint_types_retained":True,
   "audit_log":ident(entries["cohort_audit/evidence/audit.log"]),"audit_receipt":ident(entries["cohort_audit/evidence/audit.json"])},
  "dependency_manifest":ident(js(dm)),"archive_count":4,"genuine_trace_pairs":75,"standalone_modules_without_trace":7,
  "old_native_compilations":0,"old_native_replays":0,"native_processes_this_preparation":0,
  "source_edits":0,"reference_mutations":0,"synthetic_traces_or_lake_metadata":0,
  "import_closure_complete":True,"existing_original_inputs_reused":copied,"packet_assets":copied_archive_assets,
  "qualification":"Existing accepted results are reused as dependencies. This preparation establishes no new theorem and fixes no future native-gate scope."}
 put(root/"original82_intake.json",js(report))
 print(json.dumps({"status":report["status"],"modules":82,"source_object_entries":164,
  "new_manifest":report["dependency_manifest"],"original_archive":report["original_new4_archive"],
  "packet_assets":len(copied_archive_assets),"intake":ident(js(report))},indent=2))
if __name__=="__main__":main()
