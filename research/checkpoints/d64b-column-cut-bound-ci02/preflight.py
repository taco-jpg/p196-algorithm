#!/usr/bin/env python3
"""Portable source/control/cache validation. This module never invokes Lean."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,platform,re,shutil,subprocess
CASE="d64b-column-cut-bound-ci02"
FIELDS=("bytes","sha256","git_blob")
def identity(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),"git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def exact(b,p):
 q=identity(b)
 assert all(q[k]==p[k] for k in FIELDS),("identity mismatch",q,p)
 return q
def put(path,obj):
 path.parent.mkdir(parents=True,exist_ok=True)
 with path.open("x",encoding="utf-8") as f:
  json.dump(obj,f,ensure_ascii=False,indent=2);f.write("\n");f.flush();os.fsync(f.fileno())
def safe(root,relative):
 r=Path(relative)
 assert not r.is_absolute() and ".." not in r.parts,relative
 p=(root/r).resolve();p.relative_to(root.resolve())
 return p
def resolve(value,selector):
 for key in selector:value=value[key]
 return value
def module_path(module,suffix):
 assert re.fullmatch(r"P196(?:\.[A-Za-z0-9_]+)+",module),module
 return module.replace(".","/")+suffix
def same_pin(a,b):
 return all(a[k]==b[k] for k in FIELDS)
def prepare(bundle,work,compiler,meta):
 bundle=bundle.resolve();work=work.resolve();compiler=compiler.resolve()
 assert not work.exists(),"work directory already exists"
 raw=(bundle/"ci_input.json").read_bytes();p=json.loads(raw)
 assert p["schema"]=="d64b-portable-reviewed-chain-ci-input-v1" and p["case_id"]==CASE
 assert platform.system()=="Linux" and platform.machine() in ("x86_64","AMD64")
 assert meta["event"]=="push" and meta["repository"]==p["repository"]
 assert meta["ref"]=="refs/heads/"+p["branch"] and meta["run_attempt"]=="1"
 assert re.fullmatch(r"[0-9a-f]{40}",meta["commit"])
 repo=bundle.parents[2]
 assert bundle==repo/p["archive_path"]
 actual=subprocess.run(["git","rev-parse","HEAD"],cwd=repo,env={"PATH":"/usr/bin:/bin"},stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True,timeout=10).stdout.decode().strip()
 assert actual==meta["commit"],"checkout commit mismatch"
 assert p["proposed_base"]=={"commit":"acae86e16dadcaac5c7ce9b20ff2f7480c2fc6de","tree":"54c42f0064b471c3f3803ef533b836df6c5c14be"}
 assert p["limits"]=={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"threads":1}
 assert p["allowed_axioms"]==["propext","Classical.choice","Quot.sound"]
 assert p["cache_count"]==74 and p["cache_pack_count"]==5
 assert p["fresh_modules"]==["P196.N228CycleLift.ColumnCut","P196.N228CycleLift.ColumnBound"]
 assert len(p["order"])==76 and len(set(p["order"]))==76
 assert p["order"][-2:]==p["fresh_modules"] and p["leaf"]==p["fresh_modules"][-1]
 assert p["dispatch_limits"]=={"driver_invocations":1,"compiler_calls":2,"dependency_rebuilds":0,"retries":0}
 assert p["reconstruction_modules"]==[] and p["new_math_modules"]==p["fresh_modules"]
 assert set(p["cached_objects"])==set(p["order"][:74])
 assert p["audit_count"]==6 and p["completion_marker_count"]==2 and p["original_Q_endpoint_count"]==5
 assert p["module_original_Q_counts"]=={p["fresh_modules"][0]:2,p["fresh_modules"][1]:3}
 assert p["original_Q_witness_count"]==0 and p["First228_witness"] is False and p["global_exclusion"] is False
 assert p["execution_authorized"] is False and p["canonical_acceptance"] is False
 assert p["workflow_limits"]["compiler_step_minutes"]==65 and p["workflow_limits"]["job_minutes"]==85 and p["workflow_limits"]["toolchain_step_minutes"]==12
 header=subprocess.run(["git","cat-file","-p","HEAD"],cwd=repo,env={"PATH":"/usr/bin:/bin"},stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True,timeout=10).stdout.decode().split("\n\n",1)[0]
 assert [line[7:] for line in header.splitlines() if line.startswith("parent ")]==[p["proposed_base"]["commit"]]
 assert (repo/"lean/lean-toolchain").read_text().strip()==p["toolchain"]=="leanprover/lean4:v4.19.0"
 exact(compiler.read_bytes(),p["compiler_executable"]);assert os.access(compiler,os.X_OK)
 for name,pin in p["controls"].items():exact(safe(bundle,name).read_bytes(),pin)
 assert safe(repo,p["workflow_path"]).read_bytes()==(bundle/"workflow.yml.txt").read_bytes()
 current_input=p
 prior_raw=(bundle/"history/column3/ci_input.json").read_bytes();exact(prior_raw,p["runtime_template_authority"]["input"]);prior_input=json.loads(prior_raw)
 p=prior_input
 authority=p["parent_actual_authority"];docs={}
 for field,name in (("actual","actual_binding.json"),("outcome","actual_outcome.json"),("retention","actual_retention.json"),("append","cache_append.json"),("selected_after","selected_cache_after.json"),("global_after","global_snapshot_after.json")):
  b=safe(bundle,"history/parent/"+name).read_bytes();exact(b,authority[field]);docs[field]=json.loads(b)
 a=docs["actual"];out=docs["outcome"];ret=docs["retention"];app=docs["append"];origin=docs["selected_after"];global_cache=docs["global_after"]
 assert a["status"]=="PASS" and a["checks_passed"]==710 and a["checks_failed"]==[]
 assert a["candidate"]==out["candidate"]==p["proposed_base"]["commit"]==authority["candidate"]
 assert authority["tree"]==p["proposed_base"]["tree"]
 assert a["run_id"]==out["run_id"]==authority["run_id"]==52283157702 and a["job_id"]==out["job_id"]==authority["job_id"]==161688113627
 assert same_pin(out["actual_comparison"],authority["actual"]) and same_pin(ret["actual"],authority["actual"]) and same_pin(ret["outcome"],authority["outcome"])
 assert out["original_consumed"] is True and ret["original_consumed"] is True and authority["original_consumed_once"] is True
 assert same_pin(out["original"],ret["original"]) and same_pin(out["original"],authority["original"])
 assert out["original_endpoint_requests"]==ret["original_requests"]==1
 assert out["status"]=="PARTIAL_KERNEL_SUCCESS_REPAIR_REQUIRED" and out["actual_compiler_invocations"]==2
 assert out["accepted"]==a["accepted"] and len(out["accepted"])==1
 assert out["failed"]==a["failed"] and len(out["failed"])==1 and len(out["unattempted"])==13
 assert out["unattempted"]==a["unattempted"] and ret["failed_or_unattempted_objects_added"] is False
 assert out["accepted"][0]["module"]=="P196.N228ClosingPrefix85.Phase55NoFourHead"
 assert out["failed"][0]["module"]=="P196.N228ClosingPrefix85.Phase55TwoCoefficientBoundary"
 assert all(x["module"] not in p["order"] for x in out["accepted"]+out["failed"])
 assert all(m not in p["order"] for m in out["unattempted"])
 assert app["status"]=="PASS" and app["checks_passed"]==231 and app["checks_failed"]==[]
 assert same_pin(app["actual"],authority["actual"]) and same_pin(app["selected"],authority["selected_after"]) and same_pin(app["main"],authority["global_after"])
 assert app["comparison_invocations"]==1 and app["compiler_invocations"]==app["original_requests"]==app["opaque_reads"]==0
 assert origin["selected_object_count"]==len(origin["objects"])==129 and origin["pack_count"]==len(origin["packs"])==65
 assert global_cache["selected_object_count"]==len(global_cache["objects"])==143 and global_cache["pack_count"]==len(global_cache["packs"])==87
 assert p["global_retained_cache"]=={"objects":143,"packs":87,"cache_index":authority["global_after"]}
 assert p["global_later_appends_must_not_be_regressed"] is True
 template=json.loads((bundle/"history/runtime_template/independent_runtime_review.json").read_bytes())
 assert template["independent_runtime_review_passed"] is True and template["checks_passed"]==3892 and template["checks_failed"]==[]
 assert same_pin(template["FINAL"],p["runtime_template_authority"]["FINAL"]) and same_pin(template["input"],p["runtime_template_authority"]["input"])
 assert template["case_id"]=="d64b-universal-predecessor-batch14-ci04"
 historical_authority=authority;historical_origin=origin;historical_global_cache=global_cache
 p=current_input;authority=p["parent_actual_authority"];current_authority=authority
 prior_peer_raw=(bundle/"history/column3/independent_runtime_review.json").read_bytes();exact(prior_peer_raw,p["runtime_template_authority"]["peer"]);prior_peer=json.loads(prior_peer_raw)
 assert prior_peer["independent_runtime_review_passed"] is True and prior_peer["checks_passed"]==2604 and prior_peer["checks_failed"]==[]
 assert same_pin(prior_peer["FINAL"],p["runtime_template_authority"]["FINAL"]) and same_pin(prior_peer["input"],identity(prior_raw))
 assert prior_peer["case_id"]=="d64b-column-cut-bound-ci01"
 prior_projection_raw=(bundle/"history/column3/cache_pack_index.json").read_bytes();exact(prior_projection_raw,prior_input["controls"]["cache_pack_index.json"]);prior_projection=json.loads(prior_projection_raw)
 current_docs={}
 for field,name in (("actual","actual_binding.json"),("outcome","actual_outcome.json"),("retention","actual_retention.json"),("append","cache_append.json"),("manifest","manifest.json")):
  b=safe(bundle,"history/column3/"+name).read_bytes();exact(b,authority[field]);current_docs[field]=json.loads(b)
 a=current_docs["actual"];out=current_docs["outcome"];ret=current_docs["retention"];app=current_docs["append"];manifest=current_docs["manifest"]
 assert a["status"]=="PASS" and a["checks_passed"]==423 and a["checks_failed"]==[]
 assert a["candidate"]==out["candidate"]==p["proposed_base"]["commit"]==authority["candidate"]
 assert out["tree"]==p["proposed_base"]["tree"]==authority["tree"]
 assert a["run_id"]==out["run_id"]==authority["run_id"]==52303869439 and a["job_id"]==out["job_id"]==authority["job_id"]==161757202506
 assert same_pin(out["actual_comparison"],authority["actual"]) and same_pin(ret["actual_comparison"],authority["actual"]) and same_pin(ret["outcome"],authority["outcome"])
 assert out["original_consumed"] is True and authority["original_consumed_once"] is True
 assert same_pin(out["original"],ret["original"]) and same_pin(out["original"],authority["original"])
 assert out["original_endpoint_requests"]==ret["original_endpoint_requests"]==1 and out["original_replays_authorized"] is False and ret["original_replays_authorized"] is False
 assert out["status"]=="ACCEPTED_NORMALIZATION_CUT_PREFIX_COLUMN_CUT_FAILED" and out["actual_compiler_invocations"]==2 and out["cached_dependencies"]==73
 assert out["accepted"]==a["accepted"]==ret["accepted"] and len(out["accepted"])==1
 assert out["failed"]==a["failed"]==ret["failed"] and len(out["failed"])==1
 assert out["unattempted"]==a["unattempted"]==ret["unattempted"]==["P196.N228CycleLift.ColumnBound"]
 norm="P196.N152CarrySeparation.NormalizationCut";cut="P196.N228CycleLift.ColumnCut"
 assert out["accepted"][0]["module"]==norm and out["failed"][0]["module"]==cut and out["failed"][0]["returncode"]==1
 assert same_pin(out["accepted"][0]["source"],p["sources"][norm]["pin"]) and same_pin(out["accepted"][0]["object"],p["cached_objects"][norm])
 assert same_pin(out["failed"][0]["source"],prior_input["sources"][cut]["pin"]) and not same_pin(out["failed"][0]["source"],p["sources"][cut]["pin"])
 assert out["accepted_source_recompilation_authorized"] is False and norm not in p["fresh_modules"]
 assert out["qualified_audits"]==7 and out["completion_markers"]==1 and out["original_Q_endpoints"]==0
 failed_log=(bundle/"history/column3/failed_column_cut.log").read_bytes();exact(failed_log,out["failed"][0]["log"]);assert same_pin(ret["failed_log"],out["failed"][0]["log"])
 assert manifest["full_compiler_logs"]["records/run/075_P196.N228CycleLift.ColumnCut.log"].encode()==failed_log
 assert app["status"]=="PASS" and app["checks_passed"]==34 and app["checks_failed"]==[]
 assert same_pin(app["actual"],authority["actual"]) and same_pin(app["selected"],authority["selected_after"]) and same_pin(app["main"],authority["global_after"])
 assert app["comparison_invocations"]==1 and app["compiler_invocations"]==app["original_requests"]==app["opaque_reads"]==0
 assert app["accepted_object"]==authority["accepted_row"] and app["opaque_container"]==authority["physical_container"]
 assert same_pin(app["accepted_object"]["source"],out["accepted"][0]["source"]) and same_pin(app["accepted_object"]["object"],out["accepted"][0]["object"])
 assert same_pin(app["opaque_container"]["pin"],ret["opaque_container"]) and ret["opaque_container_fetched"] is False and ret["envelope_fetched"] is False
 assert p["global_retained_cache"]=={"objects":145,"packs":89,"cache_index":authority["global_after"]}
 native_raw=(bundle/"history/native9/cache_index.json").read_bytes();exact(native_raw,p["native_global_retained_cache"]["cache_index"]);native=json.loads(native_raw)
 assert native["selected_object_count"]==9 and native["pack_count"]==9 and len(native["objects"])==9 and len(native["packs"])==9
 assert p["native_global_retained_cache"]["separate_from_main"] is True and p["global_later_appends_must_not_be_regressed"] is True
 stage_raw=(bundle/"source_stage.json").read_bytes();exact(stage_raw,p["source_stage"]);stage=json.loads(stage_raw)
 assert stage["case_id"]==CASE and stage["order"]==p["order"] and stage["fresh_modules"]==p["fresh_modules"]
 assert stage["counts"]=={"source_count":76,"accepted_dependencies":74,"new_uncompiled":2,"cache_count":74,"pack_count":5,"cache_only":0,"audits":6,"markers":2,"conditional_original_Q":5,"witnesses":0}
 assert stage["required_parent_modules"]==p["order"][:74] and stage["cache_only_modules"]==[]
 assert stage["source_peer_pending"] is False and p["source_peer_pending"] is False
 assert stage["source_edits"]==0 and stage["witnesses"]==0 and stage["conditional_only"] is True
 assert stage["new_sources"]==p["new_sources"] and stage["audits"]==p["module_audits"] and stage["markers"]==p["module_markers"]
 assert sum(len(v) for v in p["module_audits"].values())==6 and sum(len(v) for v in p["module_markers"].values())==2
 assert sum(len(v) for v in stage["original_Q"].values())==5
 assert p["module_marker_forms"]==stage["marker_forms"]
 contract=json.loads((bundle/"root_release_contract.json").read_bytes())
 assert contract["case_id"]==CASE and contract["branch"]==p["branch"]
 assert contract["sole_parent"]==contract["parent_commit"]==p["proposed_base"]["commit"] and contract["parent_tree"]==p["proposed_base"]["tree"]
 assert contract["accepted_source_recompiles"]==0 and contract["author_execution_authorized"] is False
 assert contract["selected_scope"]=={"sources":76,"cached":74,"packs":5,"fresh":2,"audits":6,"markers":2,"conditional_original_Q":5,"witnesses":0}
 catalog_raw=(bundle/"workflow_catalog.json").read_bytes();exact(catalog_raw,p["inherited_workflow_catalog"]);catalog=json.loads(catalog_raw)
 assert isinstance(catalog,dict) and len(catalog)==p["inherited_workflow_count"]==157
 expected=json.loads((bundle/"root_expected_chain.json").read_bytes())
 assert expected["source_graph"]==76 and expected["cached_objects"]==74 and expected["cache_packs"]==5
 assert expected["order"]==p["order"] and expected["fresh_modules"]==p["fresh_modules"]
 assert expected["limits"]==p["limits"] and expected["workflow_limits"]==p["workflow_limits"] and expected["allowed_axioms"]==p["allowed_axioms"]
 assert same_pin(expected["compiler_identity"],p["compiler_executable"])
 assert expected["total_audits"]==6 and expected["original_Q_targets"]==5 and expected["original_Q_witness_count"]==0
 for m in p["order"]:
  assert same_pin(expected["sources"][m]["pin"],p["sources"][m]["pin"])
  assert expected["sources"][m]["path"]==p["sources"][m]["relative_path"] and expected["sources"][m]["imports"]==p["sources"][m]["imports"]
 for row in expected["cache"]:
  assert same_pin(row["source"],p["sources"][row["module"]]["pin"]) and same_pin(row["object"],p["cached_objects"][row["module"]])
 for m in p["fresh_modules"]:
  assert expected["module_audits"][m]["names"]==p["module_audits"][m] and expected["module_audits"][m]["markers"]==p["module_markers"][m]
 selected=json.loads((bundle/"selected_source_closure.json").read_bytes())
 assert p["selected_source_count"]==76 and p["selected_checked_parents"]==74 and p["cache_only_modules"]==[]
 assert selected["order"]==p["selected_modules"]==p["order"] and set(selected["sources"])==set(p["order"])
 assert selected["counts"]=={"sources":76,"accepted_dependencies":74,"locally_checked_dependencies":0,"new_uncompiled":2}
 for m in p["order"]:
  assert same_pin(selected["sources"][m]["pin"],p["sources"][m]["pin"]) and selected["sources"][m]["imports"]==p["sources"][m]["imports"]
 release_raw=(bundle/"root_ci_release.json").read_bytes();release=json.loads(release_raw)
 assert release["status"].startswith("PASS") and release["execution_authorized"] is True
 assert release["case_id"]==CASE and release["branch"]==p["branch"]
 assert same_pin(release["input"],identity(raw)) and same_pin(release["runner"],p["controls"]["runner.py"])
 assert release["fresh_modules"]==p["fresh_modules"] and release["new_sources"]==p["new_sources"]
 assert release["compiler_invocations"]==2 and release["retries"]==0 and release["limits"]==p["limits"]
 runtime_peer_raw=(bundle/"reviews/independent_runtime_review.json").read_bytes();exact(runtime_peer_raw,release["runtime_peer"]);runtime_peer=json.loads(runtime_peer_raw)
 assert runtime_peer["independent_runtime_review_passed"] is True and runtime_peer["checks_failed"]==[]
 assert runtime_peer["case_id"]==CASE and same_pin(runtime_peer["input"],identity(raw))
 assert len(p["source_review_contracts"])==2 and [c["module"] for c in p["source_review_contracts"]]==p["fresh_modules"]
 for c in p["source_review_contracts"]:
  peer_raw=safe(bundle,c["file"]).read_bytes();exact(peer_raw,c["pin"]);peer=json.loads(peer_raw)
  assert resolve(peer,c["pass_selector"]) is True and resolve(peer,c["failed_selector"])==c["expected_failed"]
  assert resolve(peer,c["checks_selector"])==c["source_review_checks_reused"] and c["source_review_replays"]==0
  assert same_pin(resolve(peer,c["source_selector"]),p["sources"][c["module"]]["pin"])
  packet_raw=safe(bundle,c["source_packet_file"]).read_bytes();exact(packet_raw,c["source_packet"]);packet=json.loads(packet_raw)
  assert same_pin(resolve(packet,c["packet_source_selector"]),p["sources"][c["module"]]["pin"])
  body=resolve(packet,c["packet_body_selector"]);exact(body.encode("utf-8"),p["sources"][c["module"]]["pin"])
 source_rows=json.loads((bundle/"sources.json").read_bytes())["sources"]
 assert set(source_rows)==set(p["order"])
 source_bytes={};positions={m:i for i,m in enumerate(p["order"])}
 for m in p["order"]:
  row=p["sources"][m];b=source_rows[m]["body"].encode()
  exact(b,row["pin"]);assert same_pin(source_rows[m]["pin"],row["pin"])
  assert row["relative_path"]==module_path(m,".lean")
  imports=[v for s in re.findall(r"^import ([^\n]+)$",b.decode(),re.M) for v in s.split()]
  assert imports==row["imports"],("imports",m)
  for dep in imports:
   if dep.startswith("P196."):assert dep in positions and positions[dep]<positions[m],("dependency order",m,dep)
   else:assert dep in ("Std","Init","Lean.Elab.Tactic.Omega"),("external import",dep)
  source_bytes[m]=b
 for c in p["source_review_contracts"]:
  packet=json.loads(safe(bundle,c["source_packet_file"]).read_bytes())
  assert resolve(packet,c["packet_body_selector"]).encode("utf-8")==source_bytes[c["module"]]
  text=source_bytes[c["module"]].decode("utf-8")
  assert re.findall(r"^#print axioms ([^\n]+)$",text,re.M)==p["module_audits"][c["module"]]
  assert re.findall(r"^#(?:check|eval)[^\n]+$",text,re.M)==p["module_marker_forms"][c["module"]]
 index=json.loads((bundle/"cache_pack_index.json").read_bytes())
 current_projection=index;current_input=p
 index=prior_projection;p=prior_input;authority=historical_authority;origin=historical_origin;global_cache=historical_global_cache
 assert index["schema"]=="d64b-column-cut-bound-accepted-cache-projection-v1"
 assert index["selected_object_count"]==len(index["objects"])==73 and index["pack_count"]==len(index["packs"])==4
 assert same_pin(index["source_index"],authority["selected_after"])
 assert index["source_index_object_count"]==129 and index["source_index_pack_count"]==65
 assert index["projection_modules"]==[r["module"] for r in index["objects"]]==p["order"][:73]
 assert len({r["module"] for r in index["objects"]})==73 and len({r["id"] for r in index["packs"]})==4
 origin_rows={r["module"]:r for r in origin["objects"]};origin_packs={r["id"]:r for r in origin["packs"]}
 global_rows={r["module"]:r for r in global_cache["objects"]};global_packs={r["id"]:r for r in global_cache["packs"]}
 assert index["objects"]==[origin_rows[m] for m in index["projection_modules"]]
 assert all(r==global_rows[r["module"]] for r in index["objects"])
 assert index["packs"]==[origin_packs[n] for n in [1,2,3,4]]
 assert all(r==global_packs[r["id"]] for r in index["packs"])
 assert index["all_primary_pack_ids"]==index["all_physical_pack_ids"]==[1,2,3,4]
 assert index["cache_only_modules"]==[] and all(r["source_kind"]=="accepted_dependency" for r in index["objects"])
 assert all(p["sources"][r["module"]]["kind"]=="accepted_dependency" for r in index["objects"])
 assert p["required_parent_pack_layout"]=={"primary_ids":[1,2,3,4],"physical_ids":[1,2,3,4],"all_retained_pack_ids":[1,2,3,4]}
 index=current_projection;p=current_input;authority=current_authority
 assert index["schema"]=="d64b-column-cut-bound-accepted-cache-projection-v1"
 assert index["selected_object_count"]==len(index["objects"])==74 and index["pack_count"]==len(index["packs"])==5
 assert same_pin(index["source_index"],authority["selected_after"]) and index["source_index_object_count"]==131 and index["source_index_pack_count"]==67
 assert same_pin(index["current_global_snapshot"],authority["global_after"]) and same_pin(index["source_index_root_append_result"],authority["append"])
 assert index["objects"]==prior_projection["objects"]+[app["accepted_object"]]
 assert index["packs"]==prior_projection["packs"]+[app["opaque_container"]]
 assert index["projection_modules"]==[r["module"] for r in index["objects"]]==p["order"][:74]
 assert len({r["module"] for r in index["objects"]})==74 and len({r["id"] for r in index["packs"]})==5
 assert index["all_primary_pack_ids"]==index["all_physical_pack_ids"]==[1,2,3,4,89]
 assert index["cache_only_modules"]==[] and index["objects"][-1]["source_kind"]=="checked_column3_ci01_dependency"
 assert all(r["source_kind"]=="accepted_dependency" for r in index["objects"][:-1])
 assert all(p["sources"][r["module"]]["kind"]==r["source_kind"] for r in index["objects"])
 assert p["required_parent_pack_layout"]=={"primary_ids":[1,2,3,4,89],"physical_ids":[1,2,3,4,89],"all_retained_pack_ids":[1,2,3,4,89]}
 evidence=p["evidence_limits"]
 control_count=len(set(p["controls"])|{"ci_input.json","root_ci_release.json","reviews/independent_runtime_review.json","migration_delta.json","README.md"})
 assert evidence["control_files"]==control_count and evidence["cached_reuse_records"]==74
 assert evidence["fresh_records_per_module"]==4 and evidence["fresh_modules"]==2 and evidence["run_fixed_records"]==2
 assert evidence["ordinary_outer_records"]==3 and evidence["outer_fixed_records"]==4 and evidence["ordinary_evidence_records"]==2 and evidence["evidence_fixed_records"]==3
 assert evidence["min_object_parts"]==2 and evidence["min_total_files"]==control_count+91
 assert evidence["max_object_parts_when_completed"]==67108864//2000000+2==35
 assert evidence["max_completed_before_publisher"]==control_count+126 and evidence["max_completed_after_publisher"]==control_count+128
 assert evidence["max_completed_after_publisher"]<=evidence["new_file_limit"]==600
 assert evidence["total_byte_cap"]==536870912 and evidence["individual_byte_cap"]==134217728 and evidence["blob_create_cap"]==160 and evidence["inline_envelope_byte_cap"]==67108864
 pack_data={};pack_observations=[]
 for row in index["packs"]:
  b=safe(bundle,row["file"]).read_bytes();q=exact(b,row["pin"])
  pack_data[row["id"]]=json.loads(b);pack_observations.append({"id":row["id"],"file":row["file"],"pin":q})
 for row in index["objects"]:
  m=row["module"]
  assert same_pin(row["source"],p["sources"][m]["pin"]) and same_pin(row["object"],p["cached_objects"][m])
  entry=resolve(pack_data[row["pack_id"]],row["selector"])
  if row["entry_has_module"]:assert entry["module"]==m
  else:assert row["selector"][-1]==m
  assert same_pin(entry[row["object_pin_field"]],row["object"])
  if "source" in entry:assert same_pin(entry["source"],row["source"])
  assert entry["encoding"]==row["encoding"] in ("gzip-mtime0-base64","gzip+base64","gzip-base64")
  if "data_parts" in row:
   assert len(row["data_parts"])==entry["parts"]
   for number,part in enumerate(row["data_parts"],1):
    item=resolve(pack_data[part["pack_id"]],part["selector"])
    assert item["module"]==m and item["part"]==number and item["parts"]==len(row["data_parts"])
    assert same_pin(item["source"],row["source"]) and same_pin(item["object"],row["object"])
    assert same_pin(item["compressed"],row["compressed_pin"]) and item["encoding"]==row["encoding"]
    assert item["Lean_returncode"]==0 and item["audit_passed"] is True
 assert shutil.disk_usage(work.parent).free>1000000000
 work.mkdir();(work/"sources").mkdir();(work/"restored_cache").mkdir()
 for m,b in source_bytes.items():
  out=safe(work/"sources",p["sources"][m]["relative_path"]);out.parent.mkdir(parents=True,exist_ok=True)
  with out.open("xb") as f:f.write(b);f.flush();os.fsync(f.fileno())
 cache={}
 with (work/"cache_restoration.jsonl").open("x",encoding="utf-8") as log:
  for row in index["objects"]:
   entry=resolve(pack_data[row["pack_id"]],row["selector"])
   encoded=("".join(resolve(pack_data[x["pack_id"]],x["selector"])[x["data_field"]] for x in row["data_parts"]) if "data_parts" in row else entry[row["data_field"]])
   compressed=base64.b64decode(encoded,validate=True)
   if row["compressed_pin"] is not None:exact(compressed,row["compressed_pin"])
   with gzip.GzipFile(fileobj=io.BytesIO(compressed),mode="rb") as g:
    b=g.read(row["object"]["bytes"]+1)
    assert len(b)==row["object"]["bytes"] and g.read(1)==b"",("decompressed length",row["module"])
   q=exact(b,row["object"]);path=safe(work/"restored_cache",module_path(row["module"],".olean"));path.parent.mkdir(parents=True,exist_ok=True)
   with path.open("xb") as f:f.write(b);f.flush();os.fsync(f.fileno())
   cache[row["module"]]={"path":str(path),"pin":q}
   log.write(json.dumps({"module":row["module"],"source":row["source"],"object":q,"pack_id":row["pack_id"],"selector":row["selector"],"compiler_invocations":0})+"\n");log.flush();os.fsync(log.fileno())
 put(work/"preflight.json",{"status":"PASS_PORTABLE_SOURCE_AND_CACHE_CONTEXT","case_id":CASE,"ci":meta,"input":identity(raw),"root_release":identity(release_raw),"compiler_executable":identity(compiler.read_bytes()),"source_count":len(p["order"]),"cache_count":p["cache_count"],"fresh_modules":p["fresh_modules"],"packs":pack_observations,"limits":p["limits"],"compiler_invocations":0,"dependency_rebuilds":0,"planned_known_success_cache_reconstructions":0,"original_operations":0})
 return p,cache,work/"sources",work/"build",work/"run"
