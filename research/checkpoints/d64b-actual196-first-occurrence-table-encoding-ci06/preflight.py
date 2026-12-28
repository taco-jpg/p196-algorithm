#!/usr/bin/env python3
"""Portable source/control/cache validation. This module never invokes Lean."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,platform,re,shutil,subprocess
CASE="d64b-actual196-first-occurrence-table-encoding-ci06"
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
def identity_file(path):
 size=path.stat().st_size;sha=hashlib.sha256();git=hashlib.sha1(b"blob "+str(size).encode()+b"\0");seen=0
 with path.open("rb") as f:
  for chunk in iter(lambda:f.read(1048576),b""):sha.update(chunk);git.update(chunk);seen+=len(chunk)
 assert seen==size
 return {"bytes":size,"sha256":sha.hexdigest(),"git_blob":git.hexdigest()}
def prepare(bundle,work,compiler,meta):
 bundle=bundle.resolve();work=work.resolve();compiler=compiler.resolve()
 assert not work.exists(),"work directory already exists"
 raw=(bundle/"ci_input.json").read_bytes();p=json.loads(raw)
 assert p["schema"]=="d64b-first-occurrence-table-encoding-reviewed-lean-input-v1" and p["case_id"]==CASE
 assert platform.system()=="Linux" and platform.machine() in ("x86_64","AMD64")
 assert meta["event"]=="push" and meta["repository"]==p["repository"]=="taco-jpg/p196-algorithm"
 assert meta["ref"]=="refs/heads/"+p["branch"] and p["branch"]=="research/"+CASE
 assert meta["run_attempt"]=="1" and re.fullmatch(r"[0-9a-f]{40}",meta["commit"])
 repo=bundle.parents[2]
 assert bundle==repo/p["archive_path"] and p["archive_path"]=="research/checkpoints/"+CASE
 def git_read(*args):
  return subprocess.run(["git",*args],cwd=repo,env={"PATH":"/usr/bin:/bin"},stdin=subprocess.DEVNULL,stdout=subprocess.PIPE,stderr=subprocess.PIPE,check=True,timeout=10).stdout.decode()
 assert git_read("rev-parse","HEAD").strip()==meta["commit"],"checkout commit mismatch"
 header=git_read("cat-file","-p","HEAD").split("\n\n",1)[0]
 parents=[line[7:] for line in header.splitlines() if line.startswith("parent ")]
 assert parents==[p["proposed_base"]["commit"]],"sole expected parent"
 assert p["limits"]=={"memory_bytes":8589934592,"cpu_seconds":1200,"wall_seconds":1200,"threads":1}
 assert p["allowed_axioms"]==["propext","Classical.choice","Quot.sound"]
 assert p["workflow_limits"]["compile_step_minutes"]==105 and p["workflow_limits"]["job_minutes"]==125 and p["workflow_limits"]["toolchain_step_minutes"]==12
 parent_module="P196.FoldedDFAMonitor.Actual196StateRenaming"
 catalog_module="P196.FoldedDFAMonitor.Actual196CatalogRootSymmetry"
 root_module="P196.FoldedDFAMonitor.Actual196RootFirstOccurrence"
 first_catalog_module="P196.FoldedDFAMonitor.Actual196CatalogFirstOccurrence"
 rowmajor_module="P196.FoldedDFAMonitor.Actual196TableFirstOccurrence"
 predecessor_module="P196.FoldedDFAMonitor.Actual196TablePredecessorClauses"
 module="P196.FoldedDFAMonitor.Actual196TablePredecessorEncoding"
 checked=[parent_module,catalog_module,root_module,first_catalog_module,rowmajor_module]
 fresh=[predecessor_module,module]
 assert p["order"]==checked+fresh and p["fresh_modules"]==fresh and p["leaf"]==module
 assert p["cache_count"]==p["cache_pack_count"]==5 and set(p["cached_objects"])==set(checked)
 assert set(p["cache_authority"])==set(checked)
 assert p["dispatch_limits"]=={"driver_invocations":1,"compiler_calls":2,"dependency_rebuilds":0,"retries":0}
 assert p["reconstruction_modules"]==[] and p["new_math_modules"]==fresh
 assert p["solver_calls"]==p["original_Q_endpoint_count"]==0 and p["module_original_Q_counts"]=={name:0 for name in fresh}
 assert p["selected_source_count"]==7 and p["selected_checked_parents"]==5 and p["selected_modules"]==p["order"]
 assert p["cache_only_modules"]==[] and p["source_peer_pending"] is False
 assert p["toolchain"]=="leanprover/lean4:v4.19.0"
 tcroot=(work.parent/(CASE+"-toolchain")).resolve()
 assert compiler==tcroot/"lean-4.19.0-linux/bin/lean"
 archive=tcroot/"lean.tar.zst";observed_archive=identity_file(archive)
 assert observed_archive["bytes"]==p["toolchain_archive"]["bytes"]==343842845
 assert observed_archive["sha256"]==p["toolchain_archive"]["sha256"]=="6fe3ce97a58f44e2b3567d455b994eacec5bfe9ae7774f2a573444480ba813fe"
 exact(compiler.read_bytes(),p["compiler_executable"]);assert os.access(compiler,os.X_OK)
 assert p["compiler_executable"]=={"git_blob":"1d71eb1937c09bbb698499dfa83dc5cdd5900c7d","sha256":"92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023","bytes":8880}
 assert (tcroot/"lean-4.19.0-linux/lib/lean/Std.olean").is_file(),"Std supplied by the verified release archive"
 for name,pin in p["controls"].items():exact(safe(bundle,name).read_bytes(),pin)
 assert safe(repo,p["workflow_path"]).read_bytes()==(bundle/"workflow.yml.txt").read_bytes()
 assert p["workflow_path"]==".github/workflows/"+CASE+".yml"
 expected=json.loads((bundle/"root_expected_chain.json").read_bytes())
 assert expected["source_graph"]==7 and expected["cached_objects"]==5 and len(expected["cache"])==5
 assert expected["order"]==p["order"] and expected["fresh_modules"]==p["fresh_modules"]
 assert expected["limits"]==p["limits"] and expected["allowed_axioms"]==p["allowed_axioms"]
 assert same_pin(expected["compiler_identity"],p["compiler_executable"])
 assert expected["toolchain_archive"]==p["toolchain_archive"]
 assert expected["total_audits"]==p["audit_count"]==18 and expected["original_Q_targets"]==0
 assert expected["completion_marker_count"]==p["completion_marker_count"]==2
 row=p["sources"][module];parent_row=p["sources"][parent_module];catalog_row=p["sources"][catalog_module]
 assert set(p["sources"])=={*checked,*fresh}
 assert all(p["sources"][name]["kind"]=="new_uncompiled" for name in fresh)
 assert all(p["sources"][name]["kind"]=="checked_dependency" for name in checked)
 assert row["imports"]==[predecessor_module]
 assert p["sources"][predecessor_module]["imports"]==[rowmajor_module,catalog_module]
 assert p["sources"][rowmajor_module]["imports"]==[root_module]
 assert p["sources"][first_catalog_module]["imports"]==[root_module,catalog_module]
 assert p["sources"][root_module]["imports"]==[parent_module]
 assert parent_row["kind"]=="checked_dependency" and parent_row["imports"]==["Std"]
 assert catalog_row["kind"]=="checked_dependency" and catalog_row["imports"]==[parent_module]
 for name,srow in p["sources"].items():
  assert srow["relative_path"]==module_path(name,".lean")
  assert same_pin(expected["sources"][name]["pin"],srow["pin"])
  assert expected["sources"][name]["path"]==srow["relative_path"] and expected["sources"][name]["imports"]==srow["imports"]
 assert same_pin(p["source"],row["pin"]) and p["source_sha256"]==row["pin"]["sha256"]
 assert p["new_sources"]=={name:p["sources"][name]["pin"] for name in fresh}
 assert set(p["module_audits"])==set(p["module_markers"])==set(expected["module_audits"])==set(fresh)
 for name in fresh:
  assert expected["module_audits"][name]["names"]==p["module_audits"][name]
  assert expected["module_audits"][name]["markers"]==p["module_markers"][name]
 index=json.loads((bundle/"cache_pack_index.json").read_bytes())
 assert index["schema"]=="d64b-five-checked-project-cache-index-v1"
 assert index["pack_count"]==index["selected_object_count"]==5 and len(index["packs"])==len(index["objects"])==5
 selected=json.loads((bundle/"source_closure.json").read_bytes())
 assert selected["order"]==p["order"] and selected["counts"]=={"sources":7,"checked_project_dependencies":5,"new_uncompiled":2}
 for name,srow in p["sources"].items():
  assert same_pin(selected["sources"][name]["pin"],srow["pin"]) and selected["sources"][name]["imports"]==srow["imports"]
 source_rows=json.loads((bundle/"sources.json").read_bytes())["sources"]
 assert set(source_rows)=={*checked,*fresh};source_bytes={}
 for name in p["order"]:
  srow=p["sources"][name];b=source_rows[name]["body"].encode()
  exact(b,srow["pin"]);assert same_pin(source_rows[name]["pin"],srow["pin"])
  imports=[v for line in re.findall(r"^import ([^\n]+)$",b.decode(),re.M) for v in line.split()]
  assert imports==srow["imports"];source_bytes[name]=b
 peer_pins={}
 assert set(p["source_review_contracts"])==set(p["source_packets"])==set(fresh)
 prefixes={root_module:"Actual196StateRenaming.RootFirstOccurrence.",first_catalog_module:"Actual196StateRenaming.CatalogSymmetry.FirstOccurrenceClauses.",rowmajor_module:"Actual196StateRenaming.TableFirstOccurrence.",predecessor_module:"Actual196StateRenaming.CatalogSymmetry.TablePredecessor.",module:"Actual196StateRenaming.CatalogSymmetry.TablePredecessorEncoding."}
 audit_counts={root_module:4,first_catalog_module:7,rowmajor_module:6,predecessor_module:11,module:7}
 markers={root_module:"D64B_ACTUAL196_ROOT_FIRST_OCCURRENCE01_COMPLETE",first_catalog_module:"D64B_ACTUAL196_CATALOG_FIRST_OCCURRENCE01_COMPLETE",rowmajor_module:"D64B_ACTUAL196_TABLE_FIRST_OCCURRENCE01_COMPLETE",predecessor_module:"D64B_ACTUAL196_TABLE_PREDECESSOR01_COMPLETE",module:"D64B_ACTUAL196_TABLE_PREDECESSOR_ENCODING01_COMPLETE"}
 for name in fresh:
  text=source_bytes[name].decode();freshrow=p["sources"][name]
  assert re.findall(r"^#print axioms ([^\n]+)$",text,re.M)==p["module_audits"][name]
  assert len(p["module_audits"][name])==len(set(p["module_audits"][name]))==audit_counts[name]
  assert all(a.startswith(prefixes[name]) for a in p["module_audits"][name])
  assert p["module_markers"][name]==[markers[name]]
  assert re.findall(r"^#eval ([^\n]+)$",text,re.M)==['IO.println "'+markers[name]+'"']
  contract=p["source_review_contracts"][name]
  peer_raw=safe(bundle,contract["file"]).read_bytes();exact(peer_raw,contract["pin"]);peer=json.loads(peer_raw)
  status_ok=(peer["status"]==contract["required_status"] if "required_status" in contract else peer["status"].startswith("PASS"))
  assert status_ok and same_pin(resolve(peer,contract["source_selector"]),freshrow["pin"])
  peer_pins[name]=identity(peer_raw)
  packet_record=p["source_packets"][name];packet_raw=safe(bundle,packet_record["file"]).read_bytes()
  exact(packet_raw,packet_record["pin"]);packet=json.loads(packet_raw)
  assert packet["module"]==name and same_pin(packet["source"],freshrow["pin"])
  assert packet["source_body"]==text and packet["status"].startswith("UNCOMPILED_SOURCE")
  assert packet["imports"]==freshrow["imports"] and packet["audits"]==p["module_audits"][name]
  assert packet["markers"]==p["module_markers"][name]
 # The first reused project object is bound to the completed Std CI02 source and audits.
 prior=json.loads((bundle/"history/std_ci02/actual_outcome.json").read_bytes())
 prior_ret=json.loads((bundle/"history/std_ci02/actual_retention.json").read_bytes())
 authority=p["cache_authority"][parent_module]
 assert prior["case_id"]=="d64b-actual196-state-renaming-ci02" and prior["candidate"]==p["historical_std_ci02_base"]["commit"]
 assert prior["tree"]==p["historical_std_ci02_base"]["tree"] and prior["compiler_invocations"]==1
 assert prior["source_compilation_accepted"] is True and prior["accepted_module_count"]==prior["new_objects"]==prior["new_packs"]==1
 assert same_pin(authority["outcome"],p["controls"]["history/std_ci02/actual_outcome.json"])
 assert same_pin(authority["retention"],p["controls"]["history/std_ci02/actual_retention.json"])
 assert len(prior["results"])==1 and prior["results"][0]["returncode"]==0 and prior["results"][0]["wall_timeout"] is False and prior["results"][0]["error"] is None
 result=prior["results"][0];cached=p["cached_objects"][parent_module]
 assert result["module"]==parent_module and same_pin(result["source"],parent_row["pin"]) and same_pin(result["output"],cached["pin"])
 assert same_pin(prior["source"],parent_row["pin"]) and same_pin(prior_ret["source"],parent_row["pin"])
 assert prior_ret["source_compilation_accepted"] is True and prior_ret["compiler_replay_of_accepted_source_permitted"] is False
 assert len(prior_ret["new_accepted_objects"])==len(prior_ret["new_accepted_packs"])==1
 assert prior_ret["new_accepted_objects"][0]["module"]==parent_module
 assert same_pin(prior_ret["new_accepted_objects"][0]["source"],parent_row["pin"])
 assert same_pin(prior_ret["new_accepted_objects"][0]["object"],cached["pin"])
 assert len(prior_ret["accepted_audits"])==9
 assert all(set(a["axioms"])<=set(p["allowed_axioms"]) for a in prior_ret["accepted_audits"])
 assert len({a["name"] for a in prior_ret["accepted_audits"]})==9
 # The second reused object is bound to the completed Catalog CI01 source and all five audits.
 catalog=json.loads((bundle/"history/catalog_ci01/actual_outcome.json").read_bytes())
 catalog_ret=json.loads((bundle/"history/catalog_ci01/actual_retention.json").read_bytes())
 catalog_actual=json.loads((bundle/"history/catalog_ci01/actual_binding.json").read_bytes())
 catalog_template=json.loads((bundle/"history/catalog_ci01/runtime_input.json").read_bytes())
 catalog_authority=p["cache_authority"][catalog_module];catalog_cached=p["cached_objects"][catalog_module]
 assert catalog["status"]=="LEAN_CHECKED_ACTUAL196_CATALOG_ROOT_SYMMETRY"
 assert catalog["case_id"]=="d64b-actual196-catalog-root-symmetry-ci01"
 assert catalog["candidate"]==p["historical_catalog_ci01_base"]["commit"] and catalog["tree"]==p["historical_catalog_ci01_base"]["tree"]
 assert catalog["source_compilation_accepted"] is True and catalog["compiler_invocations"]==1
 assert catalog["accepted_module_count"]==catalog["new_objects"]==catalog["new_packs"]==1
 assert catalog["cached_dependencies"]==1 and catalog["dependency_rebuilds"]==catalog["solver_calls"]==catalog["retries"]==0
 assert same_pin(catalog_authority["outcome"],p["controls"]["history/catalog_ci01/actual_outcome.json"])
 assert same_pin(catalog_authority["retention"],p["controls"]["history/catalog_ci01/actual_retention.json"])
 assert same_pin(catalog_authority["actual"],p["controls"]["history/catalog_ci01/actual_binding.json"])
 assert same_pin(catalog["actual_binding"],catalog_authority["actual"]) and same_pin(catalog_ret["actual_binding"],catalog_authority["actual"])
 assert catalog_actual["status"]=="PASS" and catalog_actual["checks_passed"]==48 and catalog_actual["checks_failed"]==[]
 assert catalog_actual["comparison_invocations"]==1 and catalog_actual["original_replay"] is False and catalog_actual["compiler_replays"]==0
 assert len(catalog["results"])==2
 old_reuse,new_result=catalog["results"]
 assert old_reuse["module"]==parent_module and old_reuse["source_compiler_invocations"]==0 and old_reuse["status"]=="REUSED_EXACT_CHECKED_OBJECT"
 assert same_pin(old_reuse["source"],parent_row["pin"]) and same_pin(old_reuse["output"],p["cached_objects"][parent_module]["pin"])
 assert new_result["module"]==catalog_module and new_result["returncode"]==0 and new_result["wall_timeout"] is False and new_result["error"] is None
 assert same_pin(new_result["source"],catalog_row["pin"]) and same_pin(new_result["output"],catalog_cached["pin"])
 assert same_pin(catalog["source"],catalog_row["pin"]) and same_pin(catalog_ret["source"],catalog_row["pin"])
 assert catalog_ret["source_compilation_accepted"] is True and catalog_ret["compiler_replay_of_accepted_source_permitted"] is False
 assert catalog_ret["separate_catalog_cache_objects"]==catalog_ret["separate_catalog_cache_packs"]==2
 assert len(catalog_ret["new_accepted_objects"])==len(catalog_ret["new_accepted_packs"])==1
 assert catalog_ret["new_accepted_objects"][0]["module"]==catalog_module
 assert same_pin(catalog_ret["new_accepted_objects"][0]["source"],catalog_row["pin"])
 assert same_pin(catalog_ret["new_accepted_objects"][0]["object"],catalog_cached["pin"])
 assert catalog_ret["accepted_parent"]["module"]==parent_module
 assert same_pin(catalog_ret["accepted_parent"]["source"],parent_row["pin"])
 assert same_pin(catalog_ret["accepted_parent"]["object"],p["cached_objects"][parent_module]["pin"])
 assert len(catalog_ret["accepted_audits"])==catalog["endpoint_audits"]==5
 assert all(set(a["axioms"])<=set(p["allowed_axioms"]) for a in catalog_ret["accepted_audits"])
 assert len({a["name"] for a in catalog_ret["accepted_audits"]})==5
 assert {a["name"] for a in catalog_ret["accepted_audits"]}==set(catalog_template["module_audits"][catalog_module])
 assert catalog["completion_markers"]==catalog_template["module_markers"][catalog_module]
 assert catalog["accepted_audits"]==catalog_ret["accepted_audits"]
 assert p["accepted_parent_recompilation_authorized"] is False and p["helper171_integration_authorized"] is False
 # Preserve the complete consumed CI05 history guards against its immutable prior input.
 ci06_p=p;ci06_index=index
 fo5_input_raw=(bundle/"history/first_occurrence_ci05/ci_input.json").read_bytes()
 exact(fo5_input_raw,p["actual_ci05_authority"]["input"]);fo5_input=json.loads(fo5_input_raw)
 fo5_index_raw=(bundle/"history/first_occurrence_ci05/cache_pack_index.json").read_bytes()
 exact(fo5_index_raw,p["actual_ci05_authority"]["cache_index"]);fo5_index=json.loads(fo5_index_raw)
 p=fo5_input;index=fo5_index
 # Preserve every consumed CI04 historical guard against its exact prior input and cache.
 latest_p=p;latest_index=index
 fo4_input_raw=(bundle/"history/first_occurrence_ci04/ci_input.json").read_bytes()
 exact(fo4_input_raw,p["actual_ci04_authority"]["input"]);fo4_input=json.loads(fo4_input_raw)
 fo4_index_raw=(bundle/"history/first_occurrence_ci04/cache_pack_index.json").read_bytes()
 exact(fo4_index_raw,p["actual_ci04_authority"]["prior_cache"]);fo4_index=json.loads(fo4_index_raw)
 p=fo4_input;index=fo4_index
 # Preserve the complete historical CI01/held-CI02 guards under the exact consumed CI03 input.
 current_p=p
 ci03_input_raw=(bundle/"history/first_occurrence_ci03/ci_input.json").read_bytes()
 exact(ci03_input_raw,p["actual_ci03_authority"]["input"]);ci03_input=json.loads(ci03_input_raw)
 p=ci03_input
 # Failed CI01 is the sole repository parent; accepted cache authority stays Catalog CI01.
 failed=json.loads((bundle/"history/first_occurrence_ci01/actual_outcome.json").read_bytes())
 failed_ret=json.loads((bundle/"history/first_occurrence_ci01/actual_retention.json").read_bytes())
 failed_actual=json.loads((bundle/"history/first_occurrence_ci01/actual_binding.json").read_bytes())
 previous=p["previous_failed_attempt"]
 assert p["proposed_base"]["commit"]=="27e4721d3780be8896295c091a5cba16ec7f8a35"
 assert p["proposed_base"]["tree"]=="0ca6c6b1ac0025e45fa2d8af28873d728208d38f"
 assert failed_actual["candidate"]==p["proposed_base"]["commit"] and failed_actual["tree"]==p["proposed_base"]["tree"]
 assert failed_actual["run_id"]==52191209602 and failed_actual["job_id"]==161391118416
 assert failed_actual["effective_checks_passed"]==176 and failed_actual["unresolved_failures"]==[]
 assert failed_actual["accepted_new_modules"]==[] and failed_actual["accepted_dependencies_recompiled"]==0
 assert failed["status"]=="ROOT_SOURCE_FAILED_CATALOG_UNATTEMPTED" and failed["original_consumed"] is True
 assert failed["root_result"]["lean_exit"]==1 and failed["root_result"]["object"] is None
 assert failed["root_result"]["errors"]==[194,202,209] and failed["accepted_new_modules"]==[]
 assert failed["catalog_attempted"] is False and same_pin(failed["catalog_source"],p["sources"][first_catalog_module]["pin"])
 assert failed["cached_dependencies"]==p["cached_objects"] and same_pin(failed["cache_unchanged"],p["controls"]["cache_pack_index.json"])
 assert same_pin(failed["binding"],p["controls"]["history/first_occurrence_ci01/actual_binding.json"])
 assert same_pin(failed_ret["outcome"],p["controls"]["history/first_occurrence_ci01/actual_outcome.json"])
 assert same_pin(failed_ret["binding"],p["controls"]["history/first_occurrence_ci01/actual_binding.json"])
 assert failed_ret["original_requests_consumed"]==1 and failed_ret["original_requests_remaining"]==0
 assert failed_ret["accepted_dependencies_recompiled"] is False and failed_ret["failed_object_retained"] is False
 assert failed_ret["future_run_requires_repaired_source"] is True
 assert same_pin(previous["outcome"],p["controls"]["history/first_occurrence_ci01/actual_outcome.json"])
 assert same_pin(previous["retention"],p["controls"]["history/first_occurrence_ci01/actual_retention.json"])
 assert same_pin(previous["binding"],p["controls"]["history/first_occurrence_ci01/actual_binding.json"])
 assert same_pin(previous["failed_source"],failed["root_source"])
 assert not same_pin(failed["root_source"],p["sources"][root_module]["pin"])
 assert same_pin(failed["repair_source"],p["sources"][root_module]["pin"])
 repair=json.loads((bundle/"source_packets/root_repair_source02.json").read_bytes())
 assert same_pin(repair["prior_failed_source"],failed["root_source"]) and same_pin(repair["source"],p["sources"][root_module]["pin"])
 assert same_pin(repair["failure"]["log"],failed["root_result"]["log"])
 assert same_pin(failed["root_result"]["log"],p["controls"]["history/first_occurrence_ci01/failed_compiler.log"])
 assert previous["unchanged_failed_source_replay_authorized"] is False
 assert p["historical_catalog_ci01_base"]["commit"]=="f6823002f988810a2c477f7172c96b59a5d5d48a"
 assert p["historical_catalog_ci01_base"]["tree"]=="9501c59794e98aa96b1af56db7468bdcb64828a0"
 held=json.loads((bundle/"history/first_occurrence_ci02/held_baseline.json").read_bytes())
 assert held==p["held_unactivated_baseline"] and held["status"]=="REVIEWED_INERT_BASELINE_SUPERSEDED_WITHOUT_ACTIVATION"
 assert held["case_id"]=="d64b-actual196-first-occurrence-ci02" and held["activation"] is None and held["compiler_invocations"]==0
 assert held["runtime_peer"]==p["prior_runtime_review"] and held["checks_reused"]==2385
 p=current_p
 # CI03 is now the sole repository parent. Its one accepted Root object is the only cache append.
 ci03=json.loads((bundle/"history/first_occurrence_ci03/actual_outcome.json").read_bytes())
 ci03_ret=json.loads((bundle/"history/first_occurrence_ci03/actual_retention.json").read_bytes())
 ci03_actual=json.loads((bundle/"history/first_occurrence_ci03/actual_binding.json").read_bytes())
 ci03_index=json.loads((bundle/"history/first_occurrence_ci03/cache_pack_index.json").read_bytes())
 ci03_peer=json.loads((bundle/"history/first_occurrence_ci03/reviews/runtime_review.json").read_bytes())
 ci03_authority=p["actual_ci03_authority"]
 assert p["proposed_base"]=={"commit":"0ad64119f4d08b62ae793df7d9fcfe1b7d6fbdd6","tree":"993ecac2fcd95d5dcfef81f0e3f69885de92aca3"}
 assert ci03["candidate"]==ci03_actual["candidate"]==p["proposed_base"]["commit"]
 assert ci03["tree"]==ci03_actual["tree"]==p["proposed_base"]["tree"]
 assert ci03["run_id"]==ci03_actual["run_id"]==52201379567 and ci03["job_id"]==ci03_actual["job_id"]==161423724057
 assert ci03["status"]=="PARTIAL_ACCEPTANCE_ROOT_CHECKED_CATALOG_REJECTED"
 assert ci03_actual["status"]=="PASS_ACTUAL_ROOT_ACCEPTED_CATALOG_REJECTED"
 assert ci03_actual["checks_passed"]==207 and ci03_actual["checks_failed"]==[]
 assert ci03_actual["main_checks_passed"]==203 and ci03_actual["observer_corrections"]==4 and ci03_actual["main_replayed"] is False
 assert ci03["original_consumed"] is True and ci03_actual["original_consumed"] is True and ci03_actual["original_refetch_authorized"] is False
 assert ci03["compiler_invocations"]==ci03_actual["compiler_invocations"]==2 and ci03_actual["dependency_rebuilds"]==0
 assert ci03["accepted_fresh_audits"]==ci03_actual["qualified_audits"]==4 and ci03["original_Q_endpoints"]==0
 assert ci03["no_failed_object_retained"] is True and ci03["entire_chain_accepted"] is False and ci03_actual["canonical_chain_complete"] is False
 for key,path in {"input":"ci_input.json","outcome":"actual_outcome.json","retention":"actual_retention.json","actual":"actual_binding.json","prior_cache":"cache_pack_index.json","runtime_peer":"reviews/runtime_review.json"}.items():
  assert same_pin(ci03_authority[key],p["controls"]["history/first_occurrence_ci03/"+path])
 assert same_pin(ci03["input"],ci03_authority["input"]) and same_pin(ci03_actual["input"],ci03_authority["input"])
 assert same_pin(ci03["actual_binding"],ci03_authority["actual"]) and same_pin(ci03_ret["actual_binding"],ci03_authority["actual"])
 assert same_pin(ci03_ret["outcome"],ci03_authority["outcome"])
 assert same_pin(ci03["runtime_peer"],ci03_authority["runtime_peer"]) and same_pin(p["prior_runtime_review"],ci03_authority["runtime_peer"])
 assert ci03_peer["status"].startswith("PASS") and same_pin(ci03_peer["input"],ci03_authority["input"])
 assert len(ci03["accepted"])==len(ci03["rejected"])==1 and len(ci03["unattempted"])==3
 accepted=ci03["accepted"][0];rejected=ci03["rejected"][0];root_cached=p["cached_objects"][root_module]
 assert accepted["module"]==root_module and accepted["returncode"]==0 and accepted["wall_timeout"] is False and accepted["error"] is None
 assert same_pin(accepted["source"],p["sources"][root_module]["pin"]) and same_pin(accepted["output"],root_cached["pin"])
 assert same_pin(ci03_actual["accepted_source"],accepted["source"]) and same_pin(ci03_actual["accepted_object"],accepted["output"])
 assert accepted["qualified_audits"]==ci03_input["module_audits"][root_module] and len(set(accepted["qualified_audits"]))==4
 assert accepted["completion_markers"]==ci03_input["module_markers"][root_module]
 assert rejected["module"]==first_catalog_module and rejected["returncode"]==1 and rejected["output"] is None
 assert rejected["wall_timeout"] is False and rejected["rejected_axiom_outputs"] is True
 assert same_pin(rejected["source"],ci03_input["sources"][first_catalog_module]["pin"])
 assert same_pin(ci03_actual["failed_source"],rejected["source"]) and ci03_actual["failed_objects"]==0
 assert [r["module"] for r in ci03["unattempted"]]==ci03_actual["unattempted_modules"]==[rowmajor_module,predecessor_module,module]
 for item in ci03["unattempted"]:assert same_pin(item["source"],ci03_input["sources"][item["module"]]["pin"])
 assert ci03_ret["status"]=="RETAIN_TWO_PREVIOUS_AND_ONE_NEW_CHECKED_OBJECT"
 assert ci03_ret["selected_objects"]==ci03_ret["selected_packs"]==3
 assert ci03_ret["failed_object_retained"] is False and ci03_ret["unattempted_objects_retained"] is False and ci03_ret["source_recompilation_authorized"] is False
 assert ci03_ret["previous_objects"]==ci03_index["objects"] and ci03_ret["previous_packs"]==ci03_index["packs"]
 assert index["objects"][:2]==ci03_index["objects"] and index["packs"][:2]==ci03_index["packs"]
 assert same_pin(index["previous_index"],ci03_authority["prior_cache"]) and same_pin(ci03_ret["previous_index"],ci03_authority["prior_cache"])
 for name in [parent_module,catalog_module]:
  assert p["sources"][name]==ci03_input["sources"][name] and p["cached_objects"][name]==ci03_input["cached_objects"][name]
  assert p["cache_authority"][name]==ci03_input["cache_authority"][name]
 assert same_pin(p["sources"][root_module]["pin"],ci03_input["sources"][root_module]["pin"])
 assert same_pin(root_cached["source"],accepted["source"]) and root_cached["authority"]==p["cache_authority"][root_module]
 assert same_pin(root_cached["authority"]["outcome"],ci03_authority["outcome"]) and same_pin(root_cached["authority"]["retention"],ci03_authority["retention"])
 assert same_pin(root_cached["authority"]["actual"],ci03_authority["actual"])
 new_object=ci03_ret["new_object"]
 assert new_object["module"]==root_module and same_pin(new_object["source"],accepted["source"]) and same_pin(new_object["object"],accepted["output"])
 assert same_pin(new_object["pack"],accepted["object_pack"]) and same_pin(new_object["pack"],index["packs"][2]["pin"])
 assert new_object["audits"]==accepted["qualified_audits"] and same_pin(new_object["log"],accepted["log"])
 assert p["previous_failed_attempt"]["status"]==ci03["status"]
 for key in ["outcome","retention","actual"]:assert same_pin(p["previous_failed_attempt"][key],ci03_authority[key])
 assert p["previous_failed_attempt"]["accepted_modules"]==[root_module]
 assert p["previous_failed_attempt"]["failed_module"]==first_catalog_module
 assert p["previous_failed_attempt"]["unattempted_modules"]==[rowmajor_module,predecessor_module,module]
 assert p["previous_failed_attempt"]["unchanged_failed_source_replay_authorized"] is False
 assert p["parent_acceptance"]==p["cache_authority"]
 source_repairs=json.loads((bundle/"source_packets/three_source_repair01.json").read_bytes())
 assert set(source_repairs["new_sources"])=={first_catalog_module,rowmajor_module,predecessor_module}
 for name in [first_catalog_module,rowmajor_module,predecessor_module]:
  assert same_pin(source_repairs["previous_sources"][name],ci03_input["sources"][name]["pin"])
  assert same_pin(source_repairs["new_sources"][name],p["sources"][name]["pin"])
 assert same_pin(p["sources"][module]["pin"],ci03_input["sources"][module]["pin"])
 assert p["actual_ci03_authority"]["whole_chain_accepted"] is False
 p=latest_p;index=latest_index
 # CI04 is the sole repository parent; only its two clean accepted rows extend the cache.
 ci04=json.loads((bundle/"history/first_occurrence_ci04/actual_outcome.json").read_bytes())
 ci04_ret=json.loads((bundle/"history/first_occurrence_ci04/actual_retention.json").read_bytes())
 ci04_actual=json.loads((bundle/"history/first_occurrence_ci04/actual_binding.json").read_bytes())
 ci04_peer=json.loads((bundle/"history/first_occurrence_ci04/reviews/runtime_review.json").read_bytes())
 ci04_authority=p["actual_ci04_authority"]
 assert p["proposed_base"]=={"commit":"f9b95ee4cef535442a30d81acc2c57d1949316ec","tree":"e7d6b6a5a50dbd700767b574cfe5bb72c7513e4f"}
 assert ci04["candidate"]==ci04_actual["candidate"]==p["proposed_base"]["commit"]
 assert ci04["tree"]==p["proposed_base"]["tree"]
 assert ci04["run_id"]==ci04_actual["run_id"]==52207430512 and ci04["job_id"]==ci04_actual["job_id"]==161443093521
 assert ci04["status"]=="PARTIAL_ACCEPTANCE_CATALOG_AND_TABLE_CHECKED_PREDECESSOR_STACK_OVERFLOW"
 assert ci04_actual["status"]=="PASS_PARTIAL_SUCCESS_ACTUAL_BINDINGS"
 assert ci04_actual["checks_passed"]==203 and ci04_actual["checks_failed"]==[]
 assert ci04_actual["comparison_invocations"]==1 and ci04_actual["actual_compiler_invocations"]==ci04["compiler_invocations"]==3
 assert ci04_actual["dependency_rebuilds"]==ci04_actual["retries"]==ci04_actual["queries"]==ci04_actual["original_requests_by_comparison"]==0
 assert ci04_actual["opaque_reads"]==ci04_actual["envelope_reads"]==0
 assert ci04["original_consumed"] is True and ci04_authority["original_refetch_authorized"] is False
 assert ci04["accepted_fresh_audits"]==13 and ci04["original_Q_endpoints"]==0
 assert ci04["no_failed_object_retained"] is True and ci04["entire_chain_accepted"] is False and ci04_actual["canonical_chain_complete"] is False
 for key,path in {"input":"ci_input.json","outcome":"actual_outcome.json","retention":"actual_retention.json","actual":"actual_binding.json","prior_cache":"cache_pack_index.json","runtime_peer":"reviews/runtime_review.json"}.items():
  assert same_pin(ci04_authority[key],p["controls"]["history/first_occurrence_ci04/"+path])
 assert same_pin(ci04_actual["input"],ci04_authority["input"])
 assert same_pin(ci04["actual_binding"],ci04_authority["actual"]) and same_pin(ci04_ret["actual_binding"],ci04_authority["actual"])
 assert same_pin(ci04_ret["outcome"],ci04_authority["outcome"])
 assert same_pin(ci04["runtime_peer"],ci04_authority["runtime_peer"]) and same_pin(p["prior_runtime_review"],ci04_authority["runtime_peer"])
 assert same_pin(ci04_actual["peer"],ci04_authority["runtime_peer"])
 assert ci04_peer["status"].startswith("PASS") and ci04_peer["checks_passed"]==2609 and ci04_peer["checks_failed"]==[]
 assert same_pin(ci04_peer["input"],ci04_authority["input"])
 assert len(ci04["accepted"])==len(ci04_actual["accepted"])==len(ci04_ret["new_objects"])==2
 assert [r["module"] for r in ci04["accepted"]]==[first_catalog_module,rowmajor_module]
 assert [r["module"] for r in ci04_actual["accepted"]]==[first_catalog_module,rowmajor_module]
 assert [r["module"] for r in ci04_ret["new_objects"]]==[first_catalog_module,rowmajor_module]
 accepted_ci04={r["module"]:r for r in ci04["accepted"]}
 for position,name in enumerate([first_catalog_module,rowmajor_module]):
  item=ci04["accepted"][position];binding_row=ci04_actual["accepted"][position];retained=ci04_ret["new_objects"][position]
  cached=p["cached_objects"][name];pack_row=index["packs"][position+3];object_row=index["objects"][position+3]
  assert item["returncode"]==0 and item["wall_timeout"] is False and item["error"] is None
  assert same_pin(item["source"],p["sources"][name]["pin"]) and same_pin(item["output"],cached["pin"])
  assert same_pin(item["source"],fo4_input["sources"][name]["pin"])
  assert same_pin(binding_row["source"],item["source"]) and same_pin(binding_row["object"],item["output"])
  assert same_pin(retained["source"],item["source"]) and same_pin(retained["object"],item["output"])
  assert same_pin(binding_row["opaque_pack"],item["object_pack"]) and same_pin(retained["opaque_pack"],item["object_pack"])
  assert same_pin(pack_row["pin"],item["object_pack"]) and same_pin(pack_row["compressed"],item["compressed"])
  assert same_pin(object_row["source"],item["source"]) and same_pin(object_row["object"],item["output"])
  assert item["qualified_audits"]==fo4_input["module_audits"][name]
  assert len(set(item["qualified_audits"]))==binding_row["audits"]==retained["qualified_audits"]==(7 if position==0 else 6)
  assert item["completion_markers"]==fo4_input["module_markers"][name]
  assert same_pin(binding_row["log"],item["log"])
  assert object_row["authority"]==cached["authority"]==p["cache_authority"][name]
  for key in ["outcome","retention","actual"]:assert same_pin(cached["authority"][key],ci04_authority[key])
 assert ci04_ret["status"]=="RETAIN_THREE_PREVIOUS_AND_TWO_NEW_CHECKED_OBJECTS"
 assert ci04_ret["selected_objects"]==ci04_ret["selected_packs"]==5
 assert ci04_ret["previous_objects"]==fo4_index["objects"]==index["objects"][:3]
 assert ci04_ret["previous_packs"]==fo4_index["packs"]==index["packs"][:3]
 assert same_pin(ci04_ret["previous_index"],ci04_authority["prior_cache"]) and same_pin(index["previous_index"],ci04_authority["prior_cache"])
 assert ci04_ret["failed_object_retained"] is False and ci04_ret["unattempted_objects_retained"] is False and ci04_ret["source_recompilation_authorized"] is False
 assert [r["module"] for r in ci04["reused"]]==checked[:3]
 for item in ci04["reused"]:
  name=item["module"]
  assert item["source_compiler_invocations"]==0 and same_pin(item["source"],p["sources"][name]["pin"])
  assert same_pin(item["output"],p["cached_objects"][name]["pin"])
  assert p["sources"][name]==fo4_input["sources"][name] and p["cached_objects"][name]==fo4_input["cached_objects"][name]
  assert p["cache_authority"][name]==fo4_input["cache_authority"][name]
 assert len(ci04["rejected"])==1 and len(ci04["unattempted"])==1
 rejected_ci04=ci04["rejected"][0]
 assert rejected_ci04["module"]==predecessor_module and rejected_ci04["returncode"]==-6 and rejected_ci04["output"] is None
 assert rejected_ci04["wall_timeout"] is False and rejected_ci04["errors"]==["Stack overflow detected. Aborting."]
 assert same_pin(rejected_ci04["source"],fo4_input["sources"][predecessor_module]["pin"])
 assert same_pin(ci04_actual["rejected"]["source"],rejected_ci04["source"]) and ci04_actual["rejected"]["object"] is None
 assert ci04_actual["rejected"]["returncode"]==-6 and ci04_actual["rejected"]["reason"]=="STACK_OVERFLOW"
 assert ci04_actual["unattempted"]==[module] and ci04["unattempted"][0]["module"]==module and ci04["unattempted"][0]["object"] is None
 assert same_pin(ci04["unattempted"][0]["source"],p["sources"][module]["pin"])
 failed_log=(bundle/"history/first_occurrence_ci04/failed_compiler.log").read_bytes()
 exact(failed_log,rejected_ci04["log"]);assert failed_log==b"\nStack overflow detected. Aborting.\n"
 assert same_pin(p["controls"]["history/first_occurrence_ci04/failed_compiler.log"],rejected_ci04["log"])
 assert same_pin(ci04_ret["failed_source"],rejected_ci04["source"])
 assert p["previous_failed_attempt"]["status"]==ci04["status"]
 for key in ["outcome","retention","actual"]:assert same_pin(p["previous_failed_attempt"][key],ci04_authority[key])
 assert p["previous_failed_attempt"]["accepted_modules"]==[first_catalog_module,rowmajor_module]
 assert p["previous_failed_attempt"]["failed_module"]==predecessor_module and p["previous_failed_attempt"]["unattempted_modules"]==[module]
 assert p["previous_failed_attempt"]["unchanged_failed_source_replay_authorized"] is False
 repaired_packet=json.loads((bundle/"history/first_occurrence_ci05/source_packets/predecessor.json").read_bytes())
 assert same_pin(repaired_packet["previous_source"],rejected_ci04["source"])
 assert same_pin(repaired_packet["source"],p["sources"][predecessor_module]["pin"])
 assert not same_pin(repaired_packet["source"],rejected_ci04["source"])
 assert same_pin(p["sources"][module]["pin"],fo4_input["sources"][module]["pin"])
 assert p["parent_acceptance"]==p["cache_authority"] and ci04_authority["whole_chain_accepted"] is False
 # Restore the current CI06 input; rejected CI05 adds no cache object.
 p=ci06_p;index=ci06_index
 ci05=json.loads((bundle/"history/first_occurrence_ci05/actual_outcome.json").read_bytes())
 ci05_ret=json.loads((bundle/"history/first_occurrence_ci05/actual_retention.json").read_bytes())
 ci05_actual=json.loads((bundle/"history/first_occurrence_ci05/actual_binding.json").read_bytes())
 ci05_peer=json.loads((bundle/"history/first_occurrence_ci05/reviews/runtime_review.json").read_bytes())
 ci05_authority=p["actual_ci05_authority"]
 assert p["proposed_base"]=={"commit":"c4a0a4a130387976548db4a47f050c3acd0394bc","tree":"6ced2d2abbb5cb34310192b9ca421403437491a1"}
 assert ci05["candidate"]==ci05_actual["candidate"]==p["proposed_base"]["commit"] and ci05["tree"]==ci05_actual["tree"]==p["proposed_base"]["tree"]
 assert ci05["run_id"]==ci05_actual["run_id"]=="52215042973" and ci05["job_id"]==ci05_actual["job_id"]=="161467571709"
 assert ci05["status"]=="STOPPED_AT_FIRST_FAILURE_ZERO_NEW_OBJECTS" and ci05_ret["status"]=="COMPLETE_SAVED_EVIDENCE_NO_NEW_OBJECTS"
 assert ci05_actual["status"]=="PASS_ACTUAL_FIRST_FAILURE_BINDING" and ci05_actual["checks_passed"]==238 and ci05_actual["checks_failed"]==[]
 assert ci05_actual["comparison_invocations"]==1 and ci05_actual["prior_replays"]==0
 assert ci05_actual["review_compiler_invocations"]==ci05_actual["original_endpoint_replays"]==ci05_actual["opaque_reads"]==ci05_actual["ref_actions"]==0
 assert ci05["compiler_invocations"]==ci05_actual["actual_compiler_invocations"]==1 and ci05["dependency_rebuilds"]==ci05["retries"]==ci05["solver_calls"]==0
 assert ci05["accepted_modules"]==ci05["new_objects"]==ci05["new_packs"]==[]
 assert ci05["accepted_source_count"]==ci05_actual["accepted_sources"]==ci05_actual["new_objects"]==ci05_actual["new_packs"]==0
 assert ci05_ret["source_acceptances"]==ci05_ret["new_objects"]==ci05_ret["new_packs"]==0
 for key,path in {"input":"ci_input.json","outcome":"actual_outcome.json","retention":"actual_retention.json","actual":"actual_binding.json","cache_index":"cache_pack_index.json","runtime_peer":"reviews/runtime_review.json","runtime_packet":"runtime_packet.json","runtime_index":"runtime_index.json"}.items():
  assert same_pin(ci05_authority[key],p["controls"]["history/first_occurrence_ci05/"+path])
 assert same_pin(ci05["input"],ci05_authority["input"]) and same_pin(ci05_actual["input"],ci05_authority["input"])
 assert same_pin(ci05["runtime_packet"],ci05_authority["runtime_packet"]) and same_pin(ci05["index"],ci05_authority["runtime_index"])
 assert same_pin(ci05["actual_binding"],ci05_authority["actual"]) and same_pin(ci05_ret["actual_binding"],ci05_authority["actual"])
 assert same_pin(ci05_ret["outcome"],ci05_authority["outcome"])
 assert same_pin(ci05["runtime_peer"],ci05_authority["runtime_peer"]) and same_pin(ci05_actual["peer"],ci05_authority["runtime_peer"])
 assert same_pin(p["prior_runtime_review"],ci05_authority["runtime_peer"])
 assert ci05_peer["status"].startswith("PASS") and ci05_peer["checks_passed"]==2984 and ci05_peer["checks_failed"]==[]
 assert same_pin(ci05_peer["input"],ci05_authority["input"]) and same_pin(ci05_peer["index"],ci05_authority["runtime_index"])
 assert ci05_peer["comparison_invocations"]==1 and ci05_peer["full_comparison_replays"]==0
 assert ci05["original_consumed"] is True and ci05["original_refetch_authorized"] is False
 assert ci05_ret["original_consumed"] is True and ci05_ret["original_replay_authorized"] is False and ci05_authority["original_refetch_authorized"] is False
 assert ci05_ret["envelope_fetches"]==ci05_ret["envelope_decodes"]==ci05_ret["opaque_reads"]==ci05_ret["opaque_decompressions"]==0
 assert ci05["cached_objects_reused"]==ci05["cache_packs"]==5 and ci05["cache_unchanged"] is True
 assert same_pin(ci05["cache_index"],p["controls"]["cache_pack_index.json"]) and same_pin(ci05_actual["cache_unchanged"],p["controls"]["cache_pack_index.json"])
 assert same_pin(ci05_ret["cache_index_unchanged"],p["controls"]["cache_pack_index.json"])
 assert p["cached_objects"]==fo5_input["cached_objects"] and p["cache_authority"]==fo5_input["cache_authority"]
 assert index==fo5_index and ci05_ret["retained_cached_objects"]==index["objects"] and ci05_ret["retained_cached_packs"]==index["packs"]
 assert all(p["sources"][name]==fo5_input["sources"][name] for name in checked)
 assert ci05["failed_module"]==predecessor_module and ci05["unattempted_modules"]==ci05_actual["unattempted"]==[module]
 failed_ci05=ci05["failed_result"]
 assert failed_ci05==ci05_actual["failed_result"] and failed_ci05["returncode"]==1 and failed_ci05["output"] is None
 assert failed_ci05["wall_timeout"] is False and failed_ci05["error"] is None
 assert same_pin(failed_ci05["source"],fo5_input["sources"][predecessor_module]["pin"]) and same_pin(ci05["failed_source"],failed_ci05["source"])
 assert same_pin(ci05["unattempted_sources"][module],p["sources"][module]["pin"]) and p["sources"][module]==fo5_input["sources"][module]
 failed_ci05_log=(bundle/"history/first_occurrence_ci05/failed_compiler.log").read_bytes()
 exact(failed_ci05_log,failed_ci05["log"]);assert same_pin(failed_ci05["log"],p["controls"]["history/first_occurrence_ci05/failed_compiler.log"])
 assert ci05["raw_audits"]==11 and ci05["raw_clean_audits"]==9 and ci05["failed_count_audits"]==2 and ci05["accepted_fresh_audits"]==0
 assert ci05["raw_completion_markers"]==1 and ci05["successful_completion_markers"]==0 and ci05["original_Q_endpoints"]==0
 assert p["previous_failed_attempt"]["status"]==ci05["status"] and p["previous_failed_attempt"]["accepted_modules"]==[]
 for key in ["outcome","retention","actual"]:assert same_pin(p["previous_failed_attempt"][key],ci05_authority[key])
 assert p["previous_failed_attempt"]["failed_module"]==predecessor_module and p["previous_failed_attempt"]["unattempted_modules"]==[module]
 assert p["previous_failed_attempt"]["unchanged_failed_source_replay_authorized"] is False
 repair03=json.loads((bundle/"source_packets/predecessor_tactic_repair03.json").read_bytes())
 assert same_pin(repair03["previous_source"],failed_ci05["source"]) and same_pin(repair03["source"],p["sources"][predecessor_module]["pin"])
 assert repair03["previous_source_body"]==json.loads((bundle/"history/first_occurrence_ci05/sources.json").read_bytes())["sources"][predecessor_module]["body"]
 assert repair03["source_body"]==source_bytes[predecessor_module].decode()
 assert [edit["occurrences"] for edit in repair03["exact_edits"]]==[2,1]
 repaired_text=repair03["previous_source_body"]
 for edit in repair03["exact_edits"]:
  assert repaired_text.count(edit["before"])==edit["occurrences"];repaired_text=repaired_text.replace(edit["before"],edit["after"])
 assert repaired_text==repair03["source_body"]
 current_packet=json.loads((bundle/"source_packets/predecessor.json").read_bytes())
 assert same_pin(current_packet["previous_source"],failed_ci05["source"]) and same_pin(current_packet["source"],repair03["source"])
 assert same_pin(current_packet["complete_repair_packet"],p["controls"]["source_packets/predecessor_tactic_repair03.json"])
 source03=json.loads((bundle/"reviews/predecessor_tactic_repair03_source.json").read_bytes())
 assert source03["status"]=="PASS_INDEPENDENT_SOURCE_REPAIR_KERNEL_PENDING" and source03["checks_passed"]==128 and source03["checks_failed"]==[]
 assert same_pin(source03["source"],repair03["source"]) and same_pin(source03["previous_source"],failed_ci05["source"])
 assert source03["comparison_invocations"]==1 and source03["prior_source_checks_reused"]==121 and source03["prior_source_replays"]==0
 assert source03["kernel_accepted"] is False and source03["execution_authorized"] is False
 assert same_pin(current_packet["independent_source_peer"],p["source_review_contracts"][predecessor_module]["pin"])
 assert p["source_review_contracts"][predecessor_module]["checks"]==128
 assert p["parent_acceptance"]==p["cache_authority"] and ci05_authority["whole_chain_accepted"] is False
 restored_objects={};restoration_rows=[]
 assert [r["module"] for r in index["packs"]]==checked
 assert [r["module"] for r in index["objects"]]==checked
 for position,name in enumerate(checked):
  pack_row=index["packs"][position];object_row=index["objects"][position]
  cached=p["cached_objects"][name];srow=p["sources"][name];authority=p["cache_authority"][name]
  accepted_pack=prior_ret["new_accepted_packs"][0] if name==parent_module else catalog_ret["new_accepted_packs"][0] if name==catalog_module else ci03_ret["new_object"]["pack"] if name==root_module else accepted_ci04[name]["object_pack"]
  assert pack_row["module"]==object_row["module"]==name and pack_row["part"]==pack_row["parts"]==1
  assert same_pin(pack_row["pin"],accepted_pack)
  assert same_pin(pack_row["source"],srow["pin"]) and same_pin(pack_row["object"],cached["pin"])
  assert same_pin(object_row["source"],srow["pin"]) and same_pin(object_row["object"],cached["pin"])
  assert object_row["parts"]==cached["parts"]==[pack_row["file"]]
  assert object_row["authority"]==cached["authority"]==authority
  assert expected["cache"][position]["module"]==name
  assert same_pin(expected["cache"][position]["source"],srow["pin"]) and same_pin(expected["cache"][position]["object"],cached["pin"])
  assert same_pin(expected["cache"][position]["pack"],pack_row["pin"])
  packed_path=safe(bundle,pack_row["file"])
  assert packed_path.stat().st_size==pack_row["pin"]["bytes"]<=1000000
  packed_bytes=packed_path.read_bytes();exact(packed_bytes,pack_row["pin"]);packed=json.loads(packed_bytes)
  assert packed["module"]==name and packed["part"]==packed["parts"]==1
  assert packed["encoding"]=="gzip-mtime0-base64" and packed["Lean_returncode"]==0 and packed["audit_passed"] is True and packed["dependency_rebuild"] is False
  assert same_pin(packed["source"],srow["pin"]) and same_pin(packed["object"],cached["pin"])
  assert same_pin(packed["compressed"],pack_row["compressed"])
  assert packed["compressed"]["bytes"]<=1000000 and cached["pin"]["bytes"]<=2000000
  assert len(packed["data"])==4*((packed["compressed"]["bytes"]+2)//3)
  compressed=base64.b64decode(packed["data"],validate=True);exact(compressed,packed["compressed"])
  with gzip.GzipFile(fileobj=io.BytesIO(compressed),mode="rb") as archive_object:
   object_bytes=archive_object.read(cached["pin"]["bytes"]+1)
   assert not archive_object.read(1),"extra unbounded object data"
  exact(object_bytes,cached["pin"]);restored_objects[name]=object_bytes
  restoration_rows.append({"module":name,"source":srow["pin"],"object":identity(object_bytes),"pack":pack_row["pin"],"authority":authority,"compiler_invocations":0,"dependency_rebuild":False})
 # Root alone supplies the executable release and the independent runtime peer.
 release_raw=(bundle/"root_ci_release.json").read_bytes();release=json.loads(release_raw)
 assert release["status"].startswith("PASS") and release["execution_authorized"] is True
 assert release["case_id"]==CASE and release["branch"]==p["branch"]
 assert same_pin(release["input"],identity(raw)) and same_pin(release["runner"],p["controls"]["runner.py"])
 assert release["fresh_modules"]==fresh and release["new_sources"]==p["new_sources"]
 assert release["compiler_invocations"]==2 and release["dependency_rebuilds"]==release["retries"]==release["solver_calls"]==0
 assert release["limits"]==p["limits"] and release["sole_parent"]==p["proposed_base"]["commit"]
 assert release["cached_dependencies"]==5 and release["cache_packs"]==5
 assert release["workflow_limits"]==p["workflow_limits"]
 runtime_raw=(bundle/"reviews/independent_runtime_review.json").read_bytes()
 exact(runtime_raw,release["runtime_peer"]);runtime=json.loads(runtime_raw)
 assert runtime["status"].startswith("PASS") and same_pin(runtime["input"],identity(raw))
 assert same_pin(runtime["source"],row["pin"]) and runtime["new_sources"]==p["new_sources"] and runtime["execution_authorized"] is False
 assert shutil.disk_usage(work.parent).free>1000000000
 work.mkdir();(work/"sources").mkdir();(work/"cache").mkdir()
 for name in p["order"]:
  out=safe(work/"sources",p["sources"][name]["relative_path"]);out.parent.mkdir(parents=True,exist_ok=True)
  with out.open("xb") as f:f.write(source_bytes[name]);f.flush();os.fsync(f.fileno())
 cache={}
 for name in checked:
  cache_path=safe(work/"cache",module_path(name,".olean"));cache_path.parent.mkdir(parents=True,exist_ok=True)
  with cache_path.open("xb") as f:f.write(restored_objects[name]);f.flush();os.fsync(f.fileno())
  cache[name]={"path":str(cache_path),"pin":p["cached_objects"][name]["pin"]}
 with (work/"cache_restoration.jsonl").open("x",encoding="utf-8") as f:
  for restored in restoration_rows:f.write(json.dumps(restored,separators=(",",":"))+"\n")
  f.flush();os.fsync(f.fileno())
 put(work/"preflight.json",{"status":"PASS_PORTABLE_FIRST_OCCURRENCE_TABLE_ENCODING_CONTEXT","case_id":CASE,"ci":meta,"input":identity(raw),"root_release":identity(release_raw),"runtime_peer":identity(runtime_raw),"source_peers":peer_pins,"compiler_executable":identity(compiler.read_bytes()),"toolchain_archive":observed_archive,"source_count":7,"cache_count":5,"pack_count":5,"fresh_modules":fresh,"limits":p["limits"],"compiler_invocations":0,"dependency_rebuilds":0,"solver_calls":0,"original_operations":0,"project_cache_availability_claim":True})
 return p,cache,work/"sources",work/"build",work/"run"
