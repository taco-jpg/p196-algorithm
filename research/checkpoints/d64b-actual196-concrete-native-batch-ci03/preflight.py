#!/usr/bin/env python3
"""Portable source/control/cache validation. This module never invokes Lean."""
from pathlib import Path
import base64,gzip,hashlib,io,json,os,platform,re,shutil,subprocess
CASE="d64b-actual196-concrete-native-batch-ci03"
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
 assert p["schema"]=="d64b-concrete-native-batch-reviewed-lean-input-v1" and p["case_id"]==CASE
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
 semantic_module="P196.FoldedDFAMonitor.Actual196NativeSemanticBridge"
 checked=["P196.FoldedDFAMonitor.Actual196StateRenaming","P196.FoldedDFAMonitor.Actual196CatalogRootSymmetry","P196.FoldedDFAMonitor.Actual196NativeSemanticBridge"]
 fresh=["P196.FoldedDFAMonitor.Actual196ConcreteNativeTransducer","P196.FoldedDFAMonitor.Actual196NativeBadTraceConstruction","P196.FoldedDFAMonitor.Actual196NativeBadTraceClassification","P196.FoldedDFAMonitor.Actual196ConcreteNativeNumericBridge","P196.FoldedDFAMonitor.Actual196ConcreteCatalogCoverage"]
 module=fresh[-1]
 assert p["order"]==checked+fresh and p["fresh_modules"]==fresh and p["leaf"]==module
 assert p["cache_count"]==p["cache_pack_count"]==3 and set(p["cached_objects"])==set(checked)
 assert set(p["cache_authority"])==set(checked)
 assert p["dispatch_limits"]=={"driver_invocations":1,"compiler_calls":5,"dependency_rebuilds":0,"retries":0}
 assert p["reconstruction_modules"]==[] and p["new_math_modules"]==fresh
 assert p["solver_calls"]==p["original_Q_endpoint_count"]==0 and p["module_original_Q_counts"]=={name:0 for name in fresh}
 assert p["selected_source_count"]==8 and p["selected_checked_parents"]==3 and p["selected_modules"]==p["order"]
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
 # The completed-envelope bound implies a conservative file-count bound for five objects.
 evidence_limits=p["evidence_limits"]
 control_names=set(p["controls"])|{"ci_input.json","root_ci_release.json","migration_delta.json","README.md","reviews/independent_runtime_review.json"}
 assert evidence_limits["control_files"]==len(control_names)
 assert evidence_limits["cached_reuse_records"]==3 and evidence_limits["fresh_modules"]==5
 assert evidence_limits["fresh_records_per_module"]==4 and evidence_limits["run_fixed_records"]==2
 assert evidence_limits["outer_fixed_records"]==4 and evidence_limits["evidence_fixed_records"]==3
 assert evidence_limits["ordinary_success_outer_records"]==3 and evidence_limits["ordinary_success_evidence_records"]==2
 assert evidence_limits["minimum_object_parts"]==5
 assert evidence_limits["maximum_object_parts_if_envelope_complete"]==67108864//2000000+5==38
 assert evidence_limits["minimum_files_before_publisher"]==len(control_names)+35
 assert evidence_limits["maximum_files_if_envelope_complete"]==len(control_names)+70<=500
 assert evidence_limits["postpublisher_fixed_files"]==2 and evidence_limits["maximum_files_after_publisher_if_envelope_complete"]==len(control_names)+72==144
 assert evidence_limits["publisher_file_cap"]==500 and evidence_limits["aggregate_byte_cap"]==536870912
 assert evidence_limits["individual_byte_cap"]==134217728 and evidence_limits["blob_create_cap"]==160
 assert evidence_limits["inline_envelope_byte_cap"]==67108864
 assert safe(repo,p["workflow_path"]).read_bytes()==(bundle/"workflow.yml.txt").read_bytes()
 assert p["workflow_path"]==".github/workflows/"+CASE+".yml"
 expected=json.loads((bundle/"root_expected_chain.json").read_bytes())
 assert expected["source_graph"]==8 and expected["cached_objects"]==3 and len(expected["cache"])==3
 assert expected["order"]==p["order"] and expected["fresh_modules"]==p["fresh_modules"]
 assert expected["limits"]==p["limits"] and expected["allowed_axioms"]==p["allowed_axioms"]
 assert same_pin(expected["compiler_identity"],p["compiler_executable"])
 assert expected["toolchain_archive"]==p["toolchain_archive"]
 assert expected["total_audits"]==p["audit_count"]==31 and expected["original_Q_targets"]==0
 assert expected["completion_marker_count"]==p["completion_marker_count"]==5
 row=p["sources"][module]
 assert set(p["sources"])=={*checked,*fresh}
 assert all(p["sources"][name]["kind"]=="new_uncompiled" for name in fresh)
 assert all(p["sources"][name]["kind"]=="checked_dependency" for name in checked)
 expected_imports={"P196.FoldedDFAMonitor.Actual196StateRenaming":["Std"],"P196.FoldedDFAMonitor.Actual196CatalogRootSymmetry":["P196.FoldedDFAMonitor.Actual196StateRenaming"],"P196.FoldedDFAMonitor.Actual196NativeSemanticBridge":["P196.FoldedDFAMonitor.Actual196CatalogRootSymmetry"],"P196.FoldedDFAMonitor.Actual196ConcreteNativeTransducer":["P196.FoldedDFAMonitor.Actual196NativeSemanticBridge"],"P196.FoldedDFAMonitor.Actual196NativeBadTraceConstruction":["P196.FoldedDFAMonitor.Actual196ConcreteNativeTransducer"],"P196.FoldedDFAMonitor.Actual196NativeBadTraceClassification":["P196.FoldedDFAMonitor.Actual196NativeBadTraceConstruction"],"P196.FoldedDFAMonitor.Actual196ConcreteNativeNumericBridge":["P196.FoldedDFAMonitor.Actual196ConcreteNativeTransducer"],"P196.FoldedDFAMonitor.Actual196ConcreteCatalogCoverage":["P196.FoldedDFAMonitor.Actual196NativeSemanticBridge"]}
 assert {name:p["sources"][name]["imports"] for name in p["order"]}==expected_imports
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
 assert index["schema"]=="actual196-concrete-native-cache3-projection-v1"
 assert index["pack_count"]==index["selected_object_count"]==len(index["packs"])==len(index["objects"])==3
 selected=json.loads((bundle/"source_closure.json").read_bytes())
 assert selected["order"]==p["order"] and selected["counts"]=={"sources":8,"checked_project_dependencies":3,"new_uncompiled":5}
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
 prefixes={"P196.FoldedDFAMonitor.Actual196ConcreteNativeTransducer":"Actual196StateRenaming.ConcreteNativeTransducer.","P196.FoldedDFAMonitor.Actual196NativeBadTraceConstruction":"Actual196StateRenaming.NativeBadTraceConstruction.","P196.FoldedDFAMonitor.Actual196NativeBadTraceClassification":"Actual196StateRenaming.NativeBadTraceClassification.","P196.FoldedDFAMonitor.Actual196ConcreteNativeNumericBridge":"Actual196StateRenaming.ConcreteNativeNumericBridge.","P196.FoldedDFAMonitor.Actual196ConcreteCatalogCoverage":"Actual196StateRenaming.ConcreteCatalogCoverage."}
 audit_counts={"P196.FoldedDFAMonitor.Actual196ConcreteNativeTransducer":10,"P196.FoldedDFAMonitor.Actual196NativeBadTraceConstruction":5,"P196.FoldedDFAMonitor.Actual196NativeBadTraceClassification":3,"P196.FoldedDFAMonitor.Actual196ConcreteNativeNumericBridge":9,"P196.FoldedDFAMonitor.Actual196ConcreteCatalogCoverage":4}
 markers={"P196.FoldedDFAMonitor.Actual196ConcreteNativeTransducer":"D64B_ACTUAL196_CONCRETE_NATIVE_TRANSDUCER01_COMPLETE","P196.FoldedDFAMonitor.Actual196NativeBadTraceConstruction":"D64B_ACTUAL196_NATIVE_BAD_TRACE_CONSTRUCTION01_COMPLETE","P196.FoldedDFAMonitor.Actual196NativeBadTraceClassification":"D64B_ACTUAL196_NATIVE_BAD_TRACE_CLASSIFICATION01_COMPLETE","P196.FoldedDFAMonitor.Actual196ConcreteNativeNumericBridge":"Actual196ConcreteNativeNumericBridge","P196.FoldedDFAMonitor.Actual196ConcreteCatalogCoverage":"D64B_ACTUAL196_CONCRETE_CATALOG_COVERAGE01_COMPLETE"}
 marker_forms={"P196.FoldedDFAMonitor.Actual196ConcreteNativeTransducer":"literal_check_string","P196.FoldedDFAMonitor.Actual196NativeBadTraceConstruction":"literal_check_string","P196.FoldedDFAMonitor.Actual196NativeBadTraceClassification":"literal_check_string","P196.FoldedDFAMonitor.Actual196ConcreteNativeNumericBridge":"literal_check_string","P196.FoldedDFAMonitor.Actual196ConcreteCatalogCoverage":"literal_IO_println"}
 assert p["module_marker_forms"]==marker_forms
 for name in fresh:
  text=source_bytes[name].decode();freshrow=p["sources"][name]
  raw_audits=re.findall(r"^#print axioms ([^\n]+)$",text,re.M)
  assert raw_audits==p["module_audit_spellings"][name]
  qualified_audits=[a if a.startswith(prefixes[name]) else prefixes[name]+a for a in raw_audits]
  assert qualified_audits==p["module_audits"][name]
  assert len(p["module_audits"][name])==len(set(p["module_audits"][name]))==audit_counts[name]
  assert all(a.startswith(prefixes[name]) for a in p["module_audits"][name])
  assert p["module_markers"][name]==[markers[name]]
  commands=re.findall(r"^#(eval|check) ([^\n]+)$",text,re.M)
  wanted=[("eval",'IO.println "'+markers[name]+'"')] if marker_forms[name]=="literal_IO_println" else [("check",'"'+markers[name]+'"')]
  assert commands==wanted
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
  assert packet["audit_spellings"]==p["module_audit_spellings"][name] and packet["audit_namespace"]+"."==prefixes[name]
  assert packet["markers"]==p["module_markers"][name]
 # Project only the three independently accepted parents from the preserved DFA8 index.
 authority=p["native_semantic_acceptance"]
 full_raw=(bundle/"history/dfa8_cache.json").read_bytes();exact(full_raw,authority["full_cache"]);full_index=json.loads(full_raw)
 outcome_raw=(bundle/"history/native_semantic_ci01/actual_outcome.json").read_bytes();exact(outcome_raw,authority["outcome"]);outcome=json.loads(outcome_raw)
 retained_raw=(bundle/"history/native_semantic_ci01/actual_retention.json").read_bytes();exact(retained_raw,authority["retention"]);retained=json.loads(retained_raw)
 actual_raw=(bundle/"history/native_semantic_ci01/actual_binding.json").read_bytes();exact(actual_raw,authority["actual"]);actual=json.loads(actual_raw)
 assert authority["candidate"]=="1a24ce8592df3b0aca7bb9789d6e86650fcf470b"
 assert authority["tree"]=="6f6bb5097867c041e52bd8eec397700eeedc017f"
 assert outcome["candidate"]==actual["candidate"]==authority["candidate"]
 assert outcome["run_id"]==actual["run_id"]==52220446605 and outcome["job_id"]==actual["job_id"]==161484863503
 assert actual["status"]=="PASS_EXACT_ACTUAL_PREFIX_BINDING" and actual["checks_passed"]==39 and actual["checks_failed"]==0
 assert actual["comparison_invocations"]==1 and actual["compiler_invocations"]==1
 assert actual["compiler_replays"]==actual["opaque_reads"]==0 and actual["canonical_acceptance"] is False
 assert outcome["status"]=="ACCEPTED_COMPLETE_FRESH_SCOPE" and outcome["compiler_invocations"]==1 and outcome["cached_dependencies"]==2
 assert outcome["dependency_rebuilds"]==outcome["retries"]==outcome["pack_reads_by_root"]==0
 assert outcome["failed"]==outcome["unattempted"]==actual["failed"]==actual["unattempted"]==[]
 assert same_pin(outcome["actual_binding"],authority["actual"]) and same_pin(retained["actual_binding"],authority["actual"])
 assert same_pin(retained["outcome"],authority["outcome"]) and retained["status"]=="FULL_ORIGINAL_AND_COMPILER_LOGS_RETAINED"
 assert retained["original_endpoint_requests"]==1 and retained["compiler_replays"]==0
 assert retained["envelope_fetched"] is False and retained["opaque_packs_fetched"] is False
 assert same_pin(outcome["original_consumed_once"],retained["original"])
 assert outcome["accepted"]==actual["accepted"] and len(outcome["accepted"])==1
 accepted=outcome["accepted"][0]
 assert accepted["module"]==semantic_module and same_pin(accepted["source"],p["sources"][semantic_module]["pin"])
 assert same_pin(accepted["object"],p["cached_objects"][semantic_module]["pin"])
 assert len(accepted["audits"])==6 and all(set(row["axioms"])<=set(p["allowed_axioms"]) for row in accepted["audits"])
 assert accepted["markers"]==["D64B_ACTUAL196_NATIVE_SEMANTIC_BRIDGE01_COMPLETE"] and accepted["original_Q_endpoints"]==0
 assert outcome["object_files"]==actual["object_files"]==retained["object_files"] and len(outcome["object_files"])==1
 packed_acceptance=outcome["object_files"][0]
 assert packed_acceptance["module"]==semantic_module and packed_acceptance["audit_passed"] is True and packed_acceptance["dependency_rebuild"] is False
 assert packed_acceptance["part"]==packed_acceptance["parts"]==1
 assert same_pin(packed_acceptance["record"]["pin"],index["packs"][2]["pin"])
 assert same_pin(packed_acceptance["source"],accepted["source"]) and same_pin(packed_acceptance["object"],accepted["object"])
 assert same_pin(packed_acceptance["compressed"],index["packs"][2]["compressed"])
 # The legacy cache schema name remains exact; its explicit counts are eight.
 assert full_index["schema"]=="d64b-five-checked-project-cache-index-v1"
 assert full_index["pack_count"]==full_index["selected_object_count"]==len(full_index["packs"])==len(full_index["objects"])==8
 positions=[0,1,5]
 assert p["selected_cache_positions"]==positions and same_pin(index["parent_cache"],identity(full_raw))
 assert index["objects"]==[full_index["objects"][position] for position in positions]
 assert index["packs"]==[full_index["packs"][position] for position in positions]
 for position,name in enumerate(checked):
  original=full_index["objects"][positions[position]];cached=p["cached_objects"][name]
  assert original["module"]==name and same_pin(original["source"],p["sources"][name]["pin"])
  assert same_pin(original["object"],cached["pin"])
  assert original["authority"]==cached["authority"]==p["cache_authority"][name]
  assert original["parts"]==cached["parts"]==[index["packs"][position]["file"]]
 assert p["parent_acceptance"]==p["cache_authority"] and p["accepted_parent_recompilation_authorized"] is False
 assert p["scope_qualifications"]["unselected_accepted_objects"]==5 and p["scope_qualifications"]["unselected_opaque_packs"]==5
 assert p["scope_qualifications"]["N20_search_authorized"] is False
 template_raw=(bundle/"history/native_semantic_ci01/ci_input.json").read_bytes();exact(template_raw,p["prior_runtime_template"]["input"]);template=json.loads(template_raw)
 template_peer_raw=(bundle/"history/native_semantic_ci01/runtime_peer.json").read_bytes();exact(template_peer_raw,p["prior_runtime_review"]);template_peer=json.loads(template_peer_raw)
 assert template_peer["status"].startswith("PASS") and template_peer["checks_passed"]==928 and template_peer["checks_failed"]==[]
 assert same_pin(template_peer["input"],identity(template_raw)) and same_pin(template_peer["owner_final"],p["prior_runtime_template"]["FINAL"])
 assert template["limits"]==p["limits"] and template["fresh_modules"]==[semantic_module]
 assert all(template["workflow_limits"][key]==p["workflow_limits"][key] for key in ["compile_step_minutes","job_minutes","toolchain_step_minutes"])
 assert template["cache_count"]==2 and template["cache_pack_count"]==2 and len(template["order"])==3
 for name in checked[:2]:
  assert template["sources"][name]==p["sources"][name] and template["cached_objects"][name]==p["cached_objects"][name]
  assert template["cache_authority"][name]==p["cache_authority"][name]
 assert template["sources"][semantic_module]["kind"]=="new_uncompiled" and p["sources"][semantic_module]["kind"]=="checked_dependency"
 assert same_pin(template["sources"][semantic_module]["pin"],p["sources"][semantic_module]["pin"])
 assert template["sources"][semantic_module]["relative_path"]==p["sources"][semantic_module]["relative_path"]
 assert template["sources"][semantic_module]["imports"]==p["sources"][semantic_module]["imports"]
 assert p["scope_qualifications"]["constructs_satisfying_table"] is False and p["scope_qualifications"]["actual196_solved"] is False
 # Bind the consumed CI02 history before applying the unchanged CI01 validator to its immutable input.
 current_input=p
 ci02_authority=p["native_batch_ci02_authority"];ci02_documents={};ci02_source_bytes=None
 assert set(ci02_authority["documents"])=={"input","FINAL","index","runtime_peer","actual","outcome","retention","source","source_peer","source_packet","source_authority","contract"}
 for label,document in ci02_authority["documents"].items():
  document_bytes=safe(bundle,document["file"]).read_bytes();exact(document_bytes,document["pin"])
  if label=="source":ci02_source_bytes=document_bytes
  else:ci02_documents[label]=json.loads(document_bytes)
 ci02_input=ci02_documents["input"]
 p=ci02_input
 # Preserve the failed CI01 as sole parent; accepted NativeSemanticBridge is an older cache authority.
 batch_authority=p["native_batch_ci01_authority"]
 assert p["proposed_base"]=={"commit":"8dd36ec674029e4749abeb4fc1160bb5357df761","tree":"e7c0473d3841630f9f38ac724d1a69e092415dce"}
 assert batch_authority["candidate"]==p["proposed_base"]["commit"] and batch_authority["tree"]==p["proposed_base"]["tree"]
 assert batch_authority["run_id"]==52270555673 and batch_authority["job_id"]==161646221794
 assert batch_authority["new_acceptances"]==batch_authority["new_objects"]==0
 assert batch_authority["original_status"]=="CONSUMED_ONCE_NEVER_REREQUEST"
 history_documents={}
 assert set(batch_authority["documents"])=={"input","FINAL","index","runtime_peer","actual","outcome","retention"}
 for label,document in batch_authority["documents"].items():
  document_bytes=safe(bundle,document["file"]).read_bytes();exact(document_bytes,document["pin"])
  history_documents[label]=json.loads(document_bytes)
 trace_record=batch_authority["selector_trace"];trace_bytes=safe(bundle,trace_record["file"]).read_bytes();exact(trace_bytes,trace_record["pin"])
 trace=json.loads(trace_bytes)
 assert trace["schema"]=="d64b-native-batch-ci01-typed-history-trace-v1"
 assert trace["documents"]==batch_authority["documents"] and trace["row_count"]==len(trace["rows"])==trace_record["rows"]==85
 for observation in trace["rows"]:
  observed=resolve(history_documents[observation["document"]],observation["selector"])
  kind=("null" if observed is None else "boolean" if isinstance(observed,bool) else "number" if isinstance(observed,(int,float)) else "array" if isinstance(observed,list) else "object" if isinstance(observed,dict) else "string" if isinstance(observed,str) else "unsupported")
  assert kind==observation["value_type"]
  assert json.dumps(observed,sort_keys=True,separators=(",",":"))==json.dumps(observation["expected"],sort_keys=True,separators=(",",":"))
 prior_batch=history_documents["input"];batch_actual=history_documents["actual"];batch_outcome=history_documents["outcome"];batch_retention=history_documents["retention"];batch_peer=history_documents["runtime_peer"]
 assert batch_actual["candidate"]==batch_outcome["candidate"]==p["proposed_base"]["commit"]
 assert batch_actual["checks_passed"]==59 and batch_actual["checks_failed"]==[]
 assert batch_actual["accepted"]==batch_outcome["accepted"]==[] and batch_outcome["new_objects"]==0
 assert batch_peer["status"].startswith("PASS") and batch_peer["checks_passed"]==2883 and batch_peer["checks_failed"]==[]
 assert same_pin(batch_peer["input"],batch_authority["prior_input"]) and same_pin(batch_peer["owner_final"],batch_authority["prior_FINAL"])
 assert same_pin(batch_outcome["actual"],batch_authority["actual"]) and same_pin(batch_retention["actual"],batch_authority["actual"])
 assert same_pin(batch_retention["outcome"],batch_authority["outcome"])
 assert same_pin(batch_outcome["selected_cache_unchanged"],identity((bundle/"cache_pack_index.json").read_bytes()))
 assert same_pin(batch_outcome["cache_unchanged"],identity(full_raw))
 assert prior_batch["cache_count"]==prior_batch["cache_pack_count"]==p["cache_count"]==3
 for name in checked:
  assert prior_batch["sources"][name]==p["sources"][name]
  assert prior_batch["cached_objects"][name]==p["cached_objects"][name] and prior_batch["cache_authority"][name]==p["cache_authority"][name]
 coverage_module="P196.FoldedDFAMonitor.Actual196ConcreteCatalogCoverage"
 assert len(batch_outcome["failed"])==1 and batch_outcome["failed"][0]["module"]==coverage_module
 assert same_pin(batch_outcome["failed"][0]["source"],prior_batch["sources"][coverage_module]["pin"])
 assert same_pin(batch_authority["failed_coverage_source"],prior_batch["sources"][coverage_module]["pin"])
 assert not same_pin(prior_batch["sources"][coverage_module]["pin"],p["sources"][coverage_module]["pin"])
 assert batch_actual["unattempted"]==batch_outcome["unattempted"]==batch_authority["unattempted_unchanged"]==fresh[:2]
 for name in fresh[:2]:assert prior_batch["sources"][name]==p["sources"][name]
 assert batch_retention["original_requests"]==1 and batch_retention["prior_originals_replayed"]==batch_retention["prior_comparisons_replayed"]==0
 assert same_pin(batch_retention["original"],batch_outcome["original"]) and same_pin(batch_outcome["original"],batch_authority["original_consumed_once"])
 assert p["scope_qualifications"]["all_five_fresh_sources_are_kernel_pending"] is True
 # Restore the current input; only the reviewed Native03 source replaces the rejected CI02 leaf.
 p=current_input
 assert p["proposed_base"]=={"commit":"0f6f8f28b8538428bfab21a672fec4cb59dbf0ce","tree":"01557d517537ed8fb489fc4f8360b028640e1199"}
 assert ci02_authority["candidate"]==p["proposed_base"]["commit"] and ci02_authority["tree"]==p["proposed_base"]["tree"]
 assert ci02_authority["run_id"]==52289424077 and ci02_authority["job_id"]==161709010401
 assert ci02_authority["new_acceptances"]==ci02_authority["new_objects"]==ci02_authority["new_packs"]==0
 assert ci02_authority["original_status"]=="CONSUMED_ONCE_NEVER_REPLAY"
 current_trace_record=ci02_authority["selector_trace"]
 current_trace_bytes=safe(bundle,current_trace_record["file"]).read_bytes();exact(current_trace_bytes,current_trace_record["pin"])
 current_trace=json.loads(current_trace_bytes)
 assert current_trace["schema"]=="d64b-native-batch-ci02-typed-history-trace-v1"
 assert current_trace["documents"]==ci02_authority["documents"] and current_trace["row_count"]==len(current_trace["rows"])==current_trace_record["rows"]==86
 for observation in current_trace["rows"]:
  observed=resolve(ci02_documents[observation["document"]],observation["selector"])
  kind=("null" if observed is None else "boolean" if isinstance(observed,bool) else "number" if isinstance(observed,(int,float)) else "array" if isinstance(observed,list) else "object" if isinstance(observed,dict) else "string" if isinstance(observed,str) else "unsupported")
  assert kind==observation["value_type"]
  assert json.dumps(observed,sort_keys=True,separators=(",",":"))==json.dumps(observation["expected"],sort_keys=True,separators=(",",":"))
 ci02_actual=ci02_documents["actual"];ci02_outcome=ci02_documents["outcome"];ci02_retention=ci02_documents["retention"];ci02_peer=ci02_documents["runtime_peer"]
 assert ci02_actual["candidate"]==ci02_outcome["candidate"]==ci02_retention["candidate"]==ci02_authority["candidate"]
 assert ci02_outcome["tree"]==ci02_authority["tree"]
 assert ci02_actual["status"]=="PASS" and ci02_actual["checks_passed"]==61 and ci02_actual["checks_failed"]==[]
 assert ci02_actual["comparison_invocations"]==1 and ci02_actual["actual_compiler_invocations"]==1
 assert ci02_actual["compiler_invocations_by_observer"]==ci02_actual["original_endpoint_requests_by_observer"]==ci02_actual["opaque_reads"]==0
 assert ci02_outcome["status"]=="FAILED_FIRST_FRESH_SOURCE_NO_NEW_ACCEPTANCE"
 assert ci02_outcome["accepted"]==ci02_actual["accepted"]==[]
 assert ci02_outcome["new_objects"]==ci02_outcome["new_packs"]==ci02_outcome["new_qualified_audits"]==0
 assert ci02_outcome["cached_dependencies"]==ci02_actual["cached_dependencies"]==3
 assert ci02_outcome["compiler_invocations"]==1 and ci02_outcome["unattempted"]==ci02_actual["unattempted"]==ci02_authority["unattempted_unchanged"]==fresh[1:]
 native_module=fresh[0]
 assert len(ci02_outcome["failed"])==1 and ci02_outcome["failed"]==ci02_actual["failed"]
 assert ci02_outcome["failed"][0]["module"]==native_module and ci02_outcome["failed"][0]["returncode"]==1
 assert same_pin(ci02_outcome["failed"][0]["source"],ci02_input["sources"][native_module]["pin"])
 assert same_pin(ci02_authority["failed_native_source"],ci02_input["sources"][native_module]["pin"])
 assert same_pin(identity(ci02_source_bytes),ci02_authority["failed_native_source"])
 assert ci02_documents["source_packet"]["source_body"].encode()==ci02_source_bytes
 assert ci02_retention["preserved_failure"] is True and ci02_retention["no_cache_append"] is True
 assert ci02_retention["raw_output_preservation"]==ci02_retention["object_files"]==[]
 assert ci02_retention["original_endpoint_requests"]==1 and ci02_retention["original_replays_authorized"] is False
 assert ci02_retention["actual_comparison_invocations"]==1 and ci02_retention["actual_comparison_replays"]==ci02_retention["opaque_reads"]==0
 assert same_pin(ci02_outcome["actual"],ci02_authority["actual"]) and same_pin(ci02_retention["actual"],ci02_authority["actual"])
 assert same_pin(ci02_retention["outcome"],ci02_authority["outcome"])
 assert same_pin(ci02_outcome["original"],ci02_retention["original"]) and same_pin(ci02_outcome["original"],ci02_authority["original_consumed_once"])
 assert same_pin(ci02_outcome["cache_unchanged"]["selected3"],identity((bundle/"cache_pack_index.json").read_bytes()))
 assert same_pin(ci02_outcome["cache_unchanged"]["global_DFA8"],identity(full_raw))
 assert ci02_peer["status"].startswith("PASS") and ci02_peer["checks_passed"]==2681 and ci02_peer["checks_failed"]==[]
 assert same_pin(ci02_peer["input"],ci02_authority["prior_input"]) and same_pin(ci02_peer["owner_final"],ci02_authority["prior_FINAL"])
 assert same_pin(ci02_peer["index"],ci02_authority["prior_index"])
 assert p["current_runtime_baseline"]["checks_reused"]==2681 and p["current_runtime_baseline"]["actual_checks_reused"]==61
 assert same_pin(p["current_runtime_baseline"]["peer"],ci02_authority["prior_runtime_peer"])
 assert ci02_input["order"]==p["order"] and ci02_input["fresh_modules"]==p["fresh_modules"]
 assert ci02_input["cached_objects"]==p["cached_objects"] and ci02_input["cache_authority"]==p["cache_authority"]
 assert ci02_input["limits"]==p["limits"] and ci02_input["workflow_limits"]==p["workflow_limits"]
 for name in checked+fresh[1:]:assert ci02_input["sources"][name]==p["sources"][name]
 old_native=dict(ci02_input["sources"][native_module]);new_native=dict(p["sources"][native_module])
 old_native.pop("pin");new_native.pop("pin")
 assert old_native==new_native and not same_pin(ci02_input["sources"][native_module]["pin"],p["sources"][native_module]["pin"])
 native_peer=json.loads(safe(bundle,p["source_review_contracts"][native_module]["file"]).read_bytes())
 assert native_peer["source_review_passed"] is True and native_peer["independent_source_review_passed"] is True
 assert native_peer["checks_passed"]==385 and native_peer["checks_failed"]==[] and native_peer["source_compiled"] is False
 native_repair=json.loads((bundle/"source_packets/native_repair03.json").read_bytes())
 assert same_pin(native_repair["source"],p["sources"][native_module]["pin"]) and native_repair["source_body"].encode()==source_bytes[native_module]
 assert same_pin(native_peer["old_failed_source"],ci02_authority["failed_native_source"])
 assert same_pin(native_repair["current_actual"]["review"]["pin"],ci02_authority["actual"])
 assert same_pin(native_peer["source_packet"],p["controls"]["source_packets/native_repair03.json"])
 assert same_pin(expected["source_peers"][native_module],p["source_review_contracts"][native_module]["pin"])
 assert expected["native_batch_ci02_authority"]==p["native_batch_ci02_authority"]
 assert same_pin(p["source_packets"][native_module]["original_packet"],p["controls"]["source_packets/native_repair03.json"])
 assert p["source_packets"][native_module]["original_file"]=="source_packets/native_repair03.json"
 restored_objects={};restoration_rows=[]
 assert [r["module"] for r in index["packs"]]==checked
 assert [r["module"] for r in index["objects"]]==checked
 for position,name in enumerate(checked):
  pack_row=index["packs"][position];object_row=index["objects"][position]
  cached=p["cached_objects"][name];srow=p["sources"][name];authority=p["cache_authority"][name]
  accepted_pack=full_index["packs"][positions[position]]["pin"]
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
 assert release["compiler_invocations"]==5 and release["dependency_rebuilds"]==release["retries"]==release["solver_calls"]==0
 assert release["limits"]==p["limits"] and release["sole_parent"]==p["proposed_base"]["commit"]
 assert release["cached_dependencies"]==3 and release["cache_packs"]==3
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
 put(work/"preflight.json",{"status":"PASS_PORTABLE_CONCRETE_NATIVE_BATCH_CONTEXT","case_id":CASE,"ci":meta,"input":identity(raw),"root_release":identity(release_raw),"runtime_peer":identity(runtime_raw),"source_peers":peer_pins,"compiler_executable":identity(compiler.read_bytes()),"toolchain_archive":observed_archive,"source_count":8,"cache_count":3,"pack_count":3,"fresh_modules":fresh,"limits":p["limits"],"compiler_invocations":0,"dependency_rebuilds":0,"solver_calls":0,"original_operations":0,"project_cache_availability_claim":True})
 return p,cache,work/"sources",work/"build",work/"run"
