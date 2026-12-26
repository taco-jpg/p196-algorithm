#!/usr/bin/env python3
"""Build inactive native627 control data without importing any project executable."""
from pathlib import Path
import copy, hashlib, json, re, ast
ROOT=Path(__file__).resolve().parents[2]
BASE=ROOT/"native624/controls"
NEW=ROOT/"native627/controls"
PROVIDER=ROOT/"native627/provider"
PREP=ROOT/"native627/preparation"
NEW.mkdir(parents=True,exist_ok=True)
def raw(p): return p.read_bytes()
def read(p): return json.loads(raw(p))
def enc(o): return (json.dumps(o,indent=2)+"\n").encode()
def sha(b): return hashlib.sha256(b).hexdigest()
def git(b): return hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()
def pin(b): return {"sha256":sha(b),"git_blob":git(b),"bytes":len(b)}
def write(name,b):
 p=NEW/name;p.parent.mkdir(parents=True,exist_ok=True);p.write_bytes(b);return pin(b)
oldplan=read(BASE/"target_plan.json")
core_bytes=raw(PROVIDER/"core626.json");core=json.loads(core_bytes)
accepted_bytes=raw(PROVIDER/"original624_acceptance.json");acceptance=json.loads(accepted_bytes)
spec_bytes=raw(PROVIDER/"copy624_spec.json");spec=json.loads(spec_bytes)
selection=read(PROVIDER/"selected291_pairs.json")
provider_code=raw(PROVIDER/"copy_original624_selected291.py")
repair=raw(ROOT/"trailing_pairs_repair89d/RootEightPhaseFortyThreeThreeTrailingPairs.lean")
peer_bytes=raw(ROOT/"trailing_pairs_repair89d_cap_peer/review.json");peer=json.loads(peer_bytes)
assert sha(peer_bytes)=="32a63a0d0820d27787585c37e091584afc7a83efd2bb4259c76394d0f11f3af4"
assert peer["decision"]=="PASS_SOURCE_ONLY_REPAIR_UNCOMPILED"
assert peer["current_source"]["sha256"]==sha(repair)=="fe300fd4fa623a20b4cb59e1cb044d81856d90f19ac1b282ac8ad93f1c5f2fdb"
targets=copy.deepcopy(oldplan["targets"][3:]);first=targets[0];old_review=copy.deepcopy(first["source_review"])
first.update(source_sha256=sha(repair),source_git_blob=git(repair),source_bytes=len(repair))
first["source_review"]={"path":"adopted_peers/target_01_repair_cap_peer.json",**pin(peer_bytes),
 "status":"COMPLETE_CAP98_PROOF_DELTA_REVIEW_ADOPTED_SOURCE_ONLY","new_gate_native_status":"PENDING_FIRST_EXECUTION_OF_REPAIRED_FE300F",
 "checks":98,"complete_report_read":True,"prior_full_source_review":old_review,
 "prior_failed_source":{"source_sha256":"89d47f59385f37cb475d896e4d012e6cf99ee8c09f33ca9ab515c9b070f65c31",
 "source_git_blob":"004706e02b2403e4d888966774e12c8fb8afbb45","original_run":51994212083,"position":4,
 "compile_status":"INTERNAL_PANIC_OUT_OF_MEMORY","checker_status":"UNSTARTED","accepted":False,"original_log":"CLOSED_NO_REACQUISITION"}}
assert targets[1:]==oldplan["targets"][4:]
assert len(targets)==27 and sum(len(t["expected_audits"]) for t in targets)==109
assert sum(t["source_bytes"] for t in targets)==355404
accepted={p["module"]:(i+1,p) for i,p in enumerate(core["pairs"])}
pending={t["module"]:t for t in targets};seen=set();selected_modules=set()
def visit(m):
 if not m.startswith("P196.") or m in seen:return
 seen.add(m)
 if m in pending:
  for d in pending[m]["direct_imports"]:visit(d)
 else:
  assert m in accepted,m
  selected_modules.add(m)
  for d in accepted[m][1]["imports"]:visit(d)
for t in targets:visit(t["module"])
pairs=[dict(ordinal=i,**p) for i,p in accepted.values() if p["module"] in selected_modules]
assert len(pairs)==291 and selected_modules=={p["module"] for p in selection}
assert all(p in pairs for p in read(BASE/"accepted288_closure.json")["pairs"])
closure={"schema":"p196-exact-native627-accepted-closure/v1","accepted_count":626,"count":291,"maximum_ordinal":626,
 "core_sha256":sha(core_bytes),"core_git_blob":"1f529a084fdce9aa3810df70e3900898cb828e0b","targets":[t["module"] for t in targets],"pairs":pairs,
 "scope":"Exact accepted transitive closure of repaired old624 target4 followed by unchanged old5-30.",
 "recovery_note":"All old288 tuples are literal; accepted624-626 are the only additions and are never new compiler/checker targets."}
closure_pin=write("accepted291_closure.json",enc(closure))
write("core626.json",core_bytes)
write("adopted_authority/current_native_acceptance.json",accepted_bytes)
write("adopted_peers/target_01_repair_cap_peer.json",peer_bytes)
write("adopted_peers/native624_complete_tail_peer.json",raw(ROOT/"native624_tail_peer/review.json"))
write("adopted_peers/old5_to33_reuse_bindings.json",raw(BASE/"adopted_peers/old5_to33_reuse_bindings.json"))
write("history/failed89d_source.lean.txt",raw(ROOT/"trailing_pairs_repair89d/history/RootEightPhaseFortyThreeThreeTrailingPairs_failed89d.lean"))
write("history/repair_full_inverse.json",raw(ROOT/"trailing_pairs_repair89d/proof_delta.json"))
write("history/repair_failure_evidence.json",raw(ROOT/"trailing_pairs_repair89d/failure_evidence.json"))
for name in ["target_plan.json","controls_manifest.json"]:
 write("history/original624_"+name,raw(BASE/name))
write("inherited60_workflow_inventory.json",raw(PREP/"inherited60_workflow_inventory.json"))
for t in targets:
 data=repair if t is first else raw(BASE/t["source_file"])
 assert sha(data)==t["source_sha256"] and len(data)==t["source_bytes"]
 write(t["source_file"],data)
unchanged_names=["historical_inventory_downloader.py","install_runtime36.py","trusted_build.py","validate_static.py","integrity_helpers.js","action_pins.json"]
for name in unchanged_names:write(name,raw(BASE/name))
provider_names=list(spec["input_pins"])+["copy624_spec.json","copy_original624_selected291.py"]
provider_inputs={"schema":"p196-native627-original624-provider-inputs/v1","provider_commit":None,
 "provider_prefix":"research/checkpoints/ffba-left-tail-verified52/original624-selected291-byte-provider-20261223",
 "provider_identity_status":"INACTIVE_EXACT_LOCAL_PACKET_ROOT_PUBLICATION_PENDING",
 "files":[{"path":n,**pin(raw(PROVIDER/n))} for n in sorted(provider_names)],
 "python_asts":["copy_original624_selected291.py","historical_inventory_downloader.py"],"payload_calls":0}
provider_input_pin=write("provider_inputs/original624.json",enc(provider_inputs))
catalog={"schema":"p196-native627-single-provider-catalog/v1","historical_provider_authorities":{"original624":626},
 "current_tuple_authority":{"accepted_count":626,"core_sha256":sha(core_bytes),"core_git_blob":"1f529a084fdce9aa3810df70e3900898cb828e0b"},
 "union_pairs":291,"selected_pairs":291,"excluded_superset_modules":[],"providers":{"original624":selection}}
catalog_pin=write("provider_catalog.json",enc(catalog))
provider=copy.deepcopy(oldplan["providers"][0])
provider.update(id="original624",packet_directory="original624-selected291-byte-provider-20261223",commit=None,
 script="copy_original624_selected291.py",script_sha256=sha(provider_code),receipt_file="copy624_receipt.json",
 members_file="selected291_members.json",members_sha256_field="selected291_manifest_sha256",
 pairs=291,bytes=180314958,runtime_archive=spec["auxiliary_runtime_archive"],
 input_manifest_file="provider_inputs/original624.json",input_manifest_sha256=provider_input_pin["sha256"],
 source_identity={**pin(provider_code),"publication":"INACTIVE_LOCAL_PACKET_ROOT_PUBLICATION_PENDING"})
expected={k.replace("core623","core626").replace("original621","original624"):v for k,v in provider["receipt_expected"].items()}
expected.update(schema="p196-original624-selected291-byte-copy-receipt/v1",
 status="PASS_BYTE_COPY_ORIGINAL624_SELECTED291_AND_RUNTIME_ONLY",provider_authority_count=626,
 artifact_id=17929338815,artifact_run_id=51994212083,artifact_head=spec["original"]["head"],
 expected_zip_sha256=spec["artifact"]["sha256"],actual_zip_sha256=spec["artifact"]["sha256"],
 expected_zip_bytes=3864514010,core626_sha256=sha(core_bytes),copy_spec_sha256=sha(spec_bytes),
 copied_pairs=291,copied_source_files=291,copied_object_files=291,selected_pair_bytes=180314958,
 selected_bytes=740731536,opened_archive_member_bodies=583)
provider["receipt_expected"]=expected
provider["peer"]={"status":"INDEPENDENT_CAP_PROVIDER_CONTROL_REVIEW_REQUIRED_BEFORE_ROOT_ACTIVATION",
 "prior_full_native624_tail_peer":{"path":"adopted_peers/native624_complete_tail_peer.json",
 **pin(raw(ROOT/"native624_tail_peer/review.json")),"checks":4772,"executed_baseline":True},
 "prior_source_preserved":True,"current_subject_review_recorded_outside_executable_plan":True}
plan=copy.deepcopy(oldplan)
plan.update(schema="p196-native627-ordered-new-target-plan/v1",status="INACTIVE_FIXED27_ROOT_REVIEW_AND_ACTIVATION_REQUIRED",
 accepted_catalog_unchanged=626,targets=targets,providers=[provider],activation_branch="ci/ffba-trailing-pairs-repair627-20261223")
plan["authority"]={"core_sha256":sha(core_bytes),"core_git_blob":"1f529a084fdce9aa3810df70e3900898cb828e0b",
 "core_file_in_packet":"core626.json","closure_file":"accepted291_closure.json",
 "closure_git_blob":closure_pin["git_blob"],"closure_sha256":closure_pin["sha256"],"closure_original_context":626,
 "current626_tuple_identity_verified":True,"accepted_pairs":291,"maximum_ordinal":626,
 "current_native_acceptance_commit":"238a5e9cad1db341451d61f21ddc8104d716f6c1",
 "current_native_acceptance_file":"adopted_authority/current_native_acceptance.json",
 "current_native_acceptance_sha256":sha(accepted_bytes),"current_assessment_reexecuted":False}
plan["provider_catalog"]={"file":"provider_catalog.json","sha256":catalog_pin["sha256"],"pairs":291,"selected_pairs":291,
 "excluded_pairs":0,"selected_bytes":180314958,"all_provider_output_bytes":740731536,
 "coverage":{"original624":{"available":291,"selected":291,"pair_bytes":180314958,"runtime_zip_bytes":560416578}},
 "selection_rule":"Exact291 accepted626 tuples: old288 plus three accepted original624 results. Runtime ZIP is separate, never a Lean target."}
plan["runtime"]["transport"]={"kind":"ORIGINAL624_PROVIDER_SAVED_RUNTIME_ZIP","provider_id":"original624",
 "archive_relative":"runtime/P196_Completion36_Runtime_51818078399.zip","transport_artifact_id":17929338815,
 "transport_zip_sha256":spec["artifact"]["sha256"],"additional_downloads":0}
plan["builder"]["invocation_count"]=27
plan["builder"]["invocation_scope"]="Each of27 new targets once: repaired old624 target4 then literal old5-30. Stop on first failed or incomplete original."
plan["paths"]={"base_environment":"RUNNER_TEMP","preflight_work_child":"p196_native627_preflight",
 "provider_work_children":{"original624":"p196_native627_original624_copy291"},
 "runtime_work_child":"p196_native627_runtime36_restore","new_target_work_child":"p196_native627_trailing_pairs_remaining",
 "accepted_staging":"lean","fresh_each":True,"separate_provider_roots":True}
plan["result_rules"]=[
 "Copy only582 accepted source/object bodies plus pinned runtime ZIP from original624. Original logs stay closed.",
 "Stage exact291 accepted inputs. Never pass an accepted module as a compiler/checker target.",
 "Run repairedfe300f then literal old624 targets5-30 once, with original compile, same-object checker and109 audits.",
 "Preserve receipts, snapshots, objects, logs, partial state and successful prefix. Stop at first failure; no retry or catalog append.",
 "Rehash291 inputs,27 sources, tools and predecessors around every target; bind provider receipt,582 files and runtime ZIP before/after.",
 "Project full originals, receipt identities, plan/core/closure/catalog hashes, tools, actual post-binding flags and original_result.json SHA.",
 "No new head7 research source, accepted proof replay or global P196 claim."]
plan["reuse_history"]={"executed_baseline_candidate":"1dab08287d846de6d5e32665ffb211034b12651f",
 "baseline_plan_sha256":sha(raw(BASE/"target_plan.json")),"current626_publication":"238a5e9cad1db341451d61f21ddc8104d716f6c1",
 "successful_old_prefix_reused_without_replay":[624,625,626],"failed89d_preserved":True,
 "all_resources_literal":True,"independent_cap98_repair_adopted":True}
plan["scope_revision"]={"old_targets":30,"old_audits":117,"old_inputs":288,"new_targets":27,"new_audits":109,"new_inputs":291,
 "first_source_replaced":"89d47_to_fe300f","old5_to30_target_records_literal":True,"additional_head7_sources":0,
 "proposed_parent":"e3a511a24823bbaffd50ca246aa4715efa0793e9"}
plan_pin=write("target_plan.json",enc(plan))
write("source_selection.json",enc({"schema":"p196-native627-fixed-source-selection/v1","current_accepted_count":626,
 "source_native_status":"PENDING_NEW_ORIGINAL","final_target":targets[-1]["module"],"target_count":27,"expected_audits":109,
 "source_bytes":355404,"accepted_input_count":291,"ordered_targets":targets,"source_additions_after_freeze":False,
 "old5_to30_target_records_literal":True,"accepted_prefix_replayed":False}))
write("runtime_provider_metadata.json",enc({"schema":"p196-native627-saved-runtime-provider-metadata/v1",
 "runtime":plan["runtime"],"transport":plan["runtime"]["transport"],"runtime_sources_unchanged":True,"executed":False}))
execution_deltas=[]
def transform(name, literal_pairs, numeric=None):
 old=(BASE/name).read_text();new=old;steps=[]
 for before,after in literal_pairs:
  positions=[m.start() for m in re.finditer(re.escape(before),new)]
  if positions:
   after_positions=[p+i*(len(after)-len(before)) for i,p in enumerate(positions)]
   new=new.replace(before,after)
   steps.append({"kind":"literal","before":before,"after":after,"count":len(positions),"positions_after":after_positions})
 if numeric:
  mapping={str(k):str(v) for k,v in numeric.items()}
  pattern=r"\b(?:"+"|".join(sorted(mapping,key=len,reverse=True))+r")\b"
  matches=[];shift=0
  def sub_number(match):
   nonlocal shift
   before=match.group(0);after=mapping[before]
   matches.append({"before":before,"after":after,"position_after":match.start()+shift})
   shift+=len(after)-len(before)
   return after
  new=re.sub(pattern,sub_number,new)
  steps.append({"kind":"simultaneous_integer_tokens","mapping":mapping,"matches":matches})
 inverse=new
 for step in reversed(steps):
  replacements=([{"before":step["before"],"after":step["after"],"position_after":p} for p in step["positions_after"]]
                if step["kind"]=="literal" else step["matches"])
  for item in reversed(replacements):
   p=item["position_after"];after=item["after"]
   assert inverse[p:p+len(after)]==after,name+" inverse span"
   inverse=inverse[:p]+item["before"]+inverse[p+len(after):]
 assert inverse==old,name+" whole inverse"
 write("history/original624_"+name+".txt",old.encode())
 execution_deltas.append({"path":name,"old":pin(old.encode()),"new":pin(new.encode()),"stages":steps,
                          "offset_units":"Unicode code points in the text after the recorded stage","whole_inverse_exact":True})
 return new
common=[
 (oldplan["authority"]["core_sha256"],sha(core_bytes)),
 (sha(raw(BASE/"target_plan.json")),plan_pin["sha256"]),
 ("native624","native627"),("original621","original624"),("copy621","copy624"),("core623","core626"),
 ("Original621","Original624"),("ORIGINAL621_PROVIDER_SAVED_RUNTIME_ZIP","ORIGINAL624_PROVIDER_SAVED_RUNTIME_ZIP"),
 ("PASS_30","PASS_27"),("Incomplete30","Incomplete27"),
 ("_and30_sources","_and27_sources"),("all288","all291"),("selected288","selected291"),("SELECTED288","SELECTED291"),
 ("Selected288","Selected291"),("run30","run27"),("Exact30","Exact27"),("and117","and109"),("exact30-target","exact27-target")]
for name in ["run_new_targets.py","restore_runtime36.py"]:
 code=transform(name,common,{623:626,288:291,30:27,117:109,173040532:180314958,576:582,17926018862:17929338815})
 ast.parse(code);write(name,code.encode())
# The executable manifest includes every actual runtime input; no evidence file
# is mislabeled unchanged. The workflow is bound after this manifest is final.
execution_names=["accepted291_closure.json","action_pins.json","adopted_authority/current_native_acceptance.json",
 "core626.json","historical_inventory_downloader.py","install_runtime36.py","integrity_helpers.js",
 "provider_catalog.json","provider_inputs/original624.json","restore_runtime36.py","run_new_targets.py",
 "runtime_provider_metadata.json","source_selection.json","target_plan.json","trusted_build.py","validate_static.py"]
execution_names += [t["source_file"] for t in targets]
manifest={"schema":"p196-native627-runtime-controls-manifest/v1","status":"INACTIVE_FIXED27_PROVIDER_AND_CONTROL_REVIEW_REQUIRED",
 "files":[{"path":n,"sha256":sha(raw(NEW/n)),"bytes":len(raw(NEW/n))} for n in sorted(execution_names)],
 "python_asts":["run_new_targets.py","restore_runtime36.py","validate_static.py","trusted_build.py",
                "install_runtime36.py","historical_inventory_downloader.py"],
 "provider_input_manifests":["provider_inputs/original624.json"],
 "compiler_calls":0,"checker_calls":0,"provider_calls":0,"ref_actions":0}
manifest_pin=write("controls_manifest.json",enc(manifest))
workflow_pairs=[
 ("ci/ffba-three-same-j-repair624-20261223",plan["activation_branch"]),
 ("native624-three-same-j-runtime-controls-20261223","native627-trailing-pairs-runtime-controls-20261223"),
 ("original621-selected288-byte-provider-20261223","original624-selected291-byte-provider-20261223"),
 ("p196_native624_three_same_j_remaining","p196_native627_trailing_pairs_remaining"),
 ("p196_native624_original621_copy288","p196_native627_original624_copy291"),
 ("native624","native627"),("original621","original624"),("copy621","copy624"),
 ("selected288","selected291"),("exact288","exact291"),("Run30","Run27"),
 ("three-same-j","trailing-pairs"),("three-same-J","trailing-pairs"),
 (sha(raw(BASE/"controls_manifest.json")),manifest_pin["sha256"])]
workflow=transform("workflow.template.yml.txt",workflow_pairs)
write("workflow.template.yml.txt",workflow.encode())
write("complete_execution_inverse.json",enc({"schema":"p196-native627-whole-execution-inverse/v1",
 "baseline_candidate":"1dab08287d846de6d5e32665ffb211034b12651f","baseline_workflow_git":"d6e7c41a2f12a4141b54a70dc41bea20425969a8",
 "files":execution_deltas,"unchanged_files":[{"path":n,**pin(raw(BASE/n))} for n in unchanged_names],
 "resource_object_literal":plan["resources"]==oldplan["resources"],"executed":False}))
write("control_delta.json",enc({"schema":"p196-native627-control-delta/v1","baseline":"ACTUAL_EXECUTED_NATIVE624",
 "baseline_candidate":"1dab08287d846de6d5e32665ffb211034b12651f","current_authority":626,
 "accepted_unchanged_old_tuples":288,"new_accepted_prefix":[624,625,626],"selected_pairs":291,
 "target_count":27,"audits":109,"source_bytes":355404,"old5_to30_records_literal":True,
 "first_target_repair":{"source":pin(repair),"peer":pin(peer_bytes),"checks":98,"whole_inverse":"history/repair_full_inverse.json"},
 "provider":{"id":"original624","source":pin(provider_code),"spec":pin(spec_bytes),"whole_inverse":"../provider/source_delta.json"},
 "unchanged_files":[{"path":n,**pin(raw(BASE/n))} for n in unchanged_names],
 "execution_changes":"Only fixed cohort, source/authority/provider pins, receipt labels and fresh work/branch names. No native mechanism or resource policy changes.",
 "actual_sparse_checkout_siblings":["native627-trailing-pairs-runtime-controls-20261223","original624-selected291-byte-provider-20261223"],
 "inherited_workflows":{"count":60,"identity_inventory":"inherited60_workflow_inventory.json",
 "new_workflow_path":".github/workflows/ffba-trailing-pairs-native627.yml","final_candidate_trigger_review_owner":"Root"},
 "resource_guard_changes":0,"downloads":0,"compiler":0,"checker":0,"original_log_reads":0,"ref_actions":0}))
write("README.md",b"# Native627 inactive continuation\n\nCurrent authority626; exact291 accepted inputs; 27 new targets and109 audits. The first target is proof-only repairedfe300f. Old624 targets5-30 remain literal. The three accepted original624 successes are reused as inputs and never recompiled.\n\nThe single original624 byte provider selects582 proof files plus the exact saved runtime ZIP. Its explicit artifact-specific expanded bound is3,864,514,010 bytes. The unchanged memory/time guards, installer, trusted builder, downloader and preflight remain bound. This packet has no activation, provider or native execution authority.\n\nThe complete original624 workflow was read at its executed commit and has compression-level0. All60 inherited workflow identities are retained. Root owns final candidate binding, trigger exclusions, branch reservation, activation and original intake. The independent Cap98 proof-delta review is included; the separate provider/control review must be adopted before activation.\n")
print(json.dumps({"plan":plan_pin,"closure":closure_pin,"manifest":manifest_pin,
 "targets":27,"audits":109,"accepted":291,"source_bytes":355404,"provider":pin(provider_code),
 "changed_execution_files":len(execution_deltas),"execution":"DATA_ONLY_NO_CONTROL_IMPORT"}))
