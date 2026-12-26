#!/usr/bin/env python3
"""Seal text-only native627 preparation. No provider or proof execution."""
from pathlib import Path
import hashlib,json,shutil
ROOT=Path(__file__).resolve().parents[2]
BASE=ROOT/"native627"
PREP=BASE/"preparation"
PREFIX="research/checkpoints/ffba-left-tail-verified52"
SECTIONS={"provider":PREFIX+"/original624-selected291-byte-provider-20261223",
          "controls":PREFIX+"/native627-trailing-pairs-runtime-controls-20261223",
          "preparation":PREFIX+"/native627-author-preparation-20261223"}
def ident(b):
 return {"bytes":len(b),"sha256":hashlib.sha256(b).hexdigest(),
         "computed_git_blob":hashlib.sha1(b"blob "+str(len(b)).encode()+b"\0"+b).hexdigest()}
def save(path,value):
 text=json.dumps(value,indent=2)+"\n";path.write_text(text);assert path.read_text()==text
def read(name):return json.loads((BASE/name).read_text())
validation=read("preparation/author_validation.json")
assert validation["status"]=="PASS" and not validation["failed"]
plan=read("controls/target_plan.json")
preview=ROOT/"native627_sparse_checkout_preview"
assert not preview.exists(),"Use a fresh text-only preview directory"
pbase=preview/PREFIX
preview_rows=[]
for section in ("provider","controls"):
 dest=pbase/Path(SECTIONS[section]).name
 for p in sorted((BASE/section).rglob("*")):
  if not p.is_file():continue
  relative=p.relative_to(BASE/section)
  q=dest/relative;q.parent.mkdir(parents=True,exist_ok=True)
  blob=p.read_bytes();q.write_bytes(blob);assert q.read_bytes()==blob
  preview_rows.append({"section":section,"path":str(relative),**ident(blob)})
controls=pbase/Path(SECTIONS["controls"]).name
attached=controls.parent/plan["providers"][0]["packet_directory"]
assert attached==pbase/Path(SECTIONS["provider"]).name
inputs=read("controls/"+plan["providers"][0]["input_manifest_file"])
for row in inputs["files"]:
 blob=(attached/row["path"]).read_bytes()
 assert len(blob)==row["bytes"] and ident(blob)["sha256"]==row["sha256"]
save(PREP/"sparse_checkout_attachment_readback.json",{
 "schema":"p196-native627-text-only-sparse-checkout-attachment/v1","status":"PASS",
 "preview_root":str(preview),"provider_resolved_from_actual_control_sibling":str(attached),
 "verified_text_files":len(preview_rows),"files":preview_rows,
 "provider_manifest_files":len(inputs["files"]),
 "subject_import_or_execution":False,"workflow_activated":False,
 "final_candidate_tree_authentication":"Root-owned; this local preview is not a Git candidate."})
save(PREP/"current_candidate_parent.json",{
 "schema":"p196-native627-current-owner-candidate-parent/v1",
 "parent":"8e3f25244dc76f673518143e9bf99d45d92d9d40",
 "tree":"18057429e56778b7c59a165c7dbacb65c702c05a",
 "sole_parent":"e3a511a24823bbaffd50ca246aa4715efa0793e9",
 "owner_report":"Root reports all15 research-checkpoint file bindings verified and no workflow change.",
 "current_plan_proposed_parent":"e3a511a24823bbaffd50ca246aa4715efa0793e9",
 "note":"The executable plan retains the earlier proposal as historical metadata. Root may use its exact research-only child for the final candidate. No executable input changes.",
 "ref_action":False})
report={
 "schema":"p196-native627-author-complete-inactive-packet/v1",
 "date":"2026-12-23","status":"INACTIVE_SOURCE_DATA_VALIDATED_CAP_FINAL_REVIEW_PENDING",
 "scope":{"targets":27,"audits":109,"accepted_pairs":291,"source_bytes":355404,
          "selected_source_object_files":582,"selected_pair_bytes":180314958,
          "selected_bodies_with_runtime":583,"selected_bytes_with_runtime":740731536},
 "authority":{"accepted_count":626,"publication":"238a5e9cad1db341451d61f21ddc8104d716f6c1",
              "core":ident((BASE/"controls/core626.json").read_bytes())},
 "source_policy":"Only failed89d is replaced by reviewedfe300f. Old624 targets5 through30 and every accepted proof remain unchanged; the accepted624-626 prefix is restored as input bytes.",
 "provider_policy":"New original624-specific source with12 functions and8 literal utilities. Exact24-stage inverse to the executed original621 provider. No observed archive prefix or CRC is fabricated; the first future authorized copy must bind them from the central directory.",
 "artifact":{"id":17929338815,"run":51994212083,"job":160759202976,
             "bytes":3864514010,"sha256":"a1d503acbffa6b6f7a9c98f831751d61581ae92a34ffca1c1bf7a032e992b9bf",
             "expanded_member_bound":3864514010,"member_count_limit":10000,"proof_member_limit":67108864},
 "retained_root":"p196_native624_original621_copy288",
 "future_root":"p196_native627_original624_copy291",
 "resources":"Native8GiB/1200s, real preflight, runtime installer, compiler/checker, downloader, action pins and original acceptance rules are literal inherited mechanisms.",
 "history":[
  "Preserved fe0028 unexecuted provider: Cap found incorrect accepted ordinal list, rewritten retained runtime root and stale download basename. Current5c114 corrects exactly those constants.",
  "Preserved efe5/b11d unexecuted controls: Cap found stale selected bytes/file count, runtime transport artifact/labels and30-target status text. Current712a/eb90 correct the complete migrated field set.",
  "Preserved two preparation-only inverse-assertion failures. Exact-position inverse stages now reconstruct every complete predecessor execution file.",
  "All findings were static before any provider/native execution; original624 target4 OOM remains the sole corresponding observed native failure."],
 "validation":{"source_data_checks":validation["check_count"],"status":validation["status"],
               "field_checklist":"scope_migration_checklist.json",
               "exact_actual_sibling_attachment":"sparse_checkout_attachment_readback.json"},
 "adopted_peers":{"failed89d_repair_cap_checks":98,"executed_native624_tail_checks":4772},
 "independent_current_review":"Cap reports2461 independent data checks passed and awaits this final author binding; its complete peer remains separate.",
 "workflow_inventory":"60 inherited identities retained. No claim of a fresh full60 trigger-body review. Root owns exact final tree and trigger authentication.",
 "execution":{"provider":0,"payload":0,"archive":0,"native":0,"compiler":0,"checker":0,
              "original_log":0,"workflow_activation":0,"ref":0},
 "status_limit":"This is inactive preparation, not native acceptance, a performance result, or an authorized activation."}
save(PREP/"AUTHOR_REPORT.json",report)
for section,prefix in SECTIONS.items():
 folder=BASE/section
 rows=[]
 for p in sorted(folder.rglob("*")):
  if p.is_file() and p.name!="SECTION_MANIFEST.json":
   blob=p.read_bytes()
   rows.append({"path":str(p.relative_to(folder)),**ident(blob)})
 save(folder/"SECTION_MANIFEST.json",{"schema":"p196-native627-complete-section-manifest/v1",
      "section":section,"publication_prefix":prefix,"status":"INACTIVE_LOCAL_FULL_READBACK",
      "files":rows,"file_count_excluding_manifest":len(rows),
      "bytes_excluding_manifest":sum(r["bytes"] for r in rows),
      "native_or_ref_actions":0})
rows=[];sections={}
for section,prefix in SECTIONS.items():
 folder=BASE/section
 files={}
 for p in sorted(folder.rglob("*")):
  if not p.is_file():continue
  relative=str(p.relative_to(folder));blob=p.read_bytes();text=blob.decode("utf-8")
  assert text.encode("utf-8")==blob
  rows.append({"section":section,"path":relative,"local_path":str(p),**ident(blob)})
  files[relative]=text
 sections[section]={"prefix":prefix,"files":files}
pin=lambda name:ident((BASE/name).read_bytes())
binding={
 "schema":"p196-native627-complete-local-author-binding/v1","date":"2026-12-23",
 "status":"INACTIVE_COMPLETE_PACKET_CAP_FINAL_REVIEW_PENDING","repository":"taco-jpg/p196-algorithm",
 "local_root":str(BASE),
 "candidate":{"parent":"8e3f25244dc76f673518143e9bf99d45d92d9d40",
              "tree":"18057429e56778b7c59a165c7dbacb65c702c05a",
              "branch":plan["activation_branch"],"inherited_workflows":60,
              "ref_created":False,"final_candidate_activation_intake_owner":"Root","independent_reviewer":"Cap"},
 "scope":report["scope"],"authority":report["authority"],"artifact":report["artifact"],
 "provider":{"source":pin("provider/copy_original624_selected291.py"),"spec":pin("provider/copy624_spec.json"),
             "selection":pin("provider/selected291_pairs.json"),"exact_inverse_stages":24},
 "controls":{"harness":pin("controls/run_new_targets.py"),"runtime":pin("controls/restore_runtime36.py"),
             "workflow":pin("controls/workflow.template.yml.txt"),"manifest":pin("controls/controls_manifest.json"),
             "plan":pin("controls/target_plan.json"),"closure":pin("controls/accepted291_closure.json"),
             "full_execution_inverse":pin("controls/complete_execution_inverse.json")},
 "validation":{"author":pin("preparation/author_validation.json"),
               "migration_checklist":pin("preparation/scope_migration_checklist.json"),
               "source_data_checks":validation["check_count"],"failures":0},
 "source_byte_identity_frozen":True,"resource_mechanisms_unchanged":True,
 "section_git_ids_are_computed_not_claimed_published":True,
 "files":rows,"exact_file_count":len(rows),"exact_file_bytes":sum(r["bytes"] for r in rows),
 "sections":[{"section":s,"prefix":p,"files":sum(r["section"]==s for r in rows),
              "bytes":sum(r["bytes"] for r in rows if r["section"]==s)} for s,p in SECTIONS.items()],
 "execution":report["execution"]}
save(BASE/"LOCAL_BINDING.json",binding)
packet={"schema":"p196-native627-complete-provider-control-recovery-map/v1","date":"2026-12-23",
 "repository":"taco-jpg/p196-algorithm","author":"environment_recovery",
 "status":"INACTIVE_COMPLETE_PACKET_CAP_FINAL_REVIEW_PENDING",
 "all_file_texts_complete":True,"binding":binding,
 "binding_text":(BASE/"LOCAL_BINDING.json").read_text(),
 "binding_identity":pin("LOCAL_BINDING.json"),"sections":sections,
 "delivery":"Local complete text map. No Git blob, tree, commit, workflow or ref publication is claimed."}
save(BASE/"COMPLETE_RECOVERY_MAP.json",packet)
loaded=json.loads((BASE/"COMPLETE_RECOVERY_MAP.json").read_text())
assert loaded["binding_text"].encode()==(BASE/"LOCAL_BINDING.json").read_bytes()
for row in rows:
 actual=(BASE/row["section"]/row["path"]).read_bytes()
 assert loaded["sections"][row["section"]]["files"][row["path"]].encode()==actual
 assert ident(actual)=={k:row[k] for k in ("bytes","sha256","computed_git_blob")}
delivery={"schema":"p196-native627-local-sealed-handoff/v1","status":"SEALED_INACTIVE",
 "binding":pin("LOCAL_BINDING.json"),"complete_map":pin("COMPLETE_RECOVERY_MAP.json"),
 "full_current_file_readbacks":len(rows),"total_file_bytes":sum(r["bytes"] for r in rows),
 "source_data_checks":validation["check_count"],
 "provider":binding["provider"],"controls":binding["controls"],
 "source_data_readback_and_native_status_are_distinct":True,
 "native_provider_payload_log_ref_actions":0}
save(BASE/"DELIVERY.json",delivery)
print(json.dumps(delivery,indent=2))
