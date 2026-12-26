"""Generate inactive native630 controls; no subject or native execution."""
from common import *

provider_root = ROOT/"provider"
spec_text = text(provider_root/"copy629_spec.json")
spec = json.loads(spec_text)
provider_source = text(provider_root/"copy_original629_selected294.py")
provider_pin = identity(provider_source)
files = {}
for name in ["action_pins.json","historical_inventory_downloader.py","install_runtime36.py","trusted_build.py","validate_static.py"]:
    files[name] = text(OLD/"controls"/name)
for target in TARGETS:
    value = REPAIR if target is TARGETS[0] else text(OLD/"controls"/target["source_file"])
    require(identity(value)["sha256"]==target["source_sha256"] and identity(value)["bytes"]==target["source_bytes"], "Fixed target source")
    files[target["source_file"]] = value
for target, original in [
    ("native629_cap_full_review.json","adopted_cap_control_review.json"),
    ("native629_ancestry61_cap_review.json","adopted_ancestry61_cap_review.json"),
    ("native629_root_gate.json","adopted_root_gate.json"),
]:
    files["adopted_peers/"+target] = text(INTAKE/original)
files["adopted_peers/target_01_prior_tail530.json"] = text(BASE/"prefix_ports_repair54d/adopted_peers/original_prefix_ports_tail530.json")
if REPAIR_PEER:
    files["adopted_peers/target_01_repair_cap_peer.json"] = text(BASE/REPAIR_PEER["report_relative"])
    files["adopted_peers/target_01_repair_cap_binding.json"] = text(BASE/REPAIR_PEER["binding_relative"])
files["core629.json"] = CORE_TEXT
files["adopted_authority/current_native_acceptance.json"] = ACCEPTANCE_TEXT
files["accepted294_closure.json"] = CLOSURE_TEXT
files["root_authority/ROOT_SCOPE.json"] = SCOPE_TEXT
closure_pin = identity(CLOSURE_TEXT)
files["source_selection.json"] = js({"schema":"p196-native630-fixed-source-selection/v1","current_accepted_count":629,"source_native_status":"PENDING_NEW_ORIGINAL","final_target":TARGETS[-1]["module"],"target_count":24,"expected_audits":103,"source_bytes":sum(t["source_bytes"] for t in TARGETS),"accepted_input_count":294,"ordered_targets":TARGETS,"selection":"Repaired old629 target2 followed by literal old629 targets3-25.","additional_research_targets":0})
catalog = {"schema":"p196-native630-single-provider-catalog/v1","historical_provider_authorities":{"original629":629},"current_tuple_authority":{"accepted_count":629,"core_sha256":CORE_SHA},"union_pairs":294,"selected_pairs":294,"excluded_superset_modules":[],"providers":{"original629":SELECTED}}
files["provider_catalog.json"] = js(catalog)
catalog_pin = identity(files["provider_catalog.json"])
input_names = sorted([*spec["input_pins"],"copy629_spec.json","copy_original629_selected294.py"])
input_manifest = {"schema":"p196-native630-provider-input-manifest/v1","provider":"original629","packet_directory":PROVIDER_PREFIX,"files":[{"path":n,**identity(text(provider_root/n))} for n in input_names],"python_asts":["copy_original629_selected294.py","historical_inventory_downloader.py"],"subject_imports_or_execution":False}
files["provider_inputs/original629.json"] = js(input_manifest)
input_pin = identity(files["provider_inputs/original629.json"])
receipt = {
    "schema":"p196-original629-selected294-byte-copy-receipt/v1","status":"PASS_BYTE_COPY_ORIGINAL629_SELECTED294_AND_RUNTIME_ONLY",
    "provider_authority_count":629,"artifact_id":ARTIFACT_ID,"artifact_run_id":ORIGINAL_RUN,"artifact_head":ORIGINAL_HEAD,
    "expected_zip_sha256":ARTIFACT_SHA,"actual_zip_sha256":ARTIFACT_SHA,"expected_zip_bytes":ARTIFACT_BYTES,
    "core629_sha256":CORE_SHA,"copy_spec_sha256":identity(spec_text)["sha256"],"historical_downloader_sha256":identity(files["historical_inventory_downloader.py"])["sha256"],
    "download_attempts":1,"download_status":"DOWNLOADED_EXACT_ZIP","copied_pairs":294,"copied_source_files":294,"copied_object_files":294,"copied_runtime_archives":1,
    "selected_pair_bytes":PAIR_BYTES,"selected_bytes":TOTAL_BYTES,"opened_archive_member_bodies":589,"archive_prefix_previously_observed":False,
    "new_acceptance_claim":False,"original629_gate_or_intake_reexecuted":False,"ready_for_new_proof_gate":False,"prior_authority_reused_without_reassessment":True,
}
plan = copy.deepcopy(OLD_PLAN)
plan.update(schema="p196-native630-ordered-new-target-plan/v1",status="INACTIVE_FIXED24_ROOT_REVIEW_AND_ACTIVATION_REQUIRED",accepted_catalog_unchanged=629,targets=TARGETS)
plan["authority"] = {"core_sha256":CORE_SHA,"core_git_blob":identity(CORE_TEXT)["git_blob"],"core_file_in_packet":"core629.json","closure_file":"accepted294_closure.json","closure_git_blob":closure_pin["git_blob"],"closure_sha256":closure_pin["sha256"],"closure_original_context":629,"current629_tuple_identity_verified":True,"accepted_pairs":294,"maximum_ordinal":629,"current_native_acceptance_commit":AUTHORITY_COMMIT,"current_native_acceptance_file":"adopted_authority/current_native_acceptance.json","current_native_acceptance_sha256":identity(ACCEPTANCE_TEXT)["sha256"],"current_assessment_reexecuted":False}
prior_peer = {
    "path":"adopted_peers/native629_cap_full_review.json",**identity(files["adopted_peers/native629_cap_full_review.json"]),
    "checks":2291,"full_code_path_findings":24,"executed_baseline":True,"complete_report_read":True,
    "ancestry_supplement":{"path":"adopted_peers/native629_ancestry61_cap_review.json",**identity(files["adopted_peers/native629_ancestry61_cap_review.json"]),"checks":800,"findings":11,"adopted_unchanged":True},
    "root_gate":{"path":"adopted_peers/native629_root_gate.json",**identity(files["adopted_peers/native629_root_gate.json"]),"checks":877,"adopted_unchanged":True},
}
plan["providers"] = [{"id":"original629","packet_directory":PROVIDER_PREFIX,"commit":None,"script":"copy_original629_selected294.py","script_sha256":provider_pin["sha256"],"receipt_file":"copy629_receipt.json","members_file":"selected294_members.json","members_sha256_field":"selected294_manifest_sha256","pairs":294,"bytes":PAIR_BYTES,"runtime_archive":spec["auxiliary_runtime_archive"],"receipt_expected":receipt,"zero_counters":copy.deepcopy(OLD_PLAN["providers"][0]["zero_counters"]),"input_manifest_file":"provider_inputs/original629.json","input_manifest_sha256":input_pin["sha256"],"peer":{"status":"INDEPENDENT_CURRENT_DELTA_REVIEW_REQUIRED_BEFORE_ROOT_ACTIVATION","prior_full_native629_cap_peer":prior_peer,"prior_source_preserved":True,"current_subject_review_recorded_outside_executable_plan":True},"source_identity":{**provider_pin,"publication":"INACTIVE_LOCAL_PACKET_ROOT_PUBLICATION_PENDING"}}]
plan["provider_catalog"] = {"file":"provider_catalog.json","sha256":catalog_pin["sha256"],"pairs":294,"selected_pairs":294,"excluded_pairs":0,"selected_bytes":PAIR_BYTES,"all_provider_output_bytes":TOTAL_BYTES,"coverage":{"original629":{"available":294,"selected":294,"pair_bytes":PAIR_BYTES,"runtime_zip_bytes":RUNTIME_BYTES}},"selection_rule":"Exact294 accepted629 tuples: all old293 plus the one accepted original629 result. Runtime ZIP is separate and never a Lean target."}
transport = {"kind":"ORIGINAL629_PROVIDER_SAVED_RUNTIME_ZIP","provider_id":"original629","archive_relative":"runtime/P196_Completion36_Runtime_51818078399.zip","transport_artifact_id":ARTIFACT_ID,"transport_zip_sha256":ARTIFACT_SHA,"additional_downloads":0}
plan["runtime"]["transport"] = transport
plan["builder"]["invocation_count"] = 24
plan["builder"]["invocation_scope"] = "Each of24 new targets once: repaired old629 target2 then literal old3-25. Stop on first failed or incomplete original."
plan["paths"] = {"base_environment":"RUNNER_TEMP","preflight_work_child":"p196_native630_preflight","provider_work_children":{"original629":NEW_PROVIDER_WORK},"runtime_work_child":"p196_native630_runtime36_restore","new_target_work_child":NEW_TARGET_WORK,"accepted_staging":"lean","fresh_each":True,"separate_provider_roots":True}
plan["activation_branch"] = BRANCH
plan["result_rules"] = [
    "Copy only588 accepted source/object bodies plus pinned runtime ZIP from original629. Original logs remain permanently closed.",
    "Stage exact294 accepted inputs. Never pass an accepted module as a compiler/checker target.",
    "Run repairedf72e then literal old629 targets3-25 once, with original compile, same-object checker and103 audits.",
    "Preserve receipts, snapshots, objects, logs, partial state and successful prefix. Stop at first failure; no retry or catalog append.",
    "Rehash294 inputs,24 sources, tools and predecessors around every target; bind provider receipt,588 files and runtime ZIP before/after.",
    "Project full originals, receipt identities, plan/core/closure/catalog hashes, tools, actual post-binding flags and original_result.json SHA.",
    "Exclude only the exact newly downloaded enclosing original629 ZIP from upload; all copied inputs, runtime ZIP, controls and original evidence remain.",
    "No additional research source, accepted proof replay or global P196 claim.",
]
plan["reuse_history"] = {"executed_baseline_candidate":ORIGINAL_HEAD,"baseline_plan_sha256":identity(OLD_PLAN_TEXT)["sha256"],"current629_publication":AUTHORITY_COMMIT,"successful_old_prefix_reused_without_replay":[629],"failed54d_preserved":True,"all_resources_literal":True,"independent_source_repair_peer_attached":bool(REPAIR_PEER)}
plan["scope_revision"] = {"old_targets":25,"old_audits":105,"old_inputs":293,"new_targets":24,"new_audits":103,"new_inputs":294,"first_source_replaced":"54d_to_f72e","old3_to25_target_records_literal":True,"additional_research_sources":0,"proposed_parent":AUTHORITY_COMMIT,"root_scope_file":"root_authority/ROOT_SCOPE.json","root_scope_sha256":identity(SCOPE_TEXT)["sha256"]}
require(plan["resources"]==OLD_PLAN["resources"] and plan["acceptance"]==OLD_PLAN["acceptance"], "Native and acceptance guards literal")
files["target_plan.json"] = js(plan)
plan_pin = identity(files["target_plan.json"])
mapping = {
    identity(OLD_PLAN_TEXT)["sha256"]:plan_pin["sha256"],OLD_PLAN["authority"]["core_sha256"]:CORE_SHA,
    "native629":"native630","original628":"original629","Original628":"Original629","ORIGINAL628":"ORIGINAL629",
    "copy628":"copy629","selected293":"selected294","Selected293":"Selected294","SELECTED293":"SELECTED294",
    "all293_and25":"all294_and24","all293":"all294","Exact25":"Exact24","exact25":"exact24","Incomplete25":"Incomplete24","PASS_25":"PASS_24","run25":"run24","targets and105":"targets and103",
}
numeric = {628:629,293:294,25:24,105:103,586:588,185330882:PAIR_BYTES,17935010808:ARTIFACT_ID}
inverses = {}
for name in ["run_new_targets.py","restore_runtime36.py"]:
    before = text(OLD/"controls"/name)
    after = integer_map(literal_map(before,mapping),numeric)
    files[name] = after
    inverses[name] = line_inverse(before,after)
files["runtime_provider_metadata.json"] = js({"schema":"p196-native630-saved-runtime-provider-metadata/v1","runtime":plan["runtime"],"transport":transport,"runtime_sources_unchanged":True,"executed":False})

base_text = text(BASE/"native630_root_inputs/actual_base62_workflow_inventory.json")
base_inventory = json.loads(base_text)
require(identity(base_text)["sha256"]=="4ee6333e4d166e22f6a3cc11824584da2c159f74779b1b1f1e7ca3a1d82ece45", "Exact Root actual62 evidence")
require(base_inventory["base"]==AUTHORITY_COMMIT and base_inventory["tree"]==AUTHORITY_TREE and len(base_inventory["workflows"])==62, "Actual fixed base62")
observed = {r["path"]:(r["sha"],r["bytes"]) for r in base_inventory["workflows"]}
prior_inventory = read_json(OLD/"controls/inherited61_workflow_inventory.json")
prior = {r["path"]:(r["git_blob"],r["bytes"]) for r in prior_inventory["files"]}
old_workflow = text(OLD/"controls/workflow.template.yml.txt")
executed_workflow = CANDIDATE["workflow"]
require(identity(old_workflow)["git_blob"]==executed_workflow["git_blob"] and identity(old_workflow)["sha256"]==executed_workflow["sha256"], "Actual executed629 workflow")
expected_base = {**prior, executed_workflow["file"]:(executed_workflow["git_blob"],identity(old_workflow)["bytes"])}
require(observed==expected_base and len(prior)==61, "Actual62 equals prior61 plus executed629")
require(".github/workflows/ffba-target-pairs-native628.yml" not in observed and WORKFLOW_PATH not in observed, "No inferred628 or preexisting630 workflow")
inventory = {
    "schema":"p196-native630-inherited-workflow-identity-inventory/v1","commit":AUTHORITY_COMMIT,"tree":AUTHORITY_TREE,"count":62,
    "files":[{"path":r["path"],"git_blob":r["sha"],"bytes":r["bytes"]} for r in base_inventory["workflows"]],
    "expected_total_after_one_new630_workflow":63,"full_old_trigger_body_review_claim":False,"final_candidate_review_owner":"Root",
    "current_parent_scope":"Root observed the exact9f4df081 tree:62 workflows, including executed629 and excluding628. Preserve these62 files and add only630.",
    "root_actual_observation":{"preparation_path":"root_authority/actual_base62_workflow_inventory.json",**identity(base_text)},
}
files["inherited62_workflow_inventory.json"] = js(inventory)
put("preparation/root_authority/actual_base62_workflow_inventory.json",base_text)
files["README.md"] = "# Native630 PrefixPorts continuation controls\n\nInactive24-target,103-audit continuation with294 exact accepted629 inputs. Only the first source changes to thef72e proof repair of the observed OOM; old629 targets3-25 remain literal. The repair is uncompiled and has no measured performance result. Accepted629 is restored as an input and never replayed.\n\nRoot owns the final candidate, fresh branch, activation and original intake. The executed proof/runtime guards are unchanged. The single passive upload exclusion names only the newly downloaded enclosing original629 ZIP; every copied input, saved runtime ZIP, control and original result remains retained. Actual base62 is bound directly to Root's current-tree inventory.\n"
for name,value in files.items():
    put("controls/"+name,value)
manifest = {"schema":"p196-native630-runtime-controls-manifest/v1","status":"INACTIVE_FIXED24_PROVIDER_AND_CONTROL_REVIEW_REQUIRED","files":[{"path":name,"sha256":identity(value)["sha256"],"bytes":identity(value)["bytes"]} for name,value in sorted(files.items())],"python_asts":copy.deepcopy(read_json(OLD/"controls/controls_manifest.json")["python_asts"]),"provider_input_manifests":["provider_inputs/original629.json"],"compiler_calls":0,"checker_calls":0,"provider_calls":0,"ref_actions":0}
manifest_text = js(manifest)
put("controls/controls_manifest.json",manifest_text)
workflow_mapping = {
    "ci/ffba-triple-sources-repair629-20261223":BRANCH,
    OLD_CONTROL_PREFIX:CONTROL_PREFIX,OLD_PROVIDER_PREFIX:PROVIDER_PREFIX,
    "p196_native629_triple_sources_remaining":NEW_TARGET_WORK,
    "p196_native629_original628_copy293":NEW_PROVIDER_WORK,
    "P196_Original628_52006601934.zip":DOWNLOAD_NAME,
    "native629":"native630","original628":"original629","copy628":"copy629","selected293":"selected294","exact293":"exact294","Run25":"Run24","triple-sources":"prefix-ports",
    identity(text(OLD/"controls/controls_manifest.json"))["sha256"]:identity(manifest_text)["sha256"],
}
workflow = literal_map(old_workflow,workflow_mapping)
exclusion = "            !"+"$"+"{{ runner.temp }}/"+NEW_PROVIDER_WORK+"/"+DOWNLOAD_NAME+"\n"
require(workflow.count(exclusion)==1 and len(re.findall(r"^\s*!",workflow,re.M))==1, "One exact upload exclusion")
put("controls/workflow.template.yml.txt",workflow)
inverses["workflow.template.yml.txt"] = line_inverse(old_workflow,workflow)
put("preparation/execution_delta.json",{
    "schema":"p196-native630-complete-execution-delta/v1","baseline_candidate":ORIGINAL_HEAD,"baseline_root_binding":identity(text(INTAKE/"root_candidate_binding.json")),"files":inverses,
    "unchanged_execution_files":{n:identity(files[n]) for n in ["validate_static.py","trusted_build.py","install_runtime36.py","historical_inventory_downloader.py","action_pins.json"]},
    "resources_literal":plan["resources"],"new_behavior":"Exact continuation metadata only:24 targets/103 audits/294 inputs/current629/original629 byte transport. The existing single upload exclusion updates to the exact new enclosing ZIP destination; copy and native decisions remain literal.","no_current_execution":True,
})
put("preparation/upload_exclusion.json",{
    "schema":"p196-native630-single-upload-exclusion/v1","provider_work_child":NEW_PROVIDER_WORK,"download_name":DOWNLOAD_NAME,"provider_code_destination":'download = work / "'+DOWNLOAD_NAME+'"',"workflow_exact_exclusion_line":exclusion,
    "retained_original_artifact":{"id":ARTIFACT_ID,"bytes":ARTIFACT_BYTES,"sha256":ARTIFACT_SHA},"existing_exclusion_path_updated":True,"new_exclusions_added":0,"deletion":False,"input_authentication_changes":False,
    "retained_outputs":["588 accepted source/object files","560416578-byte saved runtime ZIP","all manifests and receipts","full controls and source inputs","new source/object/snapshots","complete and partial original logs/results"],"compressed_upload_level_unchanged":0,"include_hidden_unchanged":True,"always_upload_unchanged":True,
})
put("preparation/current_candidate_parent.json",{"commit":AUTHORITY_COMMIT,"tree":AUTHORITY_TREE,"current_authority":629,"actual_inherited_workflows":62,"actual_final_candidate_and_activation_owner":"Root","final_parent_tree_authentication":"ROOT_REQUIRED","source_changes_outside_fixed24":False})
put("preparation/root_authority/ROOT_SCOPE.json",SCOPE_TEXT)
put("preparation/root_authority/accepted294_closure.json",CLOSURE_TEXT)
print(js({"plan":plan_pin,"manifest":identity(manifest_text),"harness":identity(files["run_new_targets.py"]),"runtime":identity(files["restore_runtime36.py"]),"workflow":identity(workflow),"targets":24,"audits":103,"inputs":294,"source_bytes":sum(t["source_bytes"] for t in TARGETS),"repair_peer_attached":bool(REPAIR_PEER)}))
