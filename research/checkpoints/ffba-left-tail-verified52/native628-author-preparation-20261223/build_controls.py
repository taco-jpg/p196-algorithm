"""Create inactive controls by exact metadata delta from executed native627."""
from common import *

CURRENT_PARENT = "d95e1b7c0e3ec1a0664f20aec93e164d81bbf1b5"
CURRENT_TREE = "038721bedc772ab88e6ad991ac987333525c51eb"
provider_root = ROOT / "provider"
spec_text = text(provider_root / "copy627_spec.json")
spec = json.loads(spec_text)
provider_source = text(provider_root / "copy_original627_selected292.py")
provider_pin = identity(provider_source)
old_core_sha = OLD_PLAN["authority"]["core_sha256"]
old_plan_sha = identity(OLD_PLAN_TEXT)["sha256"]
files = {}
for name in ["action_pins.json", "historical_inventory_downloader.py",
             "install_runtime36.py", "trusted_build.py", "validate_static.py"]:
    files[name] = text(OLD / "controls" / name)
for target in TARGETS:
    files[target["source_file"]] = (REPAIR if target is TARGETS[0]
                                    else text(OLD / "controls" / target["source_file"]))
    pin = identity(files[target["source_file"]])
    require(pin["sha256"] == target["source_sha256"] and
            pin["bytes"] == target["source_bytes"], "Target source identity")
for name in ["adopted_peers/target_01_repair_cap_peer.json",
             "adopted_peers/target_01_repair_cap_binding.json",
             "adopted_peers/native627_cap_full_review.json",
             "adopted_peers/native627_root_gate.json"]:
    files[name] = RECOVERED["files"][name]
files["adopted_peers/old5_to33_reuse_bindings.json"] = text(
    OLD / "controls/adopted_peers/old5_to33_reuse_bindings.json")
files["core627.json"] = CORE_TEXT
files["adopted_authority/current_native_acceptance.json"] = ACCEPTANCE_TEXT
files["accepted292_closure.json"] = js(CLOSURE)
closure_pin = identity(files["accepted292_closure.json"])
files["source_selection.json"] = js({
    "schema": "p196-native628-fixed-source-selection/v1",
    "current_accepted_count": 627, "source_native_status": "PENDING_NEW_ORIGINAL",
    "final_target": TARGETS[-1]["module"], "target_count": 26,
    "expected_audits": 107, "source_bytes": sum(t["source_bytes"] for t in TARGETS),
    "accepted_input_count": 292, "ordered_targets": TARGETS,
    "selection": "Repaired old627 target2 followed by literal old627 targets3-27.",
    "additional_research_targets": 0})
catalog = {
    "schema": "p196-native628-single-provider-catalog/v1",
    "historical_provider_authorities": {"original627": 627},
    "current_tuple_authority": {"accepted_count": 627, "core_sha256": CORE_SHA},
    "union_pairs": 292, "selected_pairs": 292, "excluded_superset_modules": [],
    "providers": {"original627": SELECTED}}
files["provider_catalog.json"] = js(catalog)
catalog_pin = identity(files["provider_catalog.json"])
input_names = sorted([*spec["input_pins"], "copy627_spec.json",
                      "copy_original627_selected292.py"])
input_manifest = {
    "schema": "p196-native628-provider-input-manifest/v1",
    "provider": "original627", "packet_directory": PROVIDER_PREFIX,
    "files": [{"path": name, **identity(text(provider_root / name))} for name in input_names],
    "python_asts": ["copy_original627_selected292.py", "historical_inventory_downloader.py"],
    "subject_imports_or_execution": False}
files["provider_inputs/original627.json"] = js(input_manifest)
input_pin = identity(files["provider_inputs/original627.json"])
receipt = {
    "schema": "p196-original627-selected292-byte-copy-receipt/v1",
    "status": "PASS_BYTE_COPY_ORIGINAL627_SELECTED292_AND_RUNTIME_ONLY",
    "provider_authority_count": 627, "artifact_id": ARTIFACT_ID,
    "artifact_run_id": ORIGINAL_RUN, "artifact_head": ORIGINAL_HEAD,
    "expected_zip_sha256": ARTIFACT_SHA, "actual_zip_sha256": ARTIFACT_SHA,
    "expected_zip_bytes": ARTIFACT_BYTES, "core627_sha256": CORE_SHA,
    "copy_spec_sha256": identity(spec_text)["sha256"],
    "historical_downloader_sha256": identity(files["historical_inventory_downloader.py"])["sha256"],
    "download_attempts": 1, "download_status": "DOWNLOADED_EXACT_ZIP",
    "copied_pairs": 292, "copied_source_files": 292, "copied_object_files": 292,
    "copied_runtime_archives": 1, "selected_pair_bytes": PAIR_BYTES,
    "selected_bytes": TOTAL_BYTES, "opened_archive_member_bodies": 585,
    "archive_prefix_previously_observed": False, "new_acceptance_claim": False,
    "original627_gate_or_intake_reexecuted": False, "ready_for_new_proof_gate": False,
    "prior_authority_reused_without_reassessment": True}
plan = copy.deepcopy(OLD_PLAN)
plan.update(schema="p196-native628-ordered-new-target-plan/v1",
            status="INACTIVE_FIXED26_ROOT_REVIEW_AND_ACTIVATION_REQUIRED",
            accepted_catalog_unchanged=627, targets=TARGETS)
plan["authority"] = {
    "core_sha256": CORE_SHA, "core_git_blob": identity(CORE_TEXT)["git_blob"],
    "core_file_in_packet": "core627.json", "closure_file": "accepted292_closure.json",
    "closure_git_blob": closure_pin["git_blob"], "closure_sha256": closure_pin["sha256"],
    "closure_original_context": 627, "current627_tuple_identity_verified": True,
    "accepted_pairs": 292, "maximum_ordinal": 627,
    "current_native_acceptance_commit": AUTHORITY_COMMIT,
    "current_native_acceptance_file": "adopted_authority/current_native_acceptance.json",
    "current_native_acceptance_sha256": identity(ACCEPTANCE_TEXT)["sha256"],
    "current_assessment_reexecuted": False}
plan["providers"] = [{
    "id": "original627", "packet_directory": PROVIDER_PREFIX, "commit": None,
    "script": "copy_original627_selected292.py", "script_sha256": provider_pin["sha256"],
    "receipt_file": "copy627_receipt.json", "members_file": "selected292_members.json",
    "members_sha256_field": "selected292_manifest_sha256",
    "pairs": 292, "bytes": PAIR_BYTES,
    "runtime_archive": spec["auxiliary_runtime_archive"], "receipt_expected": receipt,
    "zero_counters": copy.deepcopy(OLD_PLAN["providers"][0]["zero_counters"]),
    "input_manifest_file": "provider_inputs/original627.json",
    "input_manifest_sha256": input_pin["sha256"],
    "peer": {
        "status": "INDEPENDENT_CURRENT_DELTA_REVIEW_REQUIRED_BEFORE_ROOT_ACTIVATION",
        "prior_full_native627_cap_peer": {
            "path": "adopted_peers/native627_cap_full_review.json",
            **identity(files["adopted_peers/native627_cap_full_review.json"]),
            "checks": 2880, "full_code_path_findings": 22,
            "executed_baseline": True, "complete_report_read": True},
        "prior_source_preserved": True,
        "current_subject_review_recorded_outside_executable_plan": True},
    "source_identity": {**provider_pin,
        "publication": "INACTIVE_LOCAL_PACKET_ROOT_PUBLICATION_PENDING"}}]
plan["provider_catalog"] = {
    "file": "provider_catalog.json", "sha256": catalog_pin["sha256"],
    "pairs": 292, "selected_pairs": 292, "excluded_pairs": 0,
    "selected_bytes": PAIR_BYTES, "all_provider_output_bytes": TOTAL_BYTES,
    "coverage": {"original627": {"available": 292, "selected": 292,
        "pair_bytes": PAIR_BYTES, "runtime_zip_bytes": RUNTIME_BYTES}},
    "selection_rule": "Exact292 accepted627 tuples: all old291 plus the one accepted original627 result. Runtime ZIP is separate and is never a Lean target."}
transport = {
    "kind": "ORIGINAL627_PROVIDER_SAVED_RUNTIME_ZIP", "provider_id": "original627",
    "archive_relative": "runtime/P196_Completion36_Runtime_51818078399.zip",
    "transport_artifact_id": ARTIFACT_ID, "transport_zip_sha256": ARTIFACT_SHA,
    "additional_downloads": 0}
plan["runtime"]["transport"] = transport
plan["builder"]["invocation_count"] = 26
plan["builder"]["invocation_scope"] = (
    "Each of26 new targets once: repaired old627 target2 then literal old3-27. "
    "Stop on first failed or incomplete original.")
plan["paths"] = {
    "base_environment": "RUNNER_TEMP", "preflight_work_child": "p196_native628_preflight",
    "provider_work_children": {"original627": NEW_PROVIDER_WORK},
    "runtime_work_child": "p196_native628_runtime36_restore",
    "new_target_work_child": NEW_TARGET_WORK, "accepted_staging": "lean",
    "fresh_each": True, "separate_provider_roots": True}
plan["activation_branch"] = BRANCH
plan["result_rules"] = [
    "Copy only584 accepted source/object bodies plus pinned runtime ZIP from original627. Original logs stay permanently closed.",
    "Stage exact292 accepted inputs. Never pass an accepted module as a compiler/checker target.",
    "Run repaired567c then literal old627 targets3-27 once, with original compile, same-object checker and107 audits.",
    "Preserve receipts, snapshots, objects, logs, partial state and successful prefix. Stop at first failure; no retry or catalog append.",
    "Rehash292 inputs,26 sources, tools and predecessors around every target; bind provider receipt,584 files and runtime ZIP before/after.",
    "Project full originals, receipt identities, plan/core/closure/catalog hashes, tools, actual post-binding flags and original_result.json SHA.",
    "Exclude only the exact newly downloaded enclosing original627 ZIP from upload; all copied inputs, runtime ZIP, controls and original evidence remain.",
    "No additional research source, accepted proof replay or global P196 claim."]
plan["reuse_history"] = {
    "executed_baseline_candidate": ORIGINAL_HEAD,
    "baseline_plan_sha256": old_plan_sha,
    "current627_publication": AUTHORITY_COMMIT,
    "successful_old_prefix_reused_without_replay": [627],
    "failed5fe6_preserved": True, "unexecuted166c_preserved": True,
    "all_resources_literal": True, "independent_cap140_repair_adopted": True}
plan["scope_revision"] = {
    "old_targets": 27, "old_audits": 109, "old_inputs": 291,
    "new_targets": 26, "new_audits": 107, "new_inputs": 292,
    "first_source_replaced": "5fe6_to_567c",
    "old3_to27_target_records_literal": True, "additional_research_sources": 0,
    "proposed_parent": CURRENT_PARENT}
require(plan["resources"] == OLD_PLAN["resources"], "All native resource guards literal")
files["target_plan.json"] = js(plan)
plan_pin = identity(files["target_plan.json"])
mapping = {
    old_plan_sha: plan_pin["sha256"], old_core_sha: CORE_SHA,
    "native627": "native628", "original624": "original627",
    "Original624": "Original627", "ORIGINAL624": "ORIGINAL627",
    "copy624": "copy627", "selected291": "selected292",
    "Selected291": "Selected292", "SELECTED291": "SELECTED292",
    "all291_and27": "all292_and26", "all291": "all292",
    "Exact27": "Exact26", "exact27": "exact26", "Incomplete27": "Incomplete26",
    "PASS_27": "PASS_26", "run27": "run26", "targets and109": "targets and107"}
numeric = {626: 627, 291: 292, 27: 26, 109: 107, 582: 584,
           180314958: PAIR_BYTES, 17929338815: ARTIFACT_ID}
control_inverses = {}
for name in ("run_new_targets.py", "restore_runtime36.py"):
    before = text(OLD / "controls" / name)
    after = integer_map(literal_map(before, mapping), numeric)
    files[name] = after
    control_inverses[name] = line_inverse(before, after)
files["runtime_provider_metadata.json"] = js({
    "schema": "p196-native628-saved-runtime-provider-metadata/v1",
    "runtime": plan["runtime"], "transport": transport,
    "runtime_sources_unchanged": True, "executed": False})
inventory = read_json(OLD / "controls/inherited60_workflow_inventory.json")
candidate = read_json(INTAKE / "root_candidate_binding.json")
new_workflow = candidate["workflow"]["new_entry"]
require(candidate["workflow"]["inherited"] == 60 and candidate["workflow"]["total"] == 61,
        "Actual executed627 workflow inventory")
inventory["schema"] = "p196-native628-inherited-workflow-identity-inventory/v1"
inventory["commit"] = CURRENT_PARENT
inventory["actual_executed627_candidate"] = ORIGINAL_HEAD
inventory["count"] = 61
inventory["files"].append({
    "path": ".github/workflows/" + new_workflow["path"],
    "git_blob": new_workflow["sha"], "bytes": new_workflow["size"]})
require(len(inventory["files"]) == len({x["path"] for x in inventory["files"]}) == 61,
        "All61 inherited identities")
inventory["current_parent_scope"] = (
    "Root's source-only integration preserves the executed627 workflow tree. "
    "Root must authenticate the final actual candidate tree and branch exclusions.")
files["inherited61_workflow_inventory.json"] = js(inventory)
for name, value in files.items():
    put("controls/" + name, value)
manifest = {
    "schema": "p196-native628-runtime-controls-manifest/v1",
    "status": "INACTIVE_FIXED26_PROVIDER_AND_CONTROL_REVIEW_REQUIRED",
    "files": [{"path": name, "sha256": identity(value)["sha256"],
               "bytes": identity(value)["bytes"]} for name, value in sorted(files.items())],
    "python_asts": copy.deepcopy(read_json(OLD / "controls/controls_manifest.json")["python_asts"]),
    "provider_input_manifests": ["provider_inputs/original627.json"],
    "compiler_calls": 0, "checker_calls": 0, "provider_calls": 0, "ref_actions": 0}
manifest_text = js(manifest)
put("controls/controls_manifest.json", manifest_text)

old_workflow = text(OLD / "controls/workflow.template.yml.txt")
workflow_mapping = {
    "ci/ffba-trailing-pairs-repair627-20261223": BRANCH,
    "native627-trailing-pairs-runtime-controls-20261223": CONTROL_PREFIX,
    "original624-selected291-byte-provider-20261223": PROVIDER_PREFIX,
    "p196_native627_trailing_pairs_remaining": NEW_TARGET_WORK,
    "p196_native627_original624_copy291": NEW_PROVIDER_WORK,
    "native627": "native628", "original624": "original627",
    "copy624": "copy627", "selected291": "selected292",
    "exact291": "exact292", "Run27": "Run26",
    "trailing-pairs": "target-pairs",
    identity(text(OLD / "controls/controls_manifest.json"))["sha256"]: identity(manifest_text)["sha256"]}
pre_upload = literal_map(old_workflow, workflow_mapping)
exclusion = "            !" + "$" + "{{ runner.temp }}/" + NEW_PROVIDER_WORK + "/" + DOWNLOAD_NAME + "\n"
anchor = "            " + "$" + "{{ runner.temp }}/" + NEW_PROVIDER_WORK + "\n"
require(pre_upload.count(anchor) == 1, "One exact provider upload root")
workflow = pre_upload.replace(anchor, anchor + exclusion)
require(workflow.count(exclusion) == 1 and workflow.replace(exclusion, "") == pre_upload,
        "One passive upload-only exclusion")
put("controls/workflow.template.yml.txt", workflow)
control_inverses["workflow.template.yml.txt"] = {
    "before": identity(old_workflow), "after": identity(workflow),
    "metadata_line_inverse_before_single_insertion": line_inverse(old_workflow, pre_upload),
    "upload_only_insertion": exclusion,
    "inverse_remove_exact_insertion_then_metadata_inverse": True}
put("preparation/execution_delta.json", {
    "schema": "p196-native628-complete-execution-delta/v1",
    "baseline_candidate": ORIGINAL_HEAD, "baseline_root_binding": identity(
        text(INTAKE / "root_candidate_binding.json")),
    "files": control_inverses,
    "unchanged_execution_files": {
        n: identity(files[n]) for n in ["validate_static.py", "trusted_build.py",
            "install_runtime36.py", "historical_inventory_downloader.py", "action_pins.json"]},
    "resources_literal": plan["resources"],
    "new_behavior": "Only the exact downloaded enclosing original627 ZIP is excluded from the always-run artifact upload. Input authentication/copy, target decisions, resource guards, original receipt verification and evidence retention otherwise remain the executed mechanisms.",
    "no_current_execution": True})
put("preparation/upload_exclusion.json", {
    "schema": "p196-native628-single-upload-exclusion/v1",
    "provider_work_child": NEW_PROVIDER_WORK, "download_name": DOWNLOAD_NAME,
    "provider_code_destination": 'download = work / "' + DOWNLOAD_NAME + '"',
    "workflow_exact_exclusion_line": exclusion,
    "retained_original_artifact": {"id": ARTIFACT_ID, "bytes": ARTIFACT_BYTES, "sha256": ARTIFACT_SHA},
    "deletion": False, "input_authentication_changes": False,
    "retained_outputs": ["584 accepted source/object files", "560416578-byte saved runtime ZIP",
        "all manifests and receipts", "full controls and source inputs",
        "new source/object/snapshots", "complete and partial original logs/results"],
    "compressed_upload_level_unchanged": 0, "include_hidden_unchanged": True,
    "always_upload_unchanged": True})
put("preparation/current_candidate_parent.json", {
    "commit": CURRENT_PARENT, "tree": CURRENT_TREE, "current_authority": 627,
    "workflow_changes_in_parent": False, "actual_final_candidate_and_activation_owner": "Root"})
put("preparation/canceled_preventive_source_revisions.json", {
    "status": "PROPOSAL_CANCELED_BEFORE_SOURCE_GENERATION",
    "old627_positions": [14, 15, 25],
    "reason": "The accepted616 f2e source compiled uses of List.append_cancel_right. A missing defining-source locator does not establish a native API failure. Root canceled the three preventive changes before dispatch.",
    "current_scope": "Only old627 target2 is repaired. Old627 targets3-27 remain literal.",
    "accepted_replay": False, "extra_source_revision_created": False})
put("controls/README.md",
    "# Native628 target-pairs continuation controls\n\n"
    "Inactive26-target,107-audit continuation with292 exact accepted627 inputs. "
    "The first target is the independently reviewed567c proof-only repair; old627 targets3-27 remain literal. "
    "Accepted627 is restored as an input and is never rerun.\n\n"
    "Root owns final candidate-tree authentication, the fresh branch and original intake. "
    "The unchanged native resource guards remain mandatory. The sole passive upload change excludes "
    "the newly downloaded enclosing original627 ZIP; all selected bytes, runtime ZIP, controls and evidence remain.\n")
print(js({"plan": plan_pin, "manifest": identity(manifest_text),
    "harness": identity(files["run_new_targets.py"]),
    "runtime": identity(files["restore_runtime36.py"]),
    "workflow": identity(workflow), "targets": 26, "audits": 107,
    "inputs": 292, "source_bytes": sum(t["source_bytes"] for t in TARGETS)}))

