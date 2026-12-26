"""Prepare the inactive, exact original627 byte provider using metadata only."""
from common import *

provider = ROOT / "provider"
old_spec_text = text(OLD / "provider/copy624_spec.json")
old_spec = json.loads(old_spec_text)
old_source = text(OLD / "provider/copy_original624_selected291.py")
require(identity(old_source)["sha256"] ==
        "5c114145a8cd9e46b1846ade94716d0923b78b03eaf1e3859a4937c314e1b5b1",
        "Executed provider source")
inputs = {
    "core627.json": CORE_TEXT,
    "original627_acceptance.json": ACCEPTANCE_TEXT,
    "retained_artifact_metadata.json": text(INTAKE / "artifact_metadata.json"),
    "original627_target_plan.json": OLD_PLAN_TEXT,
    "prior_selected291_pairs.json": OLD_SELECTED_TEXT,
    "prior_copy624_spec.json": old_spec_text,
    "selected292_pairs.json": js(SELECTED),
    "historical_inventory_downloader.py": text(OLD / "controls/historical_inventory_downloader.py"),
    "evidence/original_workflow.yml.txt": text(OLD / "controls/workflow.template.yml.txt"),
    "evidence/original_run_new_targets.py.txt": text(OLD / "controls/run_new_targets.py"),
    "evidence/original_restore_runtime36.py.txt": text(OLD / "controls/restore_runtime36.py"),
    "evidence/original_candidate_binding.json": text(INTAKE / "root_candidate_binding.json"),
    "history/copy_original624_selected291.py": old_source,
    "adopted_peers/native627_cap_full_review.json":
        RECOVERED["files"]["adopted_peers/native627_cap_full_review.json"],
    "adopted_peers/native627_root_gate.json":
        RECOVERED["files"]["adopted_peers/native627_root_gate.json"]}
authorization = {
    "schema": "p196-original627-exact-transport-authorization/v1",
    "status": "INACTIVE_PREPARATION_ONLY_ROOT_ACTIVATION_REQUIRED",
    "authority": "Root delegation fixes this exact original627 artifact and expanded-member bound. Preparation performs no download, provider, native, original-log or ref action.",
    "artifact_id": ARTIFACT_ID, "artifact_bytes": ARTIFACT_BYTES,
    "artifact_sha256": ARTIFACT_SHA, "max_expanded_member_bytes": ARTIFACT_BYTES,
    "max_members": 10000, "proof_member_max_bytes": 67108864,
    "selected_pairs": 292, "selected_pair_bytes": PAIR_BYTES,
    "selected_member_bodies": 585, "selected_total_bytes": TOTAL_BYTES,
    "proof_guards_unchanged": {"rlimit_as_bytes": 8589934592, "cpu_seconds": 1200,
        "wall_seconds": 1200, "cpus": 1, "lean_threads": 1, "lean_flag": "-j1",
        "max_heartbeats": 4000000},
    "nested_original624_zip_opened": False,
    "upload_only_delta": "Exclude only the newly downloaded enclosing original627 ZIP from the next upload. Preserve all copied inputs, runtime ZIP, receipts, partial evidence and logs. No deletion or input authentication change."}
inputs["transport_bound_authorization.json"] = js(authorization)
artifact = json.loads(inputs["retained_artifact_metadata.json"])["artifacts"][0]
require(artifact["id"] == ARTIFACT_ID and artifact["size_in_bytes"] == ARTIFACT_BYTES
        and artifact["digest"] == "sha256:" + ARTIFACT_SHA, "Retained original627 metadata")
runtime = copy.deepcopy(old_spec["auxiliary_runtime_archive"])
runtime["archive_suffix"] = RUNTIME_SUFFIX
runtime["original_absolute_path"] = "/home/runner/work/_temp/" + RUNTIME_SUFFIX
spec = {
    "schema": "p196-original627-selected292-byte-provider-spec/v1",
    "status": "INACTIVE_METADATA_ONLY_NOT_EXECUTED",
    "artifact": {"id": ARTIFACT_ID, "size_in_bytes": ARTIFACT_BYTES,
        "sha256": ARTIFACT_SHA, "workflow_run": artifact["workflow_run"]},
    "authority": {"accepted_count": 627, "core_sha256": CORE_SHA,
        "accepted_publication": AUTHORITY_COMMIT},
    "original": {"run": ORIGINAL_RUN, "job": ORIGINAL_JOB, "attempt": 1,
        "head": ORIGINAL_HEAD, "tree": "42ddf7dbd4c34dbf5e9fbefe2f800f1b78594c68",
        "original_log_acquisition": "PERMANENTLY_CLOSED_NOT_READ_BY_PROVIDER",
        "acceptance_sha256": identity(ACCEPTANCE_TEXT)["sha256"],
        "successful_prefix_ordinals": [627], "failed_target_position": 2,
        "no_failed_target_object_selected": True},
    "selected_pairs": 292, "selected_source_object_members": 584,
    "selected_pair_bytes": PAIR_BYTES,
    "selected_manifest": {"path": "selected292_pairs.json", **identity(inputs["selected292_pairs.json"])},
    "selected_groups": {"ORIGINAL627_SELECTED291_INPUT": 291,
        "ORIGINAL627_ACCEPTED_PREFIX_TARGET": 1},
    "auxiliary_runtime_archive": runtime, "selected_total_bytes": TOTAL_BYTES,
    "opened_member_body_limit": 585,
    "member_identity": {**copy.deepcopy(old_spec["member_identity"]),
        "reviewed_work_roots": [MAIN_ROOT, RUNTIME_SUFFIX.rsplit("/", 1)[0]],
        "scope": "Only the fixed584 accepted source/object bodies and one exact saved runtime ZIP body may be opened. The retained nested original624 ZIP and all original log bodies are not opened."},
    "guards": {**copy.deepcopy(old_spec["guards"]),
        "max_archive_expanded_bytes": ARTIFACT_BYTES,
        "transport_disk_free_minimum_bytes": 5603649209},
    "explicit_transport_bound_delta": {
        "prior_provider_sha256": identity(old_source)["sha256"],
        "prior_expanded_bytes": 3864514010, "new_expanded_bytes": ARTIFACT_BYTES,
        "new_bound_equals_exact_enclosing_artifact_bytes": True,
        "executed_upload_compression_level": 0, "authority": authorization["authority"],
        "authorization_file": "transport_bound_authorization.json",
        "nested_original624_zip": {
            "archive_suffix": "p196_native627_original624_copy291/P196_Original624_51994212083.zip",
            "expected_bytes": 3864514010, "body_open_or_extraction_allowed": False},
        "proof_guards": copy.deepcopy(old_spec["explicit_transport_bound_delta"]["proof_guards"])},
    "input_pins": {name: identity(value) for name, value in inputs.items()}}
spec_text = js(spec)
strings = {
    "p196_native624_three_same_j_remaining": "p196_native627_trailing_pairs_remaining",
    "p196_native624_original621_copy288": "p196_native627_original624_copy291",
    "P196_Original624_51994212083.zip": DOWNLOAD_NAME,
    "prior_selected288_pairs": "prior_selected291_pairs",
    "prior_copy621_spec": "prior_copy624_spec",
    "ORIGINAL624_SELECTED288_INPUT": "ORIGINAL627_SELECTED291_INPUT",
    "ORIGINAL624_ACCEPTED_PREFIX_TARGET": "ORIGINAL627_ACCEPTED_PREFIX_TARGET",
    "selected291": "selected292", "Selected291": "Selected292", "SELECTED291": "SELECTED292", "Exact291": "Exact292",
    "prior288": "prior291", "copy624": "copy627",
    "core626": "core627",
    "original624": "original627", "Original624": "Original627", "ORIGINAL624": "ORIGINAL627",
    "original621": "original624", "Original621": "Original624", "ORIGINAL621": "ORIGINAL624",
    "ACCEPTED_EXACT_THREE_ORIGINAL_PREFIX_BATCH_FAILED": "ACCEPTED_EXACT_ONE_ORIGINAL_PREFIX_BATCH_FAILED",
    "Exact three appended tuples": "Exact one appended tuple",
    "Original30 plan scope": "Original27 plan scope",
    'acceptance["accepted_ordinals"] == [624, 625, 626]': 'acceptance["accepted_ordinals"] == [627]',
    "len(originals) == 3": "len(originals) == 1",
    '[row["position"] for row in originals] == [1, 2, 3]': '[row["position"] for row in originals] == [1]',
    'plan["targets"][:3]': 'plan["targets"][:1]',
    'acceptance["failed_target"]["position"] == 4': 'acceptance["failed_target"]["position"] == 2',
    '"ORIGINAL624_ACCEPTED_PREFIX_TARGET": 3': '"ORIGINAL627_ACCEPTED_PREFIX_TARGET": 1',
    old_spec["authority"]["core_sha256"]: CORE_SHA,
    identity(old_spec_text)["sha256"]: identity(spec_text)["sha256"],
    old_spec["artifact"]["sha256"]: ARTIFACT_SHA,
    old_spec["original"]["head"]: ORIGINAL_HEAD}
source = literal_map(old_source, strings)
source = integer_map(source, {
    17929338815: ARTIFACT_ID, 3864514010: ARTIFACT_BYTES,
    51994212083: ORIGINAL_RUN, 160759202976: ORIGINAL_JOB,
    626: 627, 623: 626, 288: 291, 291: 292, 582: 584, 583: 585,
    173040532: 180314958, 180314958: PAIR_BYTES, 740731536: TOTAL_BYTES,
    30: 27, 117: 109})
# Prefix-group names must describe the old input cohort, not the new selection.
require('"ORIGINAL627_SELECTED291_INPUT": 291, "ORIGINAL627_ACCEPTED_PREFIX_TARGET": 1' in source,
        "Exact old291 plus accepted1 provenance")
require('acceptance["accepted_ordinals"] == [627]' in source and
        'core["pairs"][626:627]' in source and 'len(originals) == 1' in source,
        "Single accepted627 original prefix")
require('RUNTIME_SUFFIX = "' + RUNTIME_SUFFIX + '"' in source, "Exact historical runtime suffix")
require('MAIN_ROOT = "' + MAIN_ROOT + '"' in source, "Executed original627 staged root")
require('download = work / "' + DOWNLOAD_NAME + '"' in source, "Exact new download destination")
for name, value in inputs.items():
    put("provider/" + name, value)
put("provider/copy627_spec.json", spec_text)
put("provider/copy_original627_selected292.py", source)
delta = {"schema": "p196-native628-provider-whole-line-delta/v1",
    "status": "INACTIVE_STATIC_PREPARATION_ONLY",
    "baseline": {"commit": ORIGINAL_HEAD, "source": identity(old_source)},
    "current": identity(source), "line_inverse": line_inverse(old_source, source),
    "actual_changes": "Exact accepted627 authority, one accepted-prefix addition, 292 selection, original627 artifact/layout, explicit bounded transport and corresponding receipt labels. No downloader, path/type/hash/copy/failure algorithm change.",
    "unchanged_utility_names": ["require", "sha", "encoded", "file_sha", "canonical_local",
        "member_name", "read_pinned_json", "safe_error"],
    "input_authority": spec["authority"],
    "runtime_source_suffix_is_historical_literal": RUNTIME_SUFFIX,
    "upload_exclusion_is_separate_workflow_only": True,
    "subject_import_or_execution": False}
put("provider/source_delta.json", delta)
put("provider/README.md",
    "# Original627 selected292 byte provider\n\n"
    "Inactive copy-only successor of the executed original624 provider. It restores exactly292 accepted627 source/object pairs and one saved runtime ZIP from the exact retained original627 artifact. It performs no proof, checker, installer, acceptance, original-log or nested-archive action.\n\n"
    "The existing archive prefix and CRC values are unobserved before the one authorized copy. The code discovers unique reviewed suffixes sharing one common prefix in the exact hash-bound ZIP, then records the actual values. Root owns activation and original intake.\n")
print(js({"provider": identity(source), "spec": identity(spec_text),
          "selected": identity(inputs["selected292_pairs.json"]),
          "changed_lines": len(delta["line_inverse"]["edits"])}))

