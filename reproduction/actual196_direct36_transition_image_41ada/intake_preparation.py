#!/usr/bin/env python3
"""Read one original successful First36-transition-image preparation artifact without executing it.

--run-metadata is JSON {"run": <original GitHub run object>,
                        "artifact": <original GitHub artifact object>}.
The output directory must not exist. Only the pinned metadata helper is imported; no constructor, encoder, proof or control module is imported.
"""
import argparse
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "research/41ada-actual196-direct36-transition-image"
WORKFLOW = ".github/workflows/research-41ada-direct36-transition-image-prepare.yml"
WORKSPACE = "/workspace/scratch/41adaf5a294f"
MAX_BYTES = 16 * 1024 * 1024
REQUIRED = {
    "direct36_transition_image_preparation_receipt.json", "manifest.json",
    "actions_preflight.json", "direct_actions_preflight.json",
    "materialization_receipt.json", "direct_overlay_receipt.json",
}
PROOF_READBACK = "1600e8152cbfd501d371eabc0214f4486049ecaaa1b20c2d3206a32f2f4d336a"
PROOF_PIN = "2d29824216af8a8b13b9bee7176493d33464cc6fea4a21478ca913f66d513c78"
PROOF_GUARD = "2318dc35aa75ecb6a87cf3e6b46f4483dec921d3678948dfcee924f72b1c5543"
CAPTURE = "a04de27d55cb72e1c87575107af25051fa6db24074f6aa12a382bb384005f3ea"
PARENT_PREPARATION = '91ae4f15791457b67568bb03db9d6d2810991adfe68d4796dcbef384b873a19b'
REACHABLE_READBACK = '979f52035272c34d4d5df83f1c1e6a80a7387132b30040f5ad3c632c00e7de1d'
REACHABLE_PIN = 'd6af506471cc7aade13e7329c38b4c88cf4b5111b55df6fa4f5f22aaa9455319'
REACHABLE_PIN_CANONICAL_SHA = '37ac821d56ce1f744663ac502d41a29b6b91695243e24653966d61350e931a7f'
REACHABLE_GUARD = 'dcd7e774ac14731f1b8346685cce5d78a0268959652bb89d104ff2fb82e3a325'
REACHABLE_ORDER = 'anchor20-symbol19-reachable-prefix-first-occurrence'
REACHABLE_IDENTITY_SHA = '642cc71b8334578abbe436e42c42c48bed1885d73718237d54e24293f4debab1'
ANCHOR_READBACK = "b4d026894137d12f043fe739f7e2b0e9d02e6fb8ccde3a8ac49ad56091d3c1cc"
ANCHOR_PIN = "94c17cfbf2d6599fa8f23de37ef869e2ab46f721cdab18bc72f387e81eafec16"
ANCHOR_GUARD = "d8f3295e6bacdf1b98ff275ff86a82a301d0a4a00d8e23b21547327a097f8d9b"
ORDER = "anchor20-symbol19-source-major-first-occurrence"
BASE_MANIFEST = "b12c1919e395c6571df02f682ff293427b71f95d3ba7a81ed1b4ceddbc5987f2"
OVERLAY_MANIFEST = "5e250848205acdb70ac239eac12b2768322feb760c0c819fb5773cd32c75f700"
BASE_DRIVER = "a3b19afa5539a30a0423c612dec39643eff1726bb228d07820ade87e68b7fab0"
OVERLAY_DRIVER = "e989dda63bc9d36757c554194cf1ed63171e620de501ef83e11a2442f210194d"
REPRESENTATION = "shared-native-incoming-profile-source-sets-before-output"


INACTIVE_READBACK = 'bbbb60662a669161e786c53026a8520612f584ff670d714b8d235be6881ef6d7'
INACTIVE_PIN = 'e8b92694b74b3c6c19f2305ae8288c6b2461ea77437a357703d4f2f5a0776ac9'
INACTIVE_PIN_CANONICAL_SHA = '3434dd74a08909be64525a07075ea502743433331ca3bd86ac78e40ab1b4b991'
INACTIVE_GUARD = '3694471c69bf90e8bb7c4de827379c1624566a34fdf9f84e057bb9ce139b7aa4'
INACTIVE_ORDER = 'anchor20-symbol19-slot11-inactive-tail-reset-start0'
INACTIVE_IDENTITY_SHA = '5ba2e4111effad84affab727dbdc6eb828910243f1a9d5fb1802e006305aca01'



PROFILE_ORDER = 'anchor20-profile27-rc-both-coordinates-raw4-active-support'
COLLECTOR_ORDER = 'existing-pool-collector-support-left-before-right-diagonal-once'
PROFILE_GUARD = '73c079b8d6648aa03a7a221ba8aef9beadfff3ccb9769656fdd25726245c6583'
PROFILE_ADAPTER = 'b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a'
COLLECTOR_ADAPTER = '4cb7a1c22a3e1acda364b92447dd6dd2e58f7828e1a0804005f365d802b4c948'
PROFILE_PIN = '63245a3e353e15f3d577d5f31e0f7326ff1c5ee85df45f90ede9104b144491ee'
PROFILE_PIN_CANONICAL_SHA = 'a8e1635d07413bcccddf06299b6c17c9bd4d08e4644156f2db9d44f1ade0a51e'
PROFILE_IDENTITY_SHA = 'e4227f4465c318cff481f4eb67a004d9c5e6c400e2a4da27c6fb02314c0db192'
PROFILE_READBACK = '7179d9bd8abea5549a389a1ebc59aa288182cbc7234a4f91c1da6b79318d85b1'
PROFILE_CONTROLS = '756d1424cd702907c983ec66b670498c33d006efeab2cef6f08ae0b046dd29bd'
SOURCE_FILES = None  # The actual complete count is frozen in operations_context.json.
PROFILE_FILES = 27


REVERSE_ORDER = 'source-set-major-a-b-then-target-input-major-a-b-output-order'
REVERSE_GUARD = '1f2843876d1588723be2359e8d904b3c6d431b08d1376a64cfb4b8563612caec'
REVERSE_ADAPTER = '5587a92235dea54683086df0dfad1d9a1e6a832888bca68393a13baff113f50b'
REVERSE_PIN = '0b235c24b63305b138fd30fc170aadbb025ed15833de75e8ac4ce278dbec44b6'
REVERSE_PIN_CANONICAL_SHA = '9ff2aee6305fcae2f032f69ba3a2704a3e1e75f42b806c72f33fdfd7e0a7cb0d'
REVERSE_IDENTITY_SHA = '95fd8f9228a32f3f67ec6e762f2ba2cfc7af3d9b9fb0efba1fb7b8132864c273'
REVERSE_IDENTITY_STATUS = 'PASS_BOUND_PROFILE_COLLECTOR_REVERSE'
REVERSE_READBACK = '06fbd36f55f782a12dd93ec26da2ea8229d899c6acaf61909874e313a48a5e71'
REVERSE_READBACK_STATUS = 'PASS_ACTUAL_REVERSE_PROFILE_COPY_READBACK'
REVERSE_CONTROLS = '3e813281a9c4641bf0259577ade01d0debba7324a797fc79a043437ba8399cd4'
REVERSE_FILES = 29
COMBINED_PROOF_FILES = 211

def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def positive_integer(value):
    return type(value) is int and value > 0


def is_digest(value, length=64):
    return isinstance(value, str) and re.fullmatch(r"[0-9a-f]{%d}" % length, value) is not None


def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result

    def invalid_constant(value):
        raise ValueError("Non-JSON numeric constant: " + value)

    value = json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                       parse_constant=invalid_constant)
    need(isinstance(value, dict), "A JSON object is required")
    return value


def bounded_file(path):
    need(path.is_file() and not path.is_symlink(), "A regular input file is required: " + str(path))
    size = path.stat().st_size
    need(0 < size <= MAX_BYTES, "Input file exceeds its bounded size")
    with path.open("rb") as handle:
        raw = handle.read(MAX_BYTES + 1)
    need(len(raw) == size, "Input file changed or exceeded its bound")
    return raw


def relative_path(text):
    need(isinstance(text, str) and text and "\\" not in text and ":" not in text and
         not any(ord(c) < 32 or ord(c) == 127 for c in text), "Unsafe relative path")
    path = PurePosixPath(text)
    need(not path.is_absolute() and path.parts and
         all(p not in ("", ".", "..") for p in path.parts) and path.as_posix() == text,
         "Noncanonical relative path")
    return path


def package_file(package, name):
    path = package.joinpath(*relative_path(name).parts)
    need(path.resolve().is_relative_to(package.resolve()), "Package path leaves its root")
    return bounded_file(path)


def same_json(a, b):
    return json.dumps(a, sort_keys=True, separators=(",", ":"), allow_nan=False) == json.dumps(b, sort_keys=True, separators=(",", ":"), allow_nan=False)

def compare_fields(value, expected, label):
    for key, wanted in expected.items():
        actual = value.get(key)
        need(type(actual) is type(wanted) and actual == wanted, label + ": " + key)



OPERATIONS_SUPPORT_SHA256 = "f15398e1e77c3a9a3b445373b0f3aaec59ae15b5e0b46c216c41c5baf7f50bd9"

def _ops(package):
    helper = Path(package) / "operations_support.py"
    helper_raw = helper.read_bytes()
    need(hashlib.sha256(helper_raw).hexdigest() == OPERATIONS_SUPPORT_SHA256,
         "Frozen transition-image operations helper differs")
    spec = importlib.util.spec_from_file_location("transition_image_operations_metadata", helper)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def check_run(metadata, source, artifact_id, artifact_sha):
    need(set(metadata) == {"run", "artifact"}, "Use the two original run/artifact metadata objects")
    run, artifact = metadata["run"], metadata["artifact"]
    need(isinstance(run, dict) and isinstance(artifact, dict), "Missing original GitHub metadata")
    compare_fields(run, {
        "status": "completed", "conclusion": "success", "run_attempt": 1,
        "event": "push", "head_branch": BRANCH, "head_sha": source,
        "path": WORKFLOW,
    }, "Original successful preparation run")
    need(positive_integer(run.get("id")) and
         isinstance(run.get("repository"), dict) and
         run["repository"].get("full_name") == REPOSITORY,
         "Wrong original run repository or ID")
    compare_fields(artifact, {
        "id": artifact_id, "expired": False,
        "name": "p196-direct36-transition-image-preparation-%d-1" % run["id"],
        "digest": "sha256:" + artifact_sha,
    }, "Original preparation artifact")
    need(positive_integer(artifact.get("size_in_bytes")) and
         artifact["size_in_bytes"] <= MAX_BYTES, "Artifact size exceeds 16 MiB")
    origin = artifact.get("workflow_run")
    need(isinstance(origin, dict), "Artifact workflow origin is absent")
    compare_fields(origin, {
        "id": run["id"], "head_sha": source, "head_branch": BRANCH,
    }, "Artifact/run linkage")
    if "repository_id" in origin:
        need(type(origin["repository_id"]) is int and
             origin["repository_id"] == run["repository"].get("id"), "Artifact repository differs")
    return run, artifact


def check_packet(package, proof_raw, anchored_raw, reachable_raw, inactive_raw, profile_raw, reverse_raw):
    manifest_raw = package_file(package, "manifest.json")
    manifest = strict_json(manifest_raw)
    operations = _ops(package)
    actual_context = operations.context(package)
    checked_manifest, checked_raw, _, _ = operations.verify_packet(
        package, parse_sources=False, verify_parent_program=False)
    need(checked_raw == manifest_raw and same_json(checked_manifest, manifest),
         "Exact strengthened metadata verification differs")
    compare_fields(manifest, {
        "schema": "p196-transition-image-direct36-v1",
        "status": "SOURCE_READY_FOR_RUNTIME_PREPARATION",
        "states": 36, "parent_states": 36, "required_workspace_root": WORKSPACE,
        "retained_completed_refinements": 6805,
        "full_original_closure_condition": True,
        "closure_representation": REPRESENTATION,
        "closure_clauses": 15247441, "global_safety_clauses": 97633,
        "four_case_constraints": False, "native_proof_capture_changed": False,
        "lean_equivalence_status": "CANONICAL_PASS_9_SOURCE_62_ENDPOINTS",
        "constructor_queries": 0, "controls_repeated": False,
        "proof_pin_sha256": PROOF_PIN,
        "anchored_successor_order": True,
        "reachable_cutoff_order": True,
        "anchored_order_lean_status": "FULL_PASS_4_SOURCE_16_ENDPOINTS",
        "anchored_clauses": 23956, "anchored_new_variables": 6096,
        "reachable_cutoff_lean_status": "FULL_PASS_4_SOURCE_10_ENDPOINTS",
        "reachable_clauses": 12951, "reachable_new_variables": 16,
        "reachable_literals": 2460166, "reachable_maximum_clause_length": 685,
        "inactive_tail_order": True,
        "inactive_tail_lean_status": "FULL_PASS_2_SOURCE_19_ENDPOINTS",
        "inactive_tail_clauses": 480, "inactive_tail_new_variables": 0,
        "inactive_tail_literals": 960, "inactive_tail_maximum_clause_length": 2,
        "cutoff_fixed_in_advance": False,
        'inactive_profile_order': True,
        'inactive_collector_order': True,
        'inactive_profile_lean_status': 'FULL_PASS_1_SOURCE_9_ENDPOINTS',
        'inactive_profile_clauses': 30736,
        'inactive_profile_new_variables': 0,
        'inactive_profile_literals': 61472,
        'inactive_profile_maximum_clause_length': 2,
        'inactive_collector_clauses': 361552,
        'inactive_collector_new_variables': 0,
        'inactive_collector_literals': 723104,
        'inactive_collector_maximum_clause_length': 2,
        'profile_support_added_clauses': 392288,
        'profile_support_added_variables': 0,
        "inactive_profile_proof_pin_sha256": PROFILE_PIN,
        "inactive_profile_proof_readback_sha256": PROFILE_READBACK,
        "inactive_profile_controls_sha256": PROFILE_CONTROLS,
        'reverse_profile_order': True,
        'reverse_profile_lean_status': 'FULL_PASS_1_SOURCE_4_ENDPOINTS',
        'reverse_profile_clauses': 90720,
        'reverse_profile_new_variables': 0,
        'reverse_profile_literals': 524880,
        'reverse_profile_maximum_clause_length': 12,
        "reverse_profile_proof_pin_sha256": REVERSE_PIN,
        "reverse_profile_proof_readback_sha256": REVERSE_READBACK,
        "reverse_profile_controls_sha256": REVERSE_CONTROLS,
    }, "Frozen First36-transition-image package")
    prepare_sha = digest(package_file(package, "prepare.py"))
    need(manifest.get("prepare_source_sha256") == prepare_sha, "Preparation source hash differs")
    for key, name in [
        ("source_derivation_sha256", "source_derivation.json"),
        ("predecessor_readback_sha256", "predecessor_readback.json"),
    ]:
        need(is_digest(manifest.get(key)) and
             digest(package_file(package, name)) == manifest[key], "Frozen package provenance differs")
    rows = manifest.get("files")
    need(isinstance(rows, list) and len(rows) == actual_context["source_files"], "The exact full bound source/evidence inventory is required")
    bindings = {}
    for entry in rows:
        need(isinstance(entry, dict) and set(entry) == {"path", "bytes", "sha256"},
             "Wrong source binding shape")
        name = entry["path"]
        need(name.startswith("dfa196_search/") and name not in bindings and
             type(entry["bytes"]) is int and entry["bytes"] >= 0 and is_digest(entry["sha256"]),
             "Duplicate or malformed source binding")
        raw = package_file(package, "source/" + name)
        need(len(raw) == entry["bytes"] and digest(raw) == entry["sha256"],
             "Frozen source/evidence bytes differ: " + name)
        bindings[name] = entry
    need(bindings["dfa196_search/native_proof_capture.py"]["sha256"] == CAPTURE and
         bindings["dfa196_search/incoming_profile_gate.py"]["sha256"] == PROOF_GUARD,
         "Reviewed proof guard or unchanged capture differs")
    need(bindings["dfa196_search/anchored_successor_gate.py"]["sha256"] == ANCHOR_GUARD,
         "Reviewed anchored proof guard differs")
    need(bindings["dfa196_search/reachable_cutoff_gate.py"]["sha256"] == REACHABLE_GUARD,
         "Reviewed reachable proof guard differs")
    need(bindings["dfa196_search/inactive_tail_gate.py"]["sha256"] == INACTIVE_GUARD,
         "Reviewed inactive-tail proof guard differs")
    need(digest(package_file(package, "inactive_tail_pin.json")) == INACTIVE_PIN,
         "Original inactive-tail pin bytes differ")
    need(bindings["dfa196_search/inactive_profile_gate.py"]["sha256"] == PROFILE_GUARD and
         bindings["dfa196_search/inactive_profile_adapter.py"]["sha256"] == PROFILE_ADAPTER and
         bindings["dfa196_search/inactive_collector_adapter.py"]["sha256"] == COLLECTOR_ADAPTER,
         "Reviewed profile-support guard or adapters differ")
    need(digest(package_file(package, "inactive_profile_pin.json")) == PROFILE_PIN and
         digest(package_file(package, "inactive_profile_controls/result.json")) == PROFILE_CONTROLS,
         "Original profile pin or new controls bytes differ")
    need(bindings["dfa196_search/reverse_profile_gate.py"]["sha256"] == REVERSE_GUARD and
         bindings["dfa196_search/reverse_profile_collector_adapter.py"]["sha256"] == REVERSE_ADAPTER,
         "Reviewed reverse guard or adapter differs")
    need(digest(package_file(package, "reverse_profile_pin.json")) == REVERSE_PIN and
         digest(package_file(package, "reverse_profile_controls/result.json")) == REVERSE_CONTROLS,
         "Original reverse pin or sole controls bytes differ")
    need(digest(proof_raw) == PROOF_READBACK, "Actual accepted proof readback differs")
    proof = strict_json(proof_raw)
    compare_fields(proof, {
        "status": "PASS_ACTUAL_NINE_MODULES_62_ENDPOINTS_BOUND",
        "pin_sha256": PROOF_PIN, "guard_sha256": PROOF_GUARD,
        "proof_invocations": 0, "solver_calls": 0, "semantic_control_replays": 0,
    }, "Actual 9/62 proof evidence")
    identity = proof.get("identity")
    need(isinstance(identity, dict), "Actual proof identity is absent")
    compare_fields(identity, {
        "status": "PASS_BOUND_INCOMING_PROFILE_NORMALIZATION_AND_FINITE_TABLE",
        "project": "IncomingProfileClosureNormalization", "modules": 9, "endpoints": 62,
        "lean_replayed_here": False, "constructor_queries": 0,
        "whole_repository_verification": False,
    }, "Exact proof identity")
    proof_files = proof.get("files")
    need(isinstance(proof_files, list) and len(proof_files) == 41, "Incomplete accepted proof file bindings")
    for entry in proof_files:
        need(same_json(bindings.get(entry["path"]), entry), "Proof file is not the exact frozen constructor input")
    need(digest(anchored_raw) == ANCHOR_READBACK, "Actual4/16 readback differs")
    anchored = strict_json(anchored_raw)
    compare_fields(anchored, {
        "status": "PASS_ACTUAL_4_16_AND_COMPLETE_RUN_COPY",
        "pin_sha256": ANCHOR_PIN, "guard_sha256": ANCHOR_GUARD,
        "verification_sha256": "d5ac73fbe1182f17fa362da897ed5a324b34bd693b5fc30032c0ce280b49b3aa",
        "all_bound_files_byte_equal": True, "source_compiles": 0,
        "kernel_replays": 0, "solver_queries": 0, "old_control_replays": 0,
    }, "Actual separate4/16 evidence")
    compare_fields(anchored.get("identity", {}), {
        "status": "PASS_BOUND_ANCHORED_SUCCESSOR_NORMALIZATION",
        "project": "AnchoredSuccessorOrder", "modules": 4, "endpoints": 16,
        "lean_replayed_here": False, "constructor_queries": 0,
        "whole_repository_verification": False,
    }, "Exact anchored proof identity")
    anchor_files = anchored.get("copied_evidence_files")
    need(isinstance(anchor_files, list) and len(anchor_files) == 60,
         "Incomplete separate4/16 proof payload")
    for entry in anchor_files:
        need(same_json(bindings.get(entry["path"]), entry), "Anchored proof file differs")
    need(digest(reachable_raw) == REACHABLE_READBACK, "Actual4/10 readback differs")
    reachable = strict_json(reachable_raw)
    compare_fields(reachable, {"status": 'PASS_ACTUAL_REACHABLE_CUTOFF_COPY_READBACK',
        "pin_sha256": REACHABLE_PIN, "guard_sha256": REACHABLE_GUARD,
        "module_count": 4, "endpoint_count": 10, "source_file_count": 57, "copied_file_count": 59,
        "original_inputs_unchanged": True, "checker_calls": 0, "compile_calls": 0,
        "proof_replays": 0, "solver_calls": 0, "old_controls": 0}, "Actual4/10 evidence")
    need(digest(json.dumps(reachable["identity"], sort_keys=True, separators=(",", ":"), allow_nan=False).encode()) == REACHABLE_IDENTITY_SHA,
         "Actual reachable identity differs")
    reach_files = reachable.get("source_files")
    need(isinstance(reach_files, dict) and len(reach_files) == 57,
         "Incomplete4/10 copied proof payload")
    for name, entry in reach_files.items():
        need(same_json(bindings.get(name), {"path": name, **entry}), "Reachable proof file differs")
    need(digest(inactive_raw) == INACTIVE_READBACK, "Actual2/19 readback differs")
    inactive = strict_json(inactive_raw)
    compare_fields(inactive, {"status": 'PASS_ACTUAL_INACTIVE_TAIL_COPY_READBACK',
        "pin_sha256": INACTIVE_PIN, "guard_sha256": INACTIVE_GUARD,
        "module_count": 2, "endpoint_count": 19, "source_file_count": 38,
        "copied_file_count": 40, "original_inputs_unchanged": True,
        "checker_calls": 0, "compile_calls": 0, "proof_replays": 0,
        "solver_calls": 0, "old_controls": 0}, "Actual separate2/19 evidence")
    need(digest(json.dumps(inactive["identity"], sort_keys=True, separators=(",", ":"), allow_nan=False).encode()) == INACTIVE_IDENTITY_SHA,
         "Actual inactive-tail identity differs")
    inactive_files = inactive.get("source_files")
    need(isinstance(inactive_files, dict) and len(inactive_files) == 38,
         "Incomplete2/19 original proof payload")
    for name, entry in inactive_files.items():
        need(same_json(bindings.get(name), {"path": name, **entry}), "Inactive-tail proof file differs")
    need(digest(profile_raw) == PROFILE_READBACK, "Actual separate1/9 readback differs")
    profile = strict_json(profile_raw)
    compare_fields(profile, {"status": "PASS_ACTUAL_INACTIVE_PROFILE_COPY_READBACK",
        "pin_sha256": PROFILE_PIN, "guard_sha256": PROFILE_GUARD,
        "module_count": 1, "endpoint_count": 9, "source_file_count": 27,
        "copied_file_count": 29, "original_inputs_unchanged": True,
        "checker_calls": 0, "compile_calls": 0, "proof_replays": 0,
        "solver_calls": 0, "old_controls": 0}, "Actual separate1/9 evidence")
    need(digest(json.dumps(profile["identity"],sort_keys=True,separators=(",",":"),allow_nan=False).encode()) == PROFILE_IDENTITY_SHA,
         "Actual simultaneous profile-support identity differs")
    profile_files = profile.get("source_files")
    need(isinstance(profile_files,dict) and len(profile_files) == PROFILE_FILES,
         "Incomplete1/9 original proof payload")
    for name,entry in profile_files.items():
        need(same_json(bindings.get(name), {"path": name, **entry}), "Profile-support proof file differs")
    need(digest(reverse_raw) == REVERSE_READBACK, "Actual separate1/4 readback differs")
    reverse = strict_json(reverse_raw)
    compare_fields(reverse, {"status": REVERSE_READBACK_STATUS,
        "pin_sha256": REVERSE_PIN, "guard_sha256": REVERSE_GUARD,
        "module_count": 1, "endpoint_count": 4, "source_file_count": REVERSE_FILES,
        "copied_file_count": REVERSE_FILES+2, "original_inputs_unchanged": True,
        "checker_calls": 0, "compile_calls": 0, "proof_replays": 0,
        "solver_calls": 0, "old_controls": 0}, "Actual separate1/4 evidence")
    need(digest(json.dumps(reverse["identity"],sort_keys=True,separators=(",",":"),allow_nan=False).encode()) == REVERSE_IDENTITY_SHA,
         "Actual reverse-collector identity differs")
    reverse_files = reverse.get("source_files")
    need(isinstance(reverse_files,dict) and len(reverse_files) == REVERSE_FILES,
         "Incomplete1/4 original proof payload")
    for name,entry in reverse_files.items():
        need(same_json(bindings.get(name), {"path": name, **entry}), "Reverse proof file differs")
    binding = strict_json(package_file(package, "source/dfa196_search/direct36_strengthened_profile_binding.json"))
    compare_fields(binding, {"states": 36, "completed_refinements": 6805,
                             "closure_representation": REPRESENTATION,
                             "four_case_constraints": False, "anchored_successor_order": ORDER}, "Recovered evidence binding")
    need(binding.get("reachable_cutoff_order") == REACHABLE_ORDER and
         digest(json.dumps(binding.get("reachable_cutoff_gate"), sort_keys=True, separators=(",", ":"), allow_nan=False).encode()) == REACHABLE_PIN_CANONICAL_SHA,
         "Actual reachable binding differs")
    need(binding.get("inactive_tail_order") == INACTIVE_ORDER and
         digest(json.dumps(binding.get("inactive_tail_gate"), sort_keys=True, separators=(",", ":"), allow_nan=False).encode()) == INACTIVE_PIN_CANONICAL_SHA,
         "Actual inactive-tail binding differs")
    need(binding.get("inactive_profile_order") == PROFILE_ORDER and
         binding.get("inactive_collector_order") == COLLECTOR_ORDER and
         digest(json.dumps(binding.get("inactive_profile_gate"),sort_keys=True,separators=(",",":"),allow_nan=False).encode()) == PROFILE_PIN_CANONICAL_SHA,
         "Actual profile-support binding differs")
    need(binding.get("reverse_profile_order") == REVERSE_ORDER and
         digest(json.dumps(binding.get("reverse_profile_gate"),sort_keys=True,separators=(",",":"),allow_nan=False).encode()) == REVERSE_PIN_CANONICAL_SHA,
         "Actual reverse-collector binding differs")
    return manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, profile, reverse, binding


def read_zip(raw):
    records, payloads, all_names = [], {}, set()
    total = 0
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        infos = archive.infolist()
        need(0 < len(infos) <= 128, "Unexpected ZIP entry count")
        for info in infos:
            need(info.orig_filename == info.filename and "\x00" not in info.filename,
                 "Nonliteral ZIP member name")
            is_directory = info.is_dir()
            canonical = info.filename[:-1] if is_directory else info.filename
            name = relative_path(canonical).as_posix()
            need(name not in all_names, "Duplicate ZIP member")
            all_names.add(name)
            kind = stat.S_IFMT(info.external_attr >> 16)
            need(kind in ((0, stat.S_IFDIR) if is_directory else (0, stat.S_IFREG)) and
                 not stat.S_ISLNK(info.external_attr >> 16), "ZIP special files and symlinks are forbidden")
            need(not info.flag_bits & 1 and
                 info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                 "Unexpected ZIP encryption or compression")
            if is_directory:
                need(info.file_size == 0, "Nonempty ZIP directory")
                records.append({"path": info.filename, "directory": True, "bytes": 0,
                                "compressed_bytes": info.compress_size,
                                "sha256": digest(b""), "crc32": "%08x" % info.CRC})
                continue
            base = PurePosixPath(name).name
            need(base in REQUIRED and base not in payloads, "Unexpected or repeated artifact basename")
            need(0 < info.file_size <= MAX_BYTES, "Unbounded ZIP member")
            total += info.file_size
            need(total <= MAX_BYTES, "ZIP expanded size exceeds 16 MiB")
            with archive.open(info) as handle:
                data = handle.read(info.file_size + 1)
            need(len(data) == info.file_size, "ZIP declared/readback size mismatch")
            payloads[base] = (name, data)
            records.append({"path": name, "basename": base, "bytes": len(data),
                            "compressed_bytes": info.compress_size,
                            "sha256": digest(data), "crc32": "%08x" % info.CRC})
        need(set(payloads) == REQUIRED and len(payloads) == 6, "The six exact preparation files are required")
        need(archive.testzip() is None, "ZIP CRC check failed")
    return payloads, records


def check_receipts(payloads, manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, profile, reverse, binding, source):
    need(payloads["manifest.json"][1] == manifest_raw, "Artifact manifest bytes differ from the frozen packet")
    preparation_raw = payloads["direct36_transition_image_preparation_receipt.json"][1]
    preparation = strict_json(preparation_raw)
    compare_fields(preparation, {
        "schema": "p196-direct36-transition-image-runtime-preparation-v1",
        "status": "PASS_DIRECT36_TRANSITION_IMAGE_RUNTIME_PREPARATION",
        "source_commit": source, "manifest_sha256": digest(manifest_raw),
        "prepare_source_sha256": prepare_sha, "states": 36, "parent_states": 36,
        "source_groups": 55, "closure_clauses": 15247441, "global_safety_clauses": 97633,
        "inherited_refinements": 6805, "inherited_inputs_unchanged": True,
        "four_case_constraints": False, "proof_capture_source_sha256": CAPTURE,
        "reused_preparation_receipt_sha256": PARENT_PREPARATION,
        "controls_repeated": False, "solver_calls": 0, "p196_native_queries": 0,
        "lean_started": False, "p196_status": "UNRESOLVED",
        "anchored_successor_order": ORDER,
        "reachable_cutoff_order": REACHABLE_ORDER,
        "anchored_order_lean_status": "FULL_PASS_4_SOURCE_16_ENDPOINTS",
        "anchored_clauses": 23956, "anchored_new_variables": 6096,
        "reachable_cutoff_lean_status": "FULL_PASS_4_SOURCE_10_ENDPOINTS",
        "reachable_clauses": 12951, "reachable_new_variables": 16,
        "reachable_literals": 2460166, "reachable_maximum_clause_length": 685,
        "inactive_tail_order": INACTIVE_ORDER,
        "inactive_tail_lean_status": "FULL_PASS_2_SOURCE_19_ENDPOINTS",
        "inactive_tail_clauses": 480, "inactive_tail_new_variables": 0,
        "inactive_tail_literals": 960, "inactive_tail_maximum_clause_length": 2,
        "cutoff_fixed_in_advance": False,
        'inactive_profile_order': 'anchor20-profile27-rc-both-coordinates-raw4-active-support',
        'inactive_collector_order': 'existing-pool-collector-support-left-before-right-diagonal-once',
        'inactive_profile_lean_status': 'FULL_PASS_1_SOURCE_9_ENDPOINTS',
        'inactive_profile_clauses': 30736,
        'inactive_profile_new_variables': 0,
        'inactive_profile_literals': 61472,
        'inactive_profile_maximum_clause_length': 2,
        'inactive_collector_clauses': 361552,
        'inactive_collector_new_variables': 0,
        'inactive_collector_literals': 723104,
        'inactive_collector_maximum_clause_length': 2,
        'profile_support_added_clauses': 392288,
        'profile_support_added_variables': 0,
        "inactive_profile_controls_sha256": PROFILE_CONTROLS,
        'reverse_profile_order': 'source-set-major-a-b-then-target-input-major-a-b-output-order',
        'reverse_profile_lean_status': 'FULL_PASS_1_SOURCE_4_ENDPOINTS',
        'reverse_profile_clauses': 90720,
        'reverse_profile_new_variables': 0,
        'reverse_profile_literals': 524880,
        'reverse_profile_maximum_clause_length': 12,
        "reverse_profile_controls_sha256": REVERSE_CONTROLS,
    }, "Original First36-transition-image preparation receipt")
    need(same_json(preparation.get("source_sha256"), manifest["files"]),
         "Original preparation does not bind the complete exact ordered file inventory")
    need(same_json(preparation.get("incoming_profile_gate"), proof["identity"]),
         "Preparation does not contain the exact actual 9/62 proof identity")
    need(same_json(preparation.get("anchored_successor_gate"), anchored["identity"]),
         "Preparation does not contain the exact separate4/16 proof identity")
    need(same_json(preparation.get("reachable_cutoff_gate"), reachable["identity"]),
         "Preparation does not contain the exact separate4/10 proof identity")
    need(same_json(preparation.get("inactive_tail_gate"), inactive["identity"]),
         "Preparation does not contain the exact separate2/19 proof identity")
    need(same_json(preparation.get("inactive_profile_gate"), profile["identity"]),
         "Preparation does not contain the exact separate1/9 proof identity")
    need(same_json(preparation.get("reverse_profile_gate"), reverse["identity"]),
         "Preparation does not contain the exact separate1/4 proof identity")
    need(same_json(preparation.get("profile_strengthened_gate"), manifest["strengthened_gate_identity"]) and
         preparation.get("operations_context_sha256") == manifest["operations_context_sha256"] and
         preparation.get("profile_strengthened_order") == "cutoff21-then-init-only-then-z-group-projection-then-rc-route-projection" and
         preparation.get("profile_strengthened_lean_status") == "FULL_PASS_5_SOURCE_29_ENDPOINTS" and
         preparation.get("profile_strengthened_copy_readback_sha256") == manifest["profile_strengthened_copy_readback_sha256"],
         "Original preparation must bind the actual five-proof simultaneous witness and original controls")
    need(same_json(preparation.get("transition_image_gate"), manifest["transition_image_gate_identity"]) and
         preparation.get("transition_image_order") == "existing-strengthened-then-image-definitions-input-output-projections" and
         preparation.get("transition_image_lean_status") == "FULL_PASS_1_SOURCE_4_ENDPOINTS" and
         preparation.get("transition_image_copy_readback_sha256") == manifest["transition_image_copy_readback_sha256"],
         "Original preparation must retain actual Image1/4 on the same Joint witness")
    base = strict_json(payloads["materialization_receipt.json"][1])
    compare_fields(base, {
        "status": "EXACT_BYTES_MATERIALIZED", "files": 54,
        "source_manifest_sha256": BASE_MANIFEST, "workspace_root": WORKSPACE,
        "solver_started": False, "lean_started": False,
    }, "Original base materialization")
    overlay = strict_json(payloads["direct_overlay_receipt.json"][1])
    compare_fields(overlay, {
        "status": "EXACT_OVERLAY_MATERIALIZED", "files": 16,
        "manifest_sha256": OVERLAY_MANIFEST, "base_manifest_sha256": BASE_MANIFEST,
        "solver_started": False, "lean_started": False,
    }, "Original overlay materialization")
    base_preflight = strict_json(payloads["actions_preflight.json"][1])
    compare_fields(base_preflight, {
        "status": "PASS_EXACT_PORTABILITY_PREFLIGHT", "manifest_sha256": BASE_MANIFEST,
        "driver_sha256": BASE_DRIVER,
        "input_sha256": "2e1c52854d1b51219c3d731efc3bc835ac20eecef5ef797794ba0848ef1b47c8",
        "cache_sha256": "e6534f4f8e7cbb8b4a21f02caabc968f85820f052dddcacfb4823a6671219aaf",
        "retained_native_refinements": 4935, "native_state_restored": False,
        "solver_started": False, "lean_started": False,
    }, "Original base preflight")
    direct = strict_json(payloads["direct_actions_preflight.json"][1])
    compare_fields(direct, {
        "status": "PASS_BOUND_FULL_CLOSURE_PREFLIGHT", "manifest_sha256": OVERLAY_MANIFEST,
        "driver_sha256": OVERLAY_DRIVER,
        "input_sha256": binding["samples"]["sha256"],
        "cache_sha256": binding["cache"]["sha256"],
        "recovery_receipt_sha256": binding["recovery_receipt"]["sha256"],
        "retained_completed_refinements": 6805, "native_queries": 0,
        "solver_started": False, "lean_replayed_here": False, "p196_status": "UNRESOLVED",
    }, "Original full-closure preflight")
    return preparation_raw


def write_new(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())
    need(path.read_bytes() == raw, "Output readback differs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact", required=True, type=Path)
    parser.add_argument("--artifact-id", required=True, type=int)
    parser.add_argument("--artifact-sha256", required=True)
    parser.add_argument("--run-metadata", required=True, type=Path)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--package", required=True, type=Path)
    parser.add_argument("--proof-readback", required=True, type=Path)
    parser.add_argument("--anchored-proof-readback", required=True, type=Path)
    parser.add_argument("--reachable-proof-readback", required=True, type=Path)
    parser.add_argument("--inactive-proof-readback", required=True, type=Path)
    parser.add_argument("--profile-proof-readback", required=True, type=Path)
    parser.add_argument("--reverse-proof-readback", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    operations = _ops(args.package)
    actual_context = operations.context(args.package)
    strengthened_context = operations.parent_context(args.package)
    strengthened_readback_raw = operations.raw(operations.parent_package(args.package), strengthened_context["copy_readback"])
    image_readback_raw = operations.raw(args.package, actual_context["copy_readback"])
    need(positive_integer(args.artifact_id) and is_digest(args.artifact_sha256) and
         is_digest(args.source_commit, 40), "Malformed original artifact/source identity")
    need(not args.output.exists() and not args.output.is_symlink(), "Output must be a new directory")
    metadata_raw = bounded_file(args.run_metadata)
    run, artifact = check_run(strict_json(metadata_raw), args.source_commit,
                              args.artifact_id, args.artifact_sha256)
    proof_raw = bounded_file(args.proof_readback)
    anchored_raw = bounded_file(args.anchored_proof_readback)
    reachable_raw = bounded_file(args.reachable_proof_readback)
    inactive_raw = bounded_file(args.inactive_proof_readback)
    profile_raw = bounded_file(args.profile_proof_readback)
    reverse_raw = bounded_file(args.reverse_proof_readback)
    manifest_raw, manifest, prepare_sha, proof, anchored, reachable, inactive, profile, reverse, binding = check_packet(args.package, proof_raw, anchored_raw, reachable_raw, inactive_raw, profile_raw, reverse_raw)
    archive_raw = bounded_file(args.artifact)
    need(len(archive_raw) == artifact["size_in_bytes"] and
         digest(archive_raw) == args.artifact_sha256, "Original artifact exact size/hash mismatch")
    payloads, member_records = read_zip(archive_raw)
    preparation_raw = check_receipts(payloads, manifest_raw, manifest, prepare_sha,
                                     proof, anchored, reachable, inactive, profile, reverse, binding, args.source_commit)
    result = {
        "schema": "p196-original-direct36-transition-image-preparation-artifact-readback-v1",
        "status": "PASS_ORIGINAL_DIRECT36_TRANSITION_IMAGE_PREPARATION_ARTIFACT_READBACK",
        "source_commit": args.source_commit, "run_id": run["id"], "run_attempt": 1,
        "branch": BRANCH, "workflow": WORKFLOW, "artifact_id": args.artifact_id,
        "artifact_name": artifact["name"], "artifact_bytes": len(archive_raw),
        "artifact_sha256": args.artifact_sha256, "artifact_crc_pass": True,
        "run_metadata_sha256": digest(metadata_raw),
        "manifest_sha256": digest(manifest_raw), "prepare_source_sha256": prepare_sha,
        "preparation_receipt_sha256": digest(preparation_raw),
        "source_file_bindings": manifest["files"], "source_files": len(manifest["files"]),
        "proof_readback_sha256": digest(proof_raw), "incoming_profile_gate": proof["identity"],
        "anchored_proof_readback_sha256": digest(anchored_raw),
        "anchored_successor_gate": anchored["identity"],
        "reachable_proof_readback_sha256": digest(reachable_raw),
        "reachable_cutoff_gate": reachable["identity"],
        "inactive_proof_readback_sha256": digest(inactive_raw),
        "inactive_tail_gate": inactive["identity"],
        "inactive_profile_proof_readback_sha256": digest(profile_raw),
        "inactive_profile_gate": profile["identity"],
        "inactive_profile_order": PROFILE_ORDER, "inactive_collector_order": COLLECTOR_ORDER,
        "inactive_profile_controls_sha256": PROFILE_CONTROLS,
        "reverse_profile_proof_readback_sha256": digest(reverse_raw),
        "reverse_profile_gate": reverse["identity"],
        "profile_strengthened_gate": manifest["strengthened_gate_identity"],
        "operations_context_sha256": operations.CONTEXT_SHA256,
        "profile_strengthened_copy_readback_sha256": digest(strengthened_readback_raw),
        "transition_image_gate": manifest["transition_image_gate_identity"],
        "transition_image_order": operations.IMAGE_ORDER,
        "transition_image_lean_status": "FULL_PASS_1_SOURCE_4_ENDPOINTS",
        "transition_image_copy_readback_sha256": digest(image_readback_raw),
        "operations_context_review_sha256": operations.CONTEXT_REVIEW_SHA256,
        "reverse_profile_order": REVERSE_ORDER,
        "reverse_profile_controls_sha256": REVERSE_CONTROLS,
        "members": member_records, "solver_calls": 0, "native_queries": 0,
        "lean_calls": 0, "controls_replayed": 0, "preparation_executions": 0,
        "original_receipt_bytes_preserved": True, "p196_status": "UNRESOLVED",
    }
    args.output.mkdir(parents=True, exist_ok=False)
    write_new(args.output / "original_preparation_artifact.zip", archive_raw)
    write_new(args.output / "run_metadata.json", metadata_raw)
    write_new(args.output / "proof_readback.json", proof_raw)
    write_new(args.output / "anchored_proof_readback.json", anchored_raw)
    write_new(args.output / "reachable_proof_readback.json", reachable_raw)
    write_new(args.output / "inactive_proof_readback.json", inactive_raw)
    write_new(args.output / "profile_proof_readback.json", profile_raw)
    write_new(args.output / "reverse_proof_readback.json", reverse_raw)
    write_new(args.output / "strengthened_proof_readback.json", strengthened_readback_raw)
    write_new(args.output / "transition_image_proof_readback.json", image_readback_raw)
    for name, raw in payloads.values():
        write_new(args.output / "members" / name, raw)
    result_raw = (json.dumps(result, indent=2) + "\n").encode()
    write_new(args.output / "artifact_readback.json", result_raw)
    pending = args.output / "preparation_pass.json.pending"
    write_new(pending, preparation_raw)
    os.link(pending, args.output / "preparation_pass.json")
    pending.unlink()
    print(json.dumps({
        "status": result["status"], "preparation_pass": str(args.output / "preparation_pass.json"),
        "preparation_receipt_sha256": digest(preparation_raw),
        "readback_sha256": digest(result_raw), "artifact_sha256": args.artifact_sha256,
        "source_files": len(manifest["files"]), "members": len(member_records), "preparation_files": 6,
        "proof_invocations": 0, "solver_calls": 0,
    }))


if __name__ == "__main__":
    main()
