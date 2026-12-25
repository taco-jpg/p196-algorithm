"""Launch one fresh transition-image original36 query after seven inherited gates and actual Image1/4."""
import argparse
import datetime
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import subprocess
import sys
import urllib.error
import urllib.request
import zipfile

REACHABLE_IDENTITY_SHA = '642cc71b8334578abbe436e42c42c48bed1885d73718237d54e24293f4debab1'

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
SOURCE_FILES = None  # The exact bound source inventory is checked by operations_support.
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

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def same_json(a, b):
    return json.dumps(a, sort_keys=True, separators=(",", ":"), allow_nan=False) == json.dumps(b, sort_keys=True, separators=(",", ":"), allow_nan=False)

def need(ok, message):
    if not ok:
        raise ValueError(message)

def bound(path, digest):
    raw = Path(path).read_bytes()
    need(sha(raw) == digest, "Bound bytes differ: " + str(path))
    return raw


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

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def preparation_artifact(root, expected_raw, pin):
    need(type(pin["id"]) is int and pin["id"] > 0 and
         type(pin["bytes"]) is int and 0 < pin["bytes"] <= 16*1024**2 and
         isinstance(pin["sha256"], str) and len(pin["sha256"]) == 64 and
         all(c in "0123456789abcdef" for c in pin["sha256"]),
         "Invalid exact preparation archive pin")
    token = os.environ.pop("P196_ARTIFACT_TOKEN", None)
    need(bool(token), "Missing read-only Actions artifact credential")
    url = "https://api.github.com/repos/taco-jpg/p196-algorithm/actions/artifacts/" + str(pin["id"]) + "/zip"
    request = urllib.request.Request(url, headers={"Authorization": "Bearer " + token,
        "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28"})
    opener = urllib.request.build_opener(NoRedirect)
    try:
        with opener.open(request, timeout=60) as response:
            raw = response.read(pin["bytes"] + 1)
    except urllib.error.HTTPError as error:
        need(error.code in (301, 302, 303, 307, 308),
             "Artifact request failed: " + str(error.code))
        location = error.headers.get("Location", "")
        need(location.startswith("https://"), "Artifact redirect is not HTTPS")
        # The repository credential is absent from this signed-URL request.
        with urllib.request.urlopen(location, timeout=60) as response:
            raw = response.read(pin["bytes"] + 1)
    need(len(raw) == pin["bytes"] and sha(raw) == pin["sha256"],
         "Exact preparation ZIP differs")
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        files = [name for name in archive.namelist()
                 if name.endswith("/direct36_transition_image_preparation_receipt.json") or
                 name == "direct36_transition_image_preparation_receipt.json"]
        need(len(files) == 1, "Preparation receipt is ambiguous")
        actual = archive.read(files[0])
        need(actual == expected_raw, "Original preparation receipt differs from reviewed copy")
    with (root / "direct36_transition_image_preparation_original.zip").open("xb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())
    return {"artifact_id": pin["id"], "artifact_bytes": len(raw),
        "artifact_sha256": sha(raw), "receipt_sha256": sha(actual),
        "original_receipt_bytes_equal": True, "control_replay": False}

def main():
    need(__debug__, "Assertions must remain enabled")
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, required=True)
    parser.add_argument("--run-id", required=True)
    parser.add_argument("--run-attempt", required=True)
    args = parser.parse_args()
    package = Path(__file__).resolve().parent
    operations = _ops(package)
    actual_context = operations.context(package)
    strengthened_context = operations.parent_context(package)
    need(args.run_id.isdigit() and args.run_attempt == "1",
         "An existing attempt cannot be repeated")
    dispatch_raw = (package / "dispatch.json").read_bytes()
    dispatch = json.loads(dispatch_raw)
    need(dispatch["schema"] == "p196-reviewed-transition-image-direct36-dispatch-v1" and
         dispatch["status"] == "READY_AFTER_ACCEPTED_LEAN_AND_RUNTIME_PREPARATION" and
         dispatch["dispatch_number"] == 1 and dispatch["states"] == 36 and
         dispatch["native_query_repeated"] is False,
         "Not the reviewed distinct36-tail query")
    need(os.environ.get("GITHUB_REF_NAME") == "research/41ada-actual196-direct36-transition-image",
         "Wrong branch")
    parents = subprocess.check_output(
        ["git", "show", "-s", "--format=%P", "HEAD"], text=True).strip().split()
    need(parents == [dispatch["expected_parent_commit"]],
         "Not the original reviewed dispatch push")
    manifest_raw = bound(package / "manifest.json", dispatch["manifest_sha256"])
    manifest = json.loads(manifest_raw)
    need(str(args.root) == manifest["required_workspace_root"] == "/workspace/scratch/41adaf5a294f",
         "Different workspace")
    need(manifest["status"] == "SOURCE_READY_FOR_RUNTIME_PREPARATION" and
         manifest["states"] == 36 and manifest["four_case_constraints"] is False and
         manifest["full_original_closure_condition"] is True and
         manifest["native_proof_capture_changed"] is False and
         manifest["closure_representation"] == "shared-native-incoming-profile-source-sets-before-output" and
         manifest["closure_clauses"] == 15247441 and manifest["global_safety_clauses"] == 97633 and
         manifest["anchored_successor_order"] is True and
         manifest["anchored_order_lean_status"] == "FULL_PASS_4_SOURCE_16_ENDPOINTS" and
         manifest["anchored_clauses"] == 23956 and manifest["anchored_new_variables"] == 6096 and
         manifest["reachable_cutoff_order"] is True and
         manifest["reachable_cutoff_lean_status"] == "FULL_PASS_4_SOURCE_10_ENDPOINTS" and
         manifest["reachable_clauses"] == 12951 and manifest["reachable_new_variables"] == 16 and
         manifest["reachable_literals"] == 2460166 and manifest["reachable_maximum_clause_length"] == 685 and
         manifest["inactive_tail_order"] is True and
         manifest["inactive_tail_lean_status"] == "FULL_PASS_2_SOURCE_19_ENDPOINTS" and
         manifest["inactive_tail_clauses"] == 480 and manifest["inactive_tail_new_variables"] == 0 and
         manifest["inactive_tail_literals"] == 960 and manifest["inactive_tail_maximum_clause_length"] == 2 and
         manifest['inactive_profile_order'] == True and
         manifest['inactive_collector_order'] == True and
         manifest['inactive_profile_lean_status'] == 'FULL_PASS_1_SOURCE_9_ENDPOINTS' and
         manifest['inactive_profile_clauses'] == 30736 and
         manifest['inactive_profile_new_variables'] == 0 and
         manifest['inactive_profile_literals'] == 61472 and
         manifest['inactive_profile_maximum_clause_length'] == 2 and
         manifest['inactive_collector_clauses'] == 361552 and
         manifest['inactive_collector_new_variables'] == 0 and
         manifest['inactive_collector_literals'] == 723104 and
         manifest['inactive_collector_maximum_clause_length'] == 2 and
         manifest['profile_support_added_clauses'] == 392288 and
         manifest['profile_support_added_variables'] == 0 and
         manifest["inactive_profile_proof_pin_sha256"] == PROFILE_PIN and
         manifest["inactive_profile_proof_readback_sha256"] == PROFILE_READBACK and
         manifest["inactive_profile_controls_sha256"] == PROFILE_CONTROLS and
         manifest['reverse_profile_order'] == True and
         manifest['reverse_profile_lean_status'] == 'FULL_PASS_1_SOURCE_4_ENDPOINTS' and
         manifest['reverse_profile_clauses'] == 90720 and
         manifest['reverse_profile_new_variables'] == 0 and
         manifest['reverse_profile_literals'] == 524880 and
         manifest['reverse_profile_maximum_clause_length'] == 12 and
         manifest["reverse_profile_proof_pin_sha256"] == REVERSE_PIN and
         manifest["reverse_profile_proof_readback_sha256"] == REVERSE_READBACK and
         manifest["reverse_profile_controls_sha256"] == REVERSE_CONTROLS and
         manifest["cutoff_fixed_in_advance"] is False,
         "Construction scope differs")
    gate_raw = bound(package / "preparation_pass.json", dispatch["preparation_receipt_sha256"])
    gate = json.loads(gate_raw)
    operations.check_preparation_identity(package, gate)
    need(gate["status"] == "PASS_DIRECT36_TRANSITION_IMAGE_RUNTIME_PREPARATION" and
         gate["source_commit"] == dispatch["preparation_source_commit"] and
         gate["manifest_sha256"] == sha(manifest_raw) and gate["source_sha256"] == manifest["files"] and
         gate["states"] == 36 and gate["parent_states"] == 36 and
         gate["p196_native_queries"] == gate["solver_calls"] == 0 and
         gate["controls_repeated"] is False and gate["lean_started"] is False and
         gate["inherited_inputs_unchanged"] is True and gate["inherited_refinements"] == 6805 and
         gate["four_case_constraints"] is False and gate["source_groups"] == 55 and
         gate["closure_clauses"] == 15247441 and gate["global_safety_clauses"] == 97633 and
         gate["incoming_profile_gate"]["modules"] == 9 and gate["incoming_profile_gate"]["endpoints"] == 62 and
         gate["anchored_successor_gate"]["status"] == "PASS_BOUND_ANCHORED_SUCCESSOR_NORMALIZATION" and
         gate["anchored_successor_gate"]["modules"] == 4 and gate["anchored_successor_gate"]["endpoints"] == 16 and
         gate["anchored_successor_order"] == "anchor20-symbol19-source-major-first-occurrence" and
         gate["anchored_order_lean_status"] == "FULL_PASS_4_SOURCE_16_ENDPOINTS" and
         gate["anchored_clauses"] == 23956 and gate["anchored_new_variables"] == 6096 and
         gate["reachable_cutoff_gate"]["modules"] == 4 and gate["reachable_cutoff_gate"]["endpoints"] == 10 and
         sha(json.dumps(gate["reachable_cutoff_gate"], sort_keys=True, separators=(",", ":"), allow_nan=False).encode()) == REACHABLE_IDENTITY_SHA and
         gate["reachable_cutoff_order"] == 'anchor20-symbol19-reachable-prefix-first-occurrence' and
         gate["reachable_cutoff_lean_status"] == "FULL_PASS_4_SOURCE_10_ENDPOINTS" and
         gate["reachable_clauses"] == 12951 and gate["reachable_new_variables"] == 16 and
         gate["reachable_literals"] == 2460166 and gate["reachable_maximum_clause_length"] == 685 and
         gate["inactive_tail_gate"]["modules"] == 2 and gate["inactive_tail_gate"]["endpoints"] == 19 and
         sha(json.dumps(gate["inactive_tail_gate"], sort_keys=True, separators=(",", ":"), allow_nan=False).encode()) == INACTIVE_IDENTITY_SHA and
         gate["inactive_tail_order"] == 'anchor20-symbol19-slot11-inactive-tail-reset-start0' and
         gate["inactive_tail_lean_status"] == "FULL_PASS_2_SOURCE_19_ENDPOINTS" and
         gate["inactive_tail_clauses"] == 480 and gate["inactive_tail_new_variables"] == 0 and
         gate["inactive_tail_literals"] == 960 and gate["inactive_tail_maximum_clause_length"] == 2 and
         gate['inactive_profile_order'] == 'anchor20-profile27-rc-both-coordinates-raw4-active-support' and
         gate['inactive_collector_order'] == 'existing-pool-collector-support-left-before-right-diagonal-once' and
         gate['inactive_profile_lean_status'] == 'FULL_PASS_1_SOURCE_9_ENDPOINTS' and
         gate['inactive_profile_clauses'] == 30736 and
         gate['inactive_profile_new_variables'] == 0 and
         gate['inactive_profile_literals'] == 61472 and
         gate['inactive_profile_maximum_clause_length'] == 2 and
         gate['inactive_collector_clauses'] == 361552 and
         gate['inactive_collector_new_variables'] == 0 and
         gate['inactive_collector_literals'] == 723104 and
         gate['inactive_collector_maximum_clause_length'] == 2 and
         gate['profile_support_added_clauses'] == 392288 and
         gate['profile_support_added_variables'] == 0 and
         type(gate["inactive_profile_gate"]["modules"]) is int and gate["inactive_profile_gate"]["modules"] == 1 and
         type(gate["inactive_profile_gate"]["endpoints"]) is int and gate["inactive_profile_gate"]["endpoints"] == 9 and
         sha(json.dumps(gate["inactive_profile_gate"],sort_keys=True,separators=(",",":"),allow_nan=False).encode()) == PROFILE_IDENTITY_SHA and
         gate["inactive_profile_controls_sha256"] == PROFILE_CONTROLS and
         gate['reverse_profile_order'] == 'source-set-major-a-b-then-target-input-major-a-b-output-order' and
         gate['reverse_profile_lean_status'] == 'FULL_PASS_1_SOURCE_4_ENDPOINTS' and
         gate['reverse_profile_clauses'] == 90720 and
         gate['reverse_profile_new_variables'] == 0 and
         gate['reverse_profile_literals'] == 524880 and
         gate['reverse_profile_maximum_clause_length'] == 12 and
         type(gate["reverse_profile_gate"]["modules"]) is int and gate["reverse_profile_gate"]["modules"] == 1 and
         type(gate["reverse_profile_gate"]["endpoints"]) is int and gate["reverse_profile_gate"]["endpoints"] == 4 and
         sha(json.dumps(gate["reverse_profile_gate"],sort_keys=True,separators=(",",":"),allow_nan=False).encode()) == REVERSE_IDENTITY_SHA and
         gate["reverse_profile_controls_sha256"] == REVERSE_CONTROLS and
         gate["cutoff_fixed_in_advance"] is False,
         "Preparation did not accept this exact packet")
    review_raw = bound(package / "source_review.json", dispatch["source_review_sha256"])
    review = json.loads(review_raw)
    need(review["status"] == "PASS_DIRECT36_TRANSITION_IMAGE_CONSTRUCTION_SOURCE_REVIEW" and
         review["source_sha256"] == {row["path"]: row["sha256"] for row in manifest["files"]} and
         review["manifest_sha256"] == sha(manifest_raw) and
         review["prepare_source_sha256"] == manifest["prepare_source_sha256"] and
         review["launch_source_sha256"] == sha(Path(__file__).read_bytes()) and
         review["workflow_source_sha256"] == dispatch["workflow_source_sha256"],
         "Independent source review differs")
    need(dispatch.get("operations_context_sha256") == operations.CONTEXT_SHA256 and
         review.get("operations_context_sha256") == operations.CONTEXT_SHA256 and
         dispatch.get("profile_strengthened_copy_readback_sha256") == strengthened_context["copy_readback"]["sha256"],
         "Actual strengthened proof/control context is not independently launch-bound")
    need(dispatch.get("transition_image_copy_readback_sha256") == actual_context["copy_readback"]["sha256"] and
         review.get("transition_image_copy_readback_sha256") == actual_context["copy_readback"]["sha256"] and
         dispatch.get("operations_context_review_sha256") == operations.CONTEXT_REVIEW_SHA256 and
         review.get("operations_context_review_sha256") == operations.CONTEXT_REVIEW_SHA256,
         "Actual Image copy and independent context review are not launch-bound")
    need(dispatch["launch_source_sha256"] == sha(Path(__file__).read_bytes()),
         "Launch wrapper differs")
    workflow = package.parent.parent / ".github/workflows/research-41ada-direct36-transition-image-construct.yml"
    need(dispatch["workflow_source_sha256"] == sha(workflow.read_bytes()),
         "Workflow differs")
    completed_prepare = package.parent.parent / ".github/workflows/research-41ada-direct36-transition-image-prepare.yml"
    need(not completed_prepare.exists() and not completed_prepare.is_symlink(),
         "Completed preparation trigger must be retired in the sole native child")
    need(os.environ.get("GITHUB_RUN_ID") == args.run_id and
         os.environ.get("GITHUB_RUN_ATTEMPT") == args.run_attempt,
         "Original provider attempt must match the sole launch")
    original_preparation = preparation_artifact(
        args.root, gate_raw, dispatch["preparation_artifact"])
    bound(package / "prepare.py", manifest["prepare_source_sha256"])
    spec = importlib.util.spec_from_file_location(
        "direct36_transition_image_accepted_preparation", package / "prepare.py")
    prep = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(prep)
    materialization = prep.materialize(package, args.root)
    operations.check_preparation_identity(package, materialization)
    need(same_json(materialization["transition_image_gate"], gate["transition_image_gate"]),
         "Fresh Image metadata differs from the original accepted preparation")
    need(same_json(materialization["profile_strengthened_gate"], gate["profile_strengthened_gate"]),
         "Fresh metadata readback differs from the accepted preparation")
    need(materialization["source_sha256"] == gate["source_sha256"] and
         materialization["manifest_sha256"] == gate["manifest_sha256"] and
         same_json(materialization["incoming_profile_gate"], gate["incoming_profile_gate"]) and
         same_json(materialization["anchored_successor_gate"], gate["anchored_successor_gate"]) and
         materialization["anchored_successor_order"] == gate["anchored_successor_order"] and
         same_json(materialization["reachable_cutoff_gate"], gate["reachable_cutoff_gate"]) and
         materialization["reachable_cutoff_order"] == gate["reachable_cutoff_order"] and
         same_json(materialization["inactive_tail_gate"], gate["inactive_tail_gate"]) and
         materialization["inactive_tail_order"] == gate["inactive_tail_order"] and
         same_json(materialization["inactive_profile_gate"], gate["inactive_profile_gate"]) and
         materialization["inactive_profile_order"] == gate["inactive_profile_order"] and
         materialization["inactive_collector_order"] == gate["inactive_collector_order"] and
         materialization["inactive_profile_controls_sha256"] == gate["inactive_profile_controls_sha256"] and
         same_json(materialization["reverse_profile_gate"], gate["reverse_profile_gate"]) and
         materialization["reverse_profile_order"] == gate["reverse_profile_order"] and
         materialization["reverse_profile_controls_sha256"] == gate["reverse_profile_controls_sha256"] and
         materialization["p196_native_queries"] == materialization["solver_calls"] == 0,
         "Prepared overlay differs")
    import prefix_exclusion_direct36_strengthened_profile as prefix
    resources = {"memory_mib": 6144, "total_seconds": 1800,
                 "solve_seconds": 1500, "storage_reserve_mib": 512}
    need(dispatch["resources"] == manifest["resources_proposed"] == resources,
         "Reviewed resources differ")
    binding = prefix.BINDING
    run_dir = args.root / "dfa196_search/runs" / (
        "direct36_transition_image_actions_" + args.run_id + "_" + args.run_attempt)
    command = [sys.executable, str(args.root / "dfa196_search/run_actual196_direct36_transition_image.py"),
        "--run-dir", str(run_dir), "--states", "36", "--memory-mib", "6144",
        "--total-seconds", "1800", "--solve-seconds", "1500", "--storage-reserve-mib", "512",
        "--samples", str(args.root / binding["samples"]["path"]),
        "--samples-sha256", binding["samples"]["sha256"],
        "--probe-cache", str(args.root / binding["cache"]["path"]),
        "--probe-cache-sha256", binding["cache"]["sha256"]]
    receipt = {"status": "LAUNCHING_ONE_REVIEWED36_TRANSITION_IMAGE_QUERY",
        "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "run_id": args.run_id, "run_attempt": args.run_attempt,
        "source_commit": os.environ["GITHUB_SHA"],
        "manifest_sha256": sha(manifest_raw), "preparation_receipt_sha256": sha(gate_raw),
        "original_preparation_readback": original_preparation,
        "source_review_sha256": sha(review_raw),
        "incoming_profile_gate": materialization["incoming_profile_gate"],
        "anchored_successor_gate": materialization["anchored_successor_gate"],
        "anchored_successor_order": materialization["anchored_successor_order"],
        "reachable_cutoff_gate": materialization["reachable_cutoff_gate"],
        "reachable_cutoff_order": materialization["reachable_cutoff_order"],
        "inactive_tail_gate": materialization["inactive_tail_gate"],
        "inactive_tail_order": materialization["inactive_tail_order"],
        "inactive_profile_gate": materialization["inactive_profile_gate"],
        "inactive_profile_order": materialization["inactive_profile_order"],
        "inactive_collector_order": materialization["inactive_collector_order"],
        "inactive_profile_controls_sha256": materialization["inactive_profile_controls_sha256"],
        "reverse_profile_gate": materialization["reverse_profile_gate"],
        "profile_strengthened_gate": materialization["profile_strengthened_gate"],
        "profile_strengthened_order": operations.ORDER,
        "operations_context_sha256": operations.CONTEXT_SHA256,
        "profile_strengthened_copy_readback_sha256": strengthened_context["copy_readback"]["sha256"],
        "strengthened_predicted_accounting": materialization["strengthened_predicted_accounting"],
        "transition_image_gate": materialization["transition_image_gate"],
        "transition_image_order": operations.IMAGE_ORDER,
        "transition_image_lean_status": "FULL_PASS_1_SOURCE_4_ENDPOINTS",
        "transition_image_copy_readback_sha256": actual_context["copy_readback"]["sha256"],
        "transition_image_fixture_delta_N36": materialization["transition_image_fixture_delta_N36"],
        "reverse_profile_order": materialization["reverse_profile_order"],
        "reverse_profile_controls_sha256": materialization["reverse_profile_controls_sha256"],
        "dispatch_sha256": sha(dispatch_raw), "command": command, "resources": resources,
        "native_state_reused": False, "previous_queries_repeated": False,
        "controls_repeated": False, "p196_status": "UNRESOLVED"}
    with (args.root / "direct36_transition_image_dispatch_receipt.json").open("x") as handle:
        json.dump(receipt, handle, indent=2)
        handle.write("\n")
        handle.flush()
        os.fsync(handle.fileno())
    result = subprocess.run(command, check=False)
    raise SystemExit(result.returncode)

if __name__ == "__main__":
    main()
