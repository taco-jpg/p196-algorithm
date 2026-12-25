"""Launch the single reviewed36-state incoming-profile query after exact proof/preparation checks."""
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
                 if name.endswith("/direct36_tail_preparation_receipt.json") or
                 name == "direct36_tail_preparation_receipt.json"]
        need(len(files) == 1, "Preparation receipt is ambiguous")
        actual = archive.read(files[0])
        need(actual == expected_raw, "Original preparation receipt differs from reviewed copy")
    with (root / "direct36_tail_preparation_original.zip").open("xb") as handle:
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
    need(args.run_id.isdigit() and args.run_attempt == "1",
         "An existing attempt cannot be repeated")
    dispatch_raw = (package / "dispatch.json").read_bytes()
    dispatch = json.loads(dispatch_raw)
    need(dispatch["schema"] == "p196-reviewed-inactive-tail-direct36-dispatch-v1" and
         dispatch["status"] == "READY_AFTER_ACCEPTED_LEAN_AND_RUNTIME_PREPARATION" and
         dispatch["dispatch_number"] == 1 and dispatch["states"] == 36 and
         dispatch["native_query_repeated"] is False,
         "Not the reviewed distinct36-tail query")
    need(os.environ.get("GITHUB_REF_NAME") == "research/41ada-actual196-direct36-tail",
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
         manifest["cutoff_fixed_in_advance"] is False,
         "Construction scope differs")
    gate_raw = bound(package / "preparation_pass.json", dispatch["preparation_receipt_sha256"])
    gate = json.loads(gate_raw)
    need(gate["status"] == "PASS_DIRECT36_TAIL_RUNTIME_PREPARATION" and
         gate["source_commit"] == dispatch["preparation_source_commit"] and
         gate["manifest_sha256"] == sha(manifest_raw) and gate["source_sha256"] == manifest["files"] and
         gate["states"] == 36 and gate["parent_states"] == 36 and
         gate["p196_native_queries"] == gate["solver_calls"] == 0 and
         gate["controls_repeated"] is False and gate["lean_started"] is False and
         gate["inherited_inputs_unchanged"] is True and gate["inherited_refinements"] == 6805 and
         gate["four_case_constraints"] is False and gate["source_groups"] == 36 and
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
         gate["cutoff_fixed_in_advance"] is False,
         "Preparation did not accept this exact packet")
    review_raw = bound(package / "source_review.json", dispatch["source_review_sha256"])
    review = json.loads(review_raw)
    need(review["status"] == "PASS_DIRECT36_TAIL_CONSTRUCTION_SOURCE_REVIEW" and
         review["source_sha256"] == {row["path"]: row["sha256"] for row in manifest["files"]} and
         review["manifest_sha256"] == sha(manifest_raw) and
         review["prepare_source_sha256"] == manifest["prepare_source_sha256"] and
         review["launch_source_sha256"] == sha(Path(__file__).read_bytes()) and
         review["workflow_source_sha256"] == dispatch["workflow_source_sha256"],
         "Independent source review differs")
    need(dispatch["launch_source_sha256"] == sha(Path(__file__).read_bytes()),
         "Launch wrapper differs")
    workflow = package.parent.parent / ".github/workflows/research-41ada-direct36-tail-construct.yml"
    need(dispatch["workflow_source_sha256"] == sha(workflow.read_bytes()),
         "Workflow differs")
    original_preparation = preparation_artifact(
        args.root, gate_raw, dispatch["preparation_artifact"])
    bound(package / "prepare.py", manifest["prepare_source_sha256"])
    spec = importlib.util.spec_from_file_location(
        "direct36_tail_accepted_preparation", package / "prepare.py")
    prep = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(prep)
    materialization = prep.materialize(package, args.root)
    need(materialization["source_sha256"] == gate["source_sha256"] and
         materialization["manifest_sha256"] == gate["manifest_sha256"] and
         same_json(materialization["incoming_profile_gate"], gate["incoming_profile_gate"]) and
         same_json(materialization["anchored_successor_gate"], gate["anchored_successor_gate"]) and
         materialization["anchored_successor_order"] == gate["anchored_successor_order"] and
         same_json(materialization["reachable_cutoff_gate"], gate["reachable_cutoff_gate"]) and
         materialization["reachable_cutoff_order"] == gate["reachable_cutoff_order"] and
         same_json(materialization["inactive_tail_gate"], gate["inactive_tail_gate"]) and
         materialization["inactive_tail_order"] == gate["inactive_tail_order"] and
         materialization["p196_native_queries"] == materialization["solver_calls"] == 0,
         "Prepared overlay differs")
    import prefix_exclusion_direct36_tail as prefix
    resources = {"memory_mib": 6144, "total_seconds": 1800,
                 "solve_seconds": 1500, "storage_reserve_mib": 512}
    need(dispatch["resources"] == manifest["resources_proposed"] == resources,
         "Reviewed resources differ")
    binding = prefix.BINDING
    run_dir = args.root / "dfa196_search/runs" / (
        "direct36_tail_actions_" + args.run_id + "_" + args.run_attempt)
    command = [sys.executable, str(args.root / "dfa196_search/run_actual196_direct36_tail.py"),
        "--run-dir", str(run_dir), "--states", "36", "--memory-mib", "6144",
        "--total-seconds", "1800", "--solve-seconds", "1500", "--storage-reserve-mib", "512",
        "--samples", str(args.root / binding["samples"]["path"]),
        "--samples-sha256", binding["samples"]["sha256"],
        "--probe-cache", str(args.root / binding["cache"]["path"]),
        "--probe-cache-sha256", binding["cache"]["sha256"]]
    receipt = {"status": "LAUNCHING_ONE_REVIEWED36_INACTIVE_TAIL_QUERY",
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
        "dispatch_sha256": sha(dispatch_raw), "command": command, "resources": resources,
        "native_state_reused": False, "previous_queries_repeated": False,
        "controls_repeated": False, "p196_status": "UNRESOLVED"}
    with (args.root / "direct36_tail_dispatch_receipt.json").open("x") as handle:
        json.dump(receipt, handle, indent=2)
        handle.write("\n")
        handle.flush()
        os.fsync(handle.fileno())
    result = subprocess.run(command, check=False)
    raise SystemExit(result.returncode)

if __name__ == "__main__":
    main()
