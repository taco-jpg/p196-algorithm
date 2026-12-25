"""Freeze the inert reader against original GitHub First36-profile run metadata only.

This program copies and binds source text. It does not import or run the
reader, preparation, proof guards, query parser, solver, or Lean. The input pin
must contain the two original GitHub objects under exactly `run` and `commit`.
The resulting helper remains a separate artifact-intake step, owned by Root.
"""
import argparse
import ast
import hashlib
import json
import os
from pathlib import Path, PurePosixPath

HERE = Path(__file__).resolve().parent
TEMPLATE_SHA = 'e54aab55285ba564c625060f63b9b8ad10ebf2849b70fbf2d72984bcf4d4f00d'
MANIFEST_SHA = 'd9902317f95bc5a4b701200e1dd90fcd18d92c22e46b21d5f7e9f5d6d536a241'
SOURCE_REVIEW_SHA = 'c241d016165911b021e3ff03af0fcdf8fd344e566c97b5e15d579865b573a8e2'
ACTUAL_DISPATCH_SHA = '97ee5b04593332285dca18a30ad763811f968e839fc616dec4f06582f78fe63c'
ACTUAL_PREPARATION_METADATA_SHA = '442f1fe15adcd8fed6b66bcdd4ec4a18a0276ab496cda276a5592e520ff1ad19'
ACTUAL_PREPARATION_INTAKE_SHA = '816b6348ee4eaa1512a0aa1c5e6c900e1fee65c2c6faf99fe4b86e9122c2caf6'
ACTUAL_RUN_ID = 51716457918
ACTUAL_SOURCE_COMMIT = '743d8932ba21192f39e7b144edfb29d93678dea9'
PREPARE_SHA = '51458d272b5c543198114fa98c96402b44d7f3c36387c31d594c4d6354b02900'
LAUNCH_SHA = 'dabadb29652d2a1145833b9beab74e623f853198df5ee51675130deef997a387'
WORKFLOW_SHA = '80516127accb3ac6b0235fed5f415863eaad418495b3dde58095c36b3c58c227'
REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "research/41ada-actual196-direct36-profile"
WORKFLOW = ".github/workflows/research-41ada-direct36-profile-construct.yml"
ORDER = "anchor20-symbol19-source-major-first-occurrence"
REACHABLE_ORDER = 'anchor20-symbol19-reachable-prefix-first-occurrence'
INACTIVE_ORDER = 'anchor20-symbol19-slot11-inactive-tail-reset-start0'
PROFILE_ORDER = 'anchor20-profile27-rc-both-coordinates-raw4-active-support'
COLLECTOR_ORDER = 'existing-pool-collector-support-left-before-right-diagonal-once'
PROFILE_READBACK_SHA = '7179d9bd8abea5549a389a1ebc59aa288182cbc7234a4f91c1da6b79318d85b1'
PROFILE_CONTROLS_SHA = '756d1424cd702907c983ec66b670498c33d006efeab2cef6f08ae0b046dd29bd'
RESOURCES = {"memory_mib": 6144, "total_seconds": 1800, "solve_seconds": 1500, "storage_reserve_mib": 512}
MAX_SMALL = 16 * 1024**2


def need(value, message):
    if not value:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def exact(a, b):
    return json.dumps(a, sort_keys=True, separators=(",", ":"), allow_nan=False) == json.dumps(
        b, sort_keys=True, separators=(",", ":"), allow_nan=False)


def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result
    def bad_constant(value):
        raise ValueError("Nonfinite JSON value: " + value)
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=bad_constant)


def fields(value, expected, label):
    need(isinstance(value, dict), label + " is not an object")
    for key, item in expected.items():
        need(key in value and exact(value[key], item), label + " differs: " + key)


def is_hex(value, length):
    return isinstance(value, str) and len(value) == length and all(c in "0123456789abcdef" for c in value)


def read_file(root, name):
    need(isinstance(name, str) and "\\" not in name and "\0" not in name and
         not name.startswith("/") and all(p not in ("", ".", "..") for p in name.split("/")) and
         PurePosixPath(name).as_posix() == name, "Unsafe relative source path")
    root = root.resolve()
    path = root / name
    for current in [path, *path.parents]:
        need(not current.is_symlink(), "Symlink is not an immutable source file")
        if current == root:
            break
    need(path.resolve().is_relative_to(root) and path.is_file(), "Missing confined source: " + name)
    need(0 < path.stat().st_size <= MAX_SMALL, "Source size outside bound: " + name)
    return path.read_bytes()


def write(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as handle:
        handle.write(raw)
        handle.flush()
        os.fsync(handle.fileno())


def dump(path, value):
    write(path, (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode())


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--run-pin", type=Path, required=True)
    parser.add_argument("--package", type=Path, required=True)
    parser.add_argument("--source-review-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    SOURCE_REVIEW_SHA = args.source_review_sha256
    need(SOURCE_REVIEW_SHA == 'c241d016165911b021e3ff03af0fcdf8fd344e566c97b5e15d579865b573a8e2', "Exact completed independent source review differs")
    package = args.package.resolve()
    need(args.package.is_dir() and not args.package.is_symlink(), "Use the actual frozen package directory")
    need(not args.output.exists() and not args.output.resolve().is_relative_to(package) and
         not args.output.resolve().is_relative_to(HERE), "Use a fresh separate source-output directory")
    pin_raw = read_file(args.run_pin.parent, args.run_pin.name)
    pin = strict_json(pin_raw)
    need(isinstance(pin, dict) and set(pin) == {"run", "commit"},
         "Supply the original GitHub run and Git commit objects, not invented binding fields")
    run, commit = pin["run"], pin["commit"]
    fields(run, {"id": ACTUAL_RUN_ID, "head_sha": ACTUAL_SOURCE_COMMIT,
                 "run_attempt": 1, "event": "push", "head_branch": BRANCH, "path": WORKFLOW},
           "Original First36-profile run")
    need(type(run.get("id")) is int and run["id"] > 0 and is_hex(run.get("head_sha"), 40),
         "Missing actual original run ID/source commit")
    need(run.get("status") in ("queued", "in_progress", "completed"), "Unknown original run state")
    need(isinstance(run.get("repository"), dict) and run["repository"].get("full_name") == REPOSITORY,
         "Original run repository differs")
    fields(commit, {"sha": run["head_sha"]}, "Actual construction commit")
    parents = commit.get("parents")
    need(isinstance(parents, list) and len(parents) == 1 and isinstance(parents[0], dict) and
         is_hex(parents[0].get("sha"), 40), "Construction is not the exact single-parent preparation child")
    parent = parents[0]["sha"]
    manifest_raw = read_file(package, "manifest.json")
    need(sha(manifest_raw) == MANIFEST_SHA, "Reviewed frozen36 manifest differs")
    manifest = strict_json(manifest_raw)
    dispatch_raw = read_file(package, "dispatch.json")
    need(sha(dispatch_raw) == ACTUAL_DISPATCH_SHA, "Exact original dispatch bytes differ")
    dispatch = strict_json(dispatch_raw)
    preparation_source = dispatch.get("preparation_source_commit")
    need(is_hex(preparation_source, 40), "Original preparation source is absent")
    need(exact(dispatch, {'P196': 'UNRESOLVED',
 'accepted_proof_replays': 0,
 'cutoff_fixed_in_advance': False,
 'cutoff_interval': [20, 36],
 'dispatch_number': 1,
 'expected_parent_commit': 'c5abde95d2f938d23dd7e59ab4b9958c79bff218',
 'inactive_collector_added_clauses': 361552,
 'inactive_profile_added_clauses': 30736,
 'inactive_tail_added_clauses': 480,
 'inactive_tail_added_variables': 0,
 'launch_source_sha256': 'dabadb29652d2a1145833b9beab74e623f853198df5ee51675130deef997a387',
 'manifest_sha256': 'd9902317f95bc5a4b701200e1dd90fcd18d92c22e46b21d5f7e9f5d6d536a241',
 'native_query_repeated': False,
 'native_search_state_reused': False,
 'original36_query_repeated': False,
 'original36tail_query_repeated': False,
 'original_controls_repeated': False,
 'original_sample_probe_lineage_retained': True,
 'preparation_artifact': {'bytes': 139889,
                          'id': 17820894271,
                          'sha256': '2acd2c2840a0db3ba54c4dc02d8abd86282594f3b1a1d40e9565552d02afd54b'},
 'preparation_intake_sha256': '816b6348ee4eaa1512a0aa1c5e6c900e1fee65c2c6faf99fe4b86e9122c2caf6',
 'preparation_job_id': 159871401258,
 'preparation_receipt_sha256': '418527304e736c837f89c4e53a667ec109c06c4c342fe17a8c62d2e81700a2a8',
 'preparation_run_id': 51716096042,
 'preparation_source_commit': 'bd61fa6edaa1d6c8c44c029fa12a83e41adb716a',
 'profile_support_added_clauses': 392288,
 'profile_support_added_variables': 0,
 'resources': {'memory_mib': 6144,
               'solve_seconds': 1500,
               'storage_reserve_mib': 512,
               'total_seconds': 1800},
 'schema': 'p196-reviewed-inactive-profile-direct36-dispatch-v1',
 'source_review_sha256': 'c241d016165911b021e3ff03af0fcdf8fd344e566c97b5e15d579865b573a8e2',
 'states': 36,
 'status': 'READY_AFTER_ACCEPTED_LEAN_AND_RUNTIME_PREPARATION',
 'workflow_source_sha256': '80516127accb3ac6b0235fed5f415863eaad418495b3dde58095c36b3c58c227'}), "Exact actual original36-profile dispatch differs")
    need(dispatch["expected_parent_commit"] == parent and
         dispatch["preparation_source_commit"] == preparation_source and
         dispatch["source_review_sha256"] == SOURCE_REVIEW_SHA,
         "Original run, preparation, or independent-review relationship differs")
    need(type(dispatch.get("preparation_run_id")) is int and dispatch["preparation_run_id"] > 0,
         "Actual original preparation run is absent")
    prep_metadata_raw = read_file(package, "preparation_original_run.json")
    need(sha(prep_metadata_raw) == ACTUAL_PREPARATION_METADATA_SHA,
         "Original provider preparation metadata differs")
    prep_metadata = strict_json(prep_metadata_raw)
    fields(prep_metadata["run"], {"id": dispatch["preparation_run_id"], "run_attempt": 1,
        "event": "push", "status": "completed", "conclusion": "success",
        "head_sha": preparation_source, "head_branch": BRANCH,
        "path": ".github/workflows/research-41ada-direct36-profile-prepare.yml"},
        "Original successful first preparation attempt")
    fields(prep_metadata["artifact"], {"id": dispatch["preparation_artifact"]["id"],
        "size_in_bytes": dispatch["preparation_artifact"]["bytes"],
        "digest": "sha256:" + dispatch["preparation_artifact"]["sha256"]},
        "Original provider preparation artifact")
    fields(prep_metadata["artifact"]["workflow_run"], {"id": dispatch["preparation_run_id"],
        "head_sha": preparation_source}, "Original preparation artifact run")
    prep_intake_raw = read_file(package, "preparation_artifact_readback.json")
    need(sha(prep_intake_raw) == ACTUAL_PREPARATION_INTAKE_SHA == dispatch["preparation_intake_sha256"],
         "Original preparation intake bytes differ")
    prep_intake = strict_json(prep_intake_raw)
    fields(prep_intake, {"run_id": dispatch["preparation_run_id"], "run_attempt": 1,
        "source_commit": preparation_source, "run_metadata_sha256": ACTUAL_PREPARATION_METADATA_SHA,
        "manifest_sha256": MANIFEST_SHA, "preparation_receipt_sha256": dispatch["preparation_receipt_sha256"],
        "artifact_id": dispatch["preparation_artifact"]["id"],
        "artifact_sha256": dispatch["preparation_artifact"]["sha256"], "artifact_crc_pass": True,
        "solver_calls": 0, "native_queries": 0, "lean_calls": 0, "controls_replayed": 0},
        "Exact previously completed preparation intake")
    artifact = dispatch.get("preparation_artifact")
    need(isinstance(artifact, dict) and type(artifact.get("id")) is int and artifact["id"] > 0 and
         type(artifact.get("bytes")) is int and 0 < artifact["bytes"] <= MAX_SMALL and
         is_hex(artifact.get("sha256"), 64), "Original preparation artifact binding is incomplete")
    preparation_raw = read_file(package, "preparation_pass.json")
    need(sha(preparation_raw) == dispatch.get("preparation_receipt_sha256"), "Actual preparation receipt differs")
    preparation = strict_json(preparation_raw)
    fields(preparation, {
        "status": "PASS_DIRECT36_PROFILE_RUNTIME_PREPARATION",
        "source_commit": preparation_source, "manifest_sha256": MANIFEST_SHA, "prepare_source_sha256": PREPARE_SHA,
        "source_sha256": manifest["files"], "states": 36, "parent_states": 36, "source_groups": 40,
        "closure_clauses": 15247441, "global_safety_clauses": 97633,
        "anchored_clauses": 23956, "anchored_new_variables": 6096, "anchored_successor_order": ORDER,
        "anchored_order_lean_status": "FULL_PASS_4_SOURCE_16_ENDPOINTS",
        "reachable_cutoff_order": REACHABLE_ORDER,
        "reachable_cutoff_lean_status": "FULL_PASS_4_SOURCE_10_ENDPOINTS",
        "reachable_clauses": 12951, "reachable_new_variables": 16,
        "reachable_literals": 2460166, "reachable_maximum_clause_length": 685,
        "inactive_tail_order": INACTIVE_ORDER,
        "inactive_tail_lean_status": "FULL_PASS_2_SOURCE_19_ENDPOINTS",
        "inactive_tail_clauses": 480, "inactive_tail_new_variables": 0,
        "inactive_tail_literals": 960, "inactive_tail_maximum_clause_length": 2,
        "inactive_profile_order": PROFILE_ORDER, "inactive_collector_order": COLLECTOR_ORDER,
        "inactive_profile_lean_status": "FULL_PASS_1_SOURCE_9_ENDPOINTS",
        "inactive_profile_clauses": 30736, "inactive_profile_new_variables": 0,
        "inactive_profile_literals": 61472, "inactive_profile_maximum_clause_length": 2,
        "inactive_collector_clauses": 361552, "inactive_collector_new_variables": 0,
        "inactive_collector_literals": 723104, "inactive_collector_maximum_clause_length": 2,
        "profile_support_added_clauses": 392288, "profile_support_added_variables": 0,
        "inactive_profile_controls_sha256": PROFILE_CONTROLS_SHA,
        "cutoff_fixed_in_advance": False,
        "p196_native_queries": 0, "solver_calls": 0, "lean_started": False, "controls_repeated": False,
    }, "Actual successful original36_profile preparation")
    for name, expected in [("prepare.py", PREPARE_SHA), ("launch.py", LAUNCH_SHA),
                           ("source_review.json", SOURCE_REVIEW_SHA),
                           ("workflow_drafts/research-41ada-direct36-profile-construct.yml", WORKFLOW_SHA)]:
        need(sha(read_file(package, name)) == expected, "Reviewed source differs: " + name)
    review = strict_json(read_file(package, "source_review.json"))
    fields(review, {"status": "PASS_DIRECT36_PROFILE_CONSTRUCTION_SOURCE_REVIEW",
        "source_sha256": {r["path"]:r["sha256"] for r in manifest["files"]},
        "manifest_sha256": MANIFEST_SHA, "prepare_source_sha256": PREPARE_SHA,
        "launch_source_sha256": LAUNCH_SHA, "workflow_source_sha256": WORKFLOW_SHA},
        "Actual completed independent source review")
    need(sha(read_file(package, "inactive_tail_proof_readback.json")) == 'bbbb60662a669161e786c53026a8520612f584ff670d714b8d235be6881ef6d7',
         "Original actual2/19 readback differs")
    need(sha(read_file(package, "inactive_profile_proof_readback.json")) == PROFILE_READBACK_SHA,
         "Original actual1/9 readback differs")
    need(sha(read_file(package, "inactive_profile_controls/result.json")) == PROFILE_CONTROLS_SHA,
         "Original completed new controls differ")
    fields(prep_intake, {"inactive_profile_order": PROFILE_ORDER, "inactive_collector_order": COLLECTOR_ORDER,
        "inactive_profile_controls_sha256": PROFILE_CONTROLS_SHA}, "Original profile-support preparation intake")
    for filename, key in [("incoming_profile_proof_readback.json", "incoming_profile_gate"),
                          ("anchored_successor_proof_readback.json", "anchored_successor_gate"),
                          ("reachable_cutoff_proof_readback.json", "reachable_cutoff_gate"),
                          ("inactive_tail_proof_readback.json", "inactive_tail_gate"),
                          ("inactive_profile_proof_readback.json", "inactive_profile_gate")]:
        identity = strict_json(read_file(package, filename))["identity"]
        fields(preparation, {key: identity}, "Original separate accepted proof identity")
        fields(prep_intake, {key: identity}, "Original preparation-intake proof identity")
    rows = manifest.get("files")
    need(isinstance(rows, list) and len(rows) == 233, "Incomplete36-profile source/evidence manifest")
    seen = set()
    for row in rows:
        need(isinstance(row, dict) and set(row) == {"path", "bytes", "sha256"}, "Bad source/evidence row")
        name = row["path"]
        need(isinstance(name, str) and name.startswith("dfa196_search/") and name not in seen and
             type(row["bytes"]) is int and row["bytes"] > 0 and is_hex(row["sha256"], 64), "Bad source/evidence identity")
        seen.add(name)
        raw = read_file(package, "source/" + name)
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"], "Frozen source/evidence differs: " + name)

    template = read_file(HERE, "intake_original36_profile.py.txt")
    need(sha(template) == TEMPLATE_SHA, "Reviewed inert template differs")
    tree = ast.parse(template)
    source_maps = [node for node in tree.body if isinstance(node, ast.Assign) and
                   any(isinstance(target, ast.Name) and target.id == "READER_SHA" for target in node.targets)]
    need(len(source_maps) == 1, "Ambiguous literal reader-source map")
    reader_sha = ast.literal_eval(source_maps[0].value)
    need(isinstance(reader_sha, dict) and len(reader_sha) == 14, "Wrong original reader set")
    reader_files = {}
    for name, expected in reader_sha.items():
        need(isinstance(name, str) and name.replace("_", "").isalnum() and is_hex(expected, 64),
             "Malformed pinned reader")
        path = "reader_sources/" + name + ".py"
        raw = read_file(HERE, path)
        need(sha(raw) == expected, "Reviewed reader differs: " + name)
        ast.parse(raw)
        reader_files[path] = raw
    source_manifest = read_file(HERE, "reader_sources/source_manifest.json")
    need(sha(source_manifest) == "7e2d3ca78e82c26fddae6a23748453bca47364fcbafa8856aa1add3fc0bcb307",
         "Original independent checker source manifest differs")
    reader_files["reader_sources/source_manifest.json"] = source_manifest
    text = template.decode()
    edits = []
    for before, after in [
        ("ORIGINAL_RUN = None", "ORIGINAL_RUN = " + str(run["id"])),
        ("SOURCE_COMMIT = '__ACTUAL_PROFILE_SOURCE_COMMIT__'", "SOURCE_COMMIT = " + repr(run["head_sha"])),
        ("DISPATCH_SHA = '__ACTUAL_PROFILE_DISPATCH_SHA256__'", "DISPATCH_SHA = " + repr(sha(dispatch_raw))),
        ("PREPARATION_SOURCE_COMMIT = '__ACTUAL_PROFILE_PREPARATION_SOURCE__'", "PREPARATION_SOURCE_COMMIT = " + repr(preparation_source)),
        ("CONSTRUCTION_PARENT_COMMIT = '__ACTUAL_PROFILE_CONSTRUCTION_PARENT__'", "CONSTRUCTION_PARENT_COMMIT = " + repr(parent)),
    ]:
        need(text.count(before) == 1, "Run binding placeholder is ambiguous")
        at = text.index(before)
        edits.append({"offset": at, "before": before, "after": after})
        text = text[:at] + after + text[at + len(before):]
    need("__ACTUAL_PROFILE_" not in text, "Unbound actual original-run identity remains")
    ast.parse(text)
    restored = text
    for edit in reversed(edits):
        at = edit["offset"]
        need(restored[at:at + len(edit["after"])] == edit["after"], "Binding inverse mismatch")
        restored = restored[:at] + edit["before"] + restored[at + len(edit["after"]):]
    need(restored.encode() == template, "Binding changed non-identity source text")
    args.output.mkdir(parents=True)
    write(args.output / "intake_original36_profile.py", text.encode())
    for name, raw in reader_files.items():
        write(args.output / name, raw)
    write(args.output / "original_run_pin.json", pin_raw)
    write(args.output / "original_manifest.json", manifest_raw)
    write(args.output / "original_dispatch.json", dispatch_raw)
    write(args.output / "original_preparation_pass.json", preparation_raw)
    write(args.output / "original_preparation_run_metadata.json", prep_metadata_raw)
    write(args.output / "original_preparation_artifact_readback.json", prep_intake_raw)
    write(args.output / "original_source_review.json", read_file(package, "source_review.json"))
    dump(args.output / "source_binding_receipt.json", {
        "schema": "p196-first36_profile-terminal-reader-original-run-binding-v1",
        "status": "BOUND_SOURCE_ONLY_NO_ARTIFACT_INTAKE", "source_commit": run["head_sha"],
        "run_id": run["id"], "run_attempt": 1, "observed_run_status": run["status"],
        "construction_parent_commit": parent, "preparation_source_commit": preparation_source,
        "original_run_pin_sha256": sha(pin_raw),
        "manifest_sha256": MANIFEST_SHA, "dispatch_sha256": sha(dispatch_raw),
        "source_review_sha256": SOURCE_REVIEW_SHA,
        "actual_dispatch_sha256": ACTUAL_DISPATCH_SHA,
        "original_preparation_run_id": dispatch["preparation_run_id"],
        "original_preparation_metadata_sha256": ACTUAL_PREPARATION_METADATA_SHA,
        "original_preparation_intake_sha256": ACTUAL_PREPARATION_INTAKE_SHA,
        "inactive_tail_proof_readback_sha256": 'bbbb60662a669161e786c53026a8520612f584ff670d714b8d235be6881ef6d7',
        "inactive_profile_proof_readback_sha256": PROFILE_READBACK_SHA,
        "inactive_profile_controls_sha256": PROFILE_CONTROLS_SHA,
        "expected_query_clauses": 24990243, "expected_query_variables": 638502,
        "template_sha256": TEMPLATE_SHA, "bound_helper_sha256": sha(text.encode()),
        "binder_sha256": sha(Path(__file__).read_bytes()), "edits": edits,
        "inverse_restores_reviewed_template": True,
        "readers": [{"path": name, "bytes": len(raw), "sha256": sha(raw)} for name, raw in reader_files.items()],
        "artifact_intakes": 0, "query_scans": 0, "proof_guard_calls": 0, "solver_calls": 0,
        "Lean_calls": 0, "controls_executed": 0, "candidate_exports": 0,
        "candidate_consumer": "PENDING_DISTINCT36_PROFILE", "native_outcome_claimed": False,
    })
    print(json.dumps({"status": "BOUND_SOURCE_ONLY_NO_ARTIFACT_INTAKE", "run_id": run["id"],
                      "source_commit": run["head_sha"], "helper_sha256": sha(text.encode()),
                      "output": str(args.output)}, sort_keys=True))


if __name__ == "__main__":
    main()
