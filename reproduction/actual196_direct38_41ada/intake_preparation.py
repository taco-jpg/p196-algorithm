#!/usr/bin/env python3
"""Read one original successful First38 preparation artifact without executing it.

--run-metadata is JSON {"run": <original GitHub run object>,
                        "artifact": <original GitHub artifact object>}.
The output directory must not exist. No package module is imported.
"""
import argparse
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import zipfile

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "research/41ada-actual196-direct38"
WORKFLOW = ".github/workflows/research-41ada-direct38-prepare.yml"
WORKSPACE = "/workspace/scratch/41adaf5a294f"
MAX_BYTES = 16 * 1024 * 1024
REQUIRED = {
    "direct38_preparation_receipt.json", "manifest.json",
    "actions_preflight.json", "direct_actions_preflight.json",
    "materialization_receipt.json", "direct_overlay_receipt.json",
}
PROOF_READBACK = "1600e8152cbfd501d371eabc0214f4486049ecaaa1b20c2d3206a32f2f4d336a"
PROOF_PIN = "2d29824216af8a8b13b9bee7176493d33464cc6fea4a21478ca913f66d513c78"
PROOF_GUARD = "2318dc35aa75ecb6a87cf3e6b46f4483dec921d3678948dfcee924f72b1c5543"
CAPTURE = "a04de27d55cb72e1c87575107af25051fa6db24074f6aa12a382bb384005f3ea"
PARENT_PREPARATION = "a67e06ba620ecccf2d33476486c60e21cb97b4449b4c5745ac88c5ab6634976d"
BASE_MANIFEST = "b12c1919e395c6571df02f682ff293427b71f95d3ba7a81ed1b4ceddbc5987f2"
OVERLAY_MANIFEST = "5e250848205acdb70ac239eac12b2768322feb760c0c819fb5773cd32c75f700"
BASE_DRIVER = "a3b19afa5539a30a0423c612dec39643eff1726bb228d07820ade87e68b7fab0"
OVERLAY_DRIVER = "e989dda63bc9d36757c554194cf1ed63171e620de501ef83e11a2442f210194d"
REPRESENTATION = "shared-native-incoming-profile-source-sets-before-output"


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


def compare_fields(value, expected, label):
    for key, wanted in expected.items():
        actual = value.get(key)
        need(type(actual) is type(wanted) and actual == wanted, label + ": " + key)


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
        "name": "p196-direct38-preparation-%d-1" % run["id"],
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


def check_packet(package, proof_raw):
    manifest_raw = package_file(package, "manifest.json")
    manifest = strict_json(manifest_raw)
    compare_fields(manifest, {
        "schema": "p196-incoming-profile-direct38-v1",
        "status": "SOURCE_READY_FOR_RUNTIME_PREPARATION",
        "states": 38, "parent_states": 35, "required_workspace_root": WORKSPACE,
        "retained_completed_refinements": 6805,
        "full_original_closure_condition": True,
        "closure_representation": REPRESENTATION,
        "closure_clauses": 17883941, "global_safety_clauses": 108757,
        "four_case_constraints": False, "native_proof_capture_changed": False,
        "lean_equivalence_status": "CANONICAL_PASS_9_SOURCE_62_ENDPOINTS",
        "constructor_queries": 0, "controls_repeated": False,
        "proof_pin_sha256": PROOF_PIN,
    }, "Frozen First38 package")
    prepare_sha = digest(package_file(package, "prepare.py"))
    need(manifest.get("prepare_source_sha256") == prepare_sha, "Preparation source hash differs")
    for key, name in [
        ("source_derivation_sha256", "source_derivation.json"),
        ("predecessor_readback_sha256", "predecessor_readback.json"),
    ]:
        need(is_digest(manifest.get(key)) and
             digest(package_file(package, name)) == manifest[key], "Frozen package provenance differs")
    rows = manifest.get("files")
    need(isinstance(rows, list) and len(rows) == 46, "Exactly 46 frozen source/evidence files are required")
    bindings = {}
    for entry in rows:
        need(isinstance(entry, dict) and set(entry) == {"path", "bytes", "sha256"},
             "Wrong source binding shape")
        name = entry["path"]
        need(name.startswith("dfa196_search/") and name not in bindings and
             positive_integer(entry["bytes"]) and is_digest(entry["sha256"]),
             "Duplicate or malformed source binding")
        raw = package_file(package, "source/" + name)
        need(len(raw) == entry["bytes"] and digest(raw) == entry["sha256"],
             "Frozen source/evidence bytes differ: " + name)
        bindings[name] = entry
    need(bindings["dfa196_search/native_proof_capture.py"]["sha256"] == CAPTURE and
         bindings["dfa196_search/incoming_profile_gate.py"]["sha256"] == PROOF_GUARD,
         "Reviewed proof guard or unchanged capture differs")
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
        need(bindings.get(entry["path"]) == entry, "Proof file is not the exact frozen constructor input")
    binding = strict_json(package_file(package, "source/dfa196_search/direct38_binding.json"))
    compare_fields(binding, {"states": 38, "completed_refinements": 6805,
                             "closure_representation": REPRESENTATION,
                             "four_case_constraints": False}, "Recovered evidence binding")
    return manifest_raw, manifest, prepare_sha, proof, binding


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


def check_receipts(payloads, manifest_raw, manifest, prepare_sha, proof, binding, source):
    need(payloads["manifest.json"][1] == manifest_raw, "Artifact manifest bytes differ from the frozen packet")
    preparation_raw = payloads["direct38_preparation_receipt.json"][1]
    preparation = strict_json(preparation_raw)
    compare_fields(preparation, {
        "schema": "p196-direct38-runtime-preparation-v1",
        "status": "PASS_DIRECT38_INCOMING_PROFILE_RUNTIME_PREPARATION",
        "source_commit": source, "manifest_sha256": digest(manifest_raw),
        "prepare_source_sha256": prepare_sha, "states": 38, "parent_states": 35,
        "source_groups": 27, "closure_clauses": 17883941, "global_safety_clauses": 108757,
        "inherited_refinements": 6805, "inherited_inputs_unchanged": True,
        "four_case_constraints": False, "proof_capture_source_sha256": CAPTURE,
        "reused_preparation_receipt_sha256": PARENT_PREPARATION,
        "controls_repeated": False, "solver_calls": 0, "p196_native_queries": 0,
        "lean_started": False, "p196_status": "UNRESOLVED",
    }, "Original First38 preparation receipt")
    need(preparation.get("source_sha256") == manifest["files"],
         "Original preparation does not bind all 46 exact ordered file entries")
    need(preparation.get("incoming_profile_gate") == proof["identity"],
         "Preparation does not contain the exact actual 9/62 proof identity")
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
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    need(positive_integer(args.artifact_id) and is_digest(args.artifact_sha256) and
         is_digest(args.source_commit, 40), "Malformed original artifact/source identity")
    need(not args.output.exists() and not args.output.is_symlink(), "Output must be a new directory")
    metadata_raw = bounded_file(args.run_metadata)
    run, artifact = check_run(strict_json(metadata_raw), args.source_commit,
                              args.artifact_id, args.artifact_sha256)
    proof_raw = bounded_file(args.proof_readback)
    manifest_raw, manifest, prepare_sha, proof, binding = check_packet(args.package, proof_raw)
    archive_raw = bounded_file(args.artifact)
    need(len(archive_raw) == artifact["size_in_bytes"] and
         digest(archive_raw) == args.artifact_sha256, "Original artifact exact size/hash mismatch")
    payloads, member_records = read_zip(archive_raw)
    preparation_raw = check_receipts(payloads, manifest_raw, manifest, prepare_sha,
                                     proof, binding, args.source_commit)
    result = {
        "schema": "p196-original-first38-preparation-artifact-readback-v1",
        "status": "PASS_ORIGINAL_DIRECT38_PREPARATION_ARTIFACT_READBACK",
        "source_commit": args.source_commit, "run_id": run["id"], "run_attempt": 1,
        "branch": BRANCH, "workflow": WORKFLOW, "artifact_id": args.artifact_id,
        "artifact_name": artifact["name"], "artifact_bytes": len(archive_raw),
        "artifact_sha256": args.artifact_sha256, "artifact_crc_pass": True,
        "run_metadata_sha256": digest(metadata_raw),
        "manifest_sha256": digest(manifest_raw), "prepare_source_sha256": prepare_sha,
        "preparation_receipt_sha256": digest(preparation_raw),
        "source_file_bindings": manifest["files"], "source_files": 46,
        "proof_readback_sha256": digest(proof_raw), "incoming_profile_gate": proof["identity"],
        "members": member_records, "solver_calls": 0, "native_queries": 0,
        "lean_calls": 0, "controls_replayed": 0, "preparation_executions": 0,
        "original_receipt_bytes_preserved": True, "p196_status": "UNRESOLVED",
    }
    args.output.mkdir(parents=True, exist_ok=False)
    write_new(args.output / "original_preparation_artifact.zip", archive_raw)
    write_new(args.output / "run_metadata.json", metadata_raw)
    write_new(args.output / "proof_readback.json", proof_raw)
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
        "source_files": 46, "members": len(member_records), "preparation_files": 6,
        "proof_invocations": 0, "solver_calls": 0,
    }))


if __name__ == "__main__":
    main()
