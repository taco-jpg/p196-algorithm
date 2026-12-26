#!/usr/bin/env python3
"""Capture original hosted registry-gate evidence without executing proof tools.

This collector only reads and exports data. It never edits a gate receipt,
imports project code, starts a subprocess, or infers a missing stage result.
The full original output remains the upload-artifact source.
"""
from pathlib import Path, PurePosixPath
import base64
import gzip
import hashlib
import json
import os
import re
import stat
import sys
import traceback
import zlib

ROOT = Path(__file__).resolve().parent
GROUPS = {"third_prefix_reset": (1, 1), "phase9_nine": (1, 1), "phase10_reset": (1, 1), "phase13_prefix": (1, 1), "phase21_terminal": (1, 1), "closing_small_pair": (1, 1), "aligned_zero": (1, 1), "phase3_carry": (2, 2)}
UTILITY_SHA256 = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
COMPILER_SHA256 = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_SHA256 = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
CHECKER_COMMIT = "e11f65c651edd58d68ba260015d2bfde5102cd7f"
LIMITS = {"cpu_seconds": 1200, "wall_seconds": 1210,
          "address_space_bytes": 8589934592, "threads": 1,
          "min_free_output_bytes": 64 * 1024**2}
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
CAPTURED = {}
CAPTURE_META = {}


def digest(data):
    return hashlib.sha256(data).hexdigest()


def safe(value):
    p = PurePosixPath(value)
    assert value and p.parts and not p.is_absolute() and ".." not in p.parts
    assert "\\" not in value and p.as_posix() == value
    return p


def regular(path):
    path = Path(path)
    s = path.lstat()
    assert stat.S_ISREG(s.st_mode) and not path.is_symlink(), str(path)
    return s


def signature(s):
    return (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_mode)


def read(path):
    path = Path(path)
    if path not in CAPTURED:
        before = regular(path)
        data = path.read_bytes()
        after = regular(path)
        assert signature(before) == signature(after) and len(data) == after.st_size
        CAPTURED[path] = data
        CAPTURE_META[path] = {"bytes": len(data), "sha256": digest(data),
                              "mode": stat.S_IMODE(after.st_mode),
                              "device": after.st_dev, "inode": after.st_ino,
                              "mtime_ns": after.st_mtime_ns}
    return CAPTURED[path]


def hash_file(path):
    path = Path(path)
    before = regular(path)
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    after = regular(path)
    assert signature(before) == signature(after)
    return {"bytes": after.st_size, "sha256": h.hexdigest(),
            "mode": stat.S_IMODE(after.st_mode),
            "device": after.st_dev, "inode": after.st_ino,
            "mtime_ns": after.st_mtime_ns}


def put(path, data):
    path = Path(path)
    assert not path.exists() and not path.is_symlink()
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(data)
    assert path.read_bytes() == data


def put_json(path, value):
    put(path, (json.dumps(value, indent=2) + "\n").encode())


RECOVERY_SOURCE = r'''#!/usr/bin/env python3
"""Reconstruct one exact original file from its lossless public chunks."""
from pathlib import Path, PurePosixPath
import gzip, hashlib, json, sys
if not __debug__:
    raise RuntimeError("Assertions must remain enabled")
assert len(sys.argv) in (2, 3)
manifest = Path(sys.argv[1]).resolve()
m = json.loads(manifest.read_bytes())
assert m["schema"] == "p196.lossless-file-gzip-chunks.v1"
def sha(b): return hashlib.sha256(b).hexdigest()
parts = []
for item in m["chunks"]:
    rel = PurePosixPath(item["path"])
    assert not rel.is_absolute() and ".." not in rel.parts and "\\" not in item["path"]
    assert rel.as_posix() == item["path"]
    b = manifest.parent.joinpath(*rel.parts).read_bytes()
    assert len(b) == item["bytes"] and sha(b) == item["sha256"]
    parts.append(b)
packed = b"".join(parts)
assert len(packed) == m["compressed_bytes"] and sha(packed) == m["compressed_sha256"]
raw = gzip.decompress(packed)
assert len(raw) == m["original_bytes"] and sha(raw) == m["original_sha256"]
name = PurePosixPath(m["original_name"])
assert len(name.parts) == 1 and name.name not in ("", ".", "..")
out = Path(sys.argv[2]) if len(sys.argv) == 3 else manifest.parent / name.name
assert not out.exists() and not out.is_symlink()
with out.open("xb") as stream: stream.write(raw)
assert out.read_bytes() == raw
print(json.dumps({"path": str(out), "bytes": len(raw), "sha256": sha(raw)}))
'''


def export_bytes(data, destination):
    """Use exact bytes below 64 MiB; otherwise use checked 6 MiB gzip parts."""
    destination = Path(destination)
    if len(data) < 64 * 1024**2:
        put(destination, data)
        return {"kind": "RAW", "path": destination.name,
                "bytes": len(data), "sha256": digest(data)}
    packed = gzip.compress(data, compresslevel=9, mtime=0)
    assert gzip.decompress(packed) == data
    chunk_dir = destination.parent / (destination.name + ".gzip-chunks")
    assert not destination.exists() and not chunk_dir.exists()
    chunk_dir.mkdir(parents=True)
    chunks = []
    for index, start in enumerate(range(0, len(packed), 6 * 1024**2)):
        part = packed[start:start + 6 * 1024**2]
        path = chunk_dir / ("part-" + str(index).zfill(4) + ".gzpart")
        put(path, part)
        chunks.append({"path": path.relative_to(destination.parent).as_posix(),
                       "bytes": len(part), "sha256": digest(part),
                       "git_blob_sha1": hashlib.sha1(
                           b"blob " + str(len(part)).encode() + b"\0" + part).hexdigest()})
    joined = b"".join((destination.parent / v["path"]).read_bytes() for v in chunks)
    assert joined == packed and gzip.decompress(joined) == data
    manifest = {"schema": "p196.lossless-file-gzip-chunks.v1",
                "original_name": destination.name, "original_bytes": len(data),
                "original_sha256": digest(data), "encoding": "gzip-chunks",
                "compressed_bytes": len(packed), "compressed_sha256": digest(packed),
                "chunk_bytes": 6 * 1024**2, "chunks": chunks,
                "original_file_preserved_in_artifact": True,
                "reconstruction_checked_against_original": True,
                "proof_or_query_execution": False}
    put_json(destination.with_name(destination.name + ".transport.json"), manifest)
    recovery = destination.parent / "recover_original_file.py"
    if recovery.exists():
        assert recovery.read_bytes() == RECOVERY_SOURCE.encode()
    else:
        put(recovery, RECOVERY_SOURCE.encode())
    return {"kind": "LOSSLESS_GZIP_CHUNKS", "original_name": destination.name,
            "manifest": destination.name + ".transport.json",
            "recovery_script": recovery.name, "bytes": len(data),
            "sha256": digest(data), "chunks": len(chunks)}


def axioms(data, endpoints):
    text = data.decode("utf-8")
    found = {}
    for name, body in re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", text):
        if name in endpoints:
            assert name not in found
            found[name] = [v.strip() for v in body.split(",") if v.strip()]
    for name in re.findall(r"'([^']+)' does not depend on any axioms", text):
        if name in endpoints:
            assert name not in found
            found[name] = []
    assert set(found) == set(endpoints)
    assert all(set(v) <= ALLOWED_AXIOMS for v in found.values())
    return found


def encoded(data):
    packed = zlib.compress(data, 9)
    assert zlib.decompress(packed) == data
    return {"bytes": len(data), "sha256": digest(data),
            "encoding": "zlib+base64", "data": base64.b64encode(packed).decode()}


def validate_context(plan, group, host, controls, gate, observed):
    count, endpoint_count = GROUPS[group]
    assert plan["group"] == group and len(plan["modules"]) == 369
    assert len(plan["targets"]) == len(plan["target_order"]) == count
    assert sum(len(v["endpoints"]) for v in plan["targets"].values()) == endpoint_count
    assert set(plan["targets"]) == set(plan["target_order"])
    assert not set(plan["modules"]) & set(plan["targets"])
    assert plan["strict_limits"] == LIMITS
    assert host / safe(plan["output_path"]) == gate
    assert plan["utility_sha256"] == UTILITY_SHA256
    assert plan["checker_commit"] == CHECKER_COMMIT
    registry_raw = read(controls / "ACCEPTED_PAIR_REGISTRY.json")
    assert digest(registry_raw) == plan["registry_sha256"]
    registry = json.loads(registry_raw)
    expected = {(v["module"], v["source_sha256"], v["object_sha256"])
                for v in registry["pairs"]}
    current = {(n, v["source_sha256"], v["object_sha256"])
               for n, v in plan["modules"].items()}
    assert registry["count"] == 369 and len(expected) == 369 and expected == current
    observed["control_files"] = {}
    required = dict(plan["control_hashes"])
    for rel, wanted in plan["provenance_hashes"].items():
        if rel in required:
            assert required[rel] == wanted
        required[rel] = wanted
    for rel, wanted in {
        "strict_registry_gate.py": plan["controller_sha256"],
        "utility.py": UTILITY_SHA256,
        "ACCEPTED_PAIR_REGISTRY.json": plan["registry_sha256"]
    }.items():
        if rel in required:
            assert required[rel] == wanted
        required[rel] = wanted
    for rel, wanted in required.items():
        path = controls / safe(rel)
        data = read(path)
        assert digest(data) == wanted and not regular(path).st_mode & 0o222
        observed["control_files"][rel] = dict(CAPTURE_META[path])
    observed["input_pairs"] = {}
    for name, binding in plan["modules"].items():
        rel = name.replace(".", "/")
        assert binding["source"] == "sources/" + rel + ".lean"
        assert binding["object"] == "lib/" + rel + ".olean"
        pair = {}
        for kind in ("source", "object"):
            input_rel = safe(binding[kind + "_input_path"])
            assert input_rel.parts[0] == "accepted_inputs"
            original = host / input_rel
            copied = gate / "payload" / safe(binding[kind])
            a, b = hash_file(original), hash_file(copied)
            assert a["sha256"] == b["sha256"] == binding[kind + "_sha256"]
            assert a["bytes"] == b["bytes"] and a["mode"] == b["mode"]
            assert not a["mode"] & 0o222
            assert not os.path.samefile(original, copied) and copied.stat().st_nlink == 1
            pair[kind] = {"input_path": str(original), "payload_path": str(copied),
                          "expected_sha256": binding[kind + "_sha256"],
                          "original": a, "payload": b}
        observed["input_pairs"][name] = pair
    ready = set(plan["modules"])
    for name in plan["target_order"]:
        binding = plan["targets"][name]
        rel = name.replace(".", "/")
        assert binding["source"] == "sources/" + rel + ".lean"
        assert binding["object"] == "lib/" + rel + ".olean"
        assert all(i in ready for i in binding["imports"] if i.startswith("P196."))
        source = controls / safe(binding["control_source"])
        assert digest(read(source)) == binding["source_sha256"]
        assert binding["source_reviews"]
        for item in binding["source_reviews"]:
            assert item["status"] == "SOURCE_REVIEWED_STRICT_PENDING"
            assert digest(read(controls / safe(item["control_path"]))) == item["sha256"]
        ready.add(name)
    compiler = host / safe(plan["compiler_path"])
    checker = host / safe(plan["checker_path"])
    observed["runtime"] = {"compiler": hash_file(compiler), "checker": hash_file(checker)}
    assert observed["runtime"]["compiler"]["sha256"] == COMPILER_SHA256
    assert observed["runtime"]["checker"]["sha256"] == CHECKER_SHA256
    return compiler, checker


def validate_complete(index, name, plan, master, gate, controls,
                      compiler, checker, preceding, files):
    binding = plan["targets"][name]
    receipt_path = gate / ("target-" + str(index) + ".json")
    target_raw = read(receipt_path)
    target = json.loads(target_raw)
    assert master["targets"][name] == target
    assert target["module"] == name and target["status"] == "passed"
    assert target["stage"] == "complete"
    assert target["completed_predecessors"] == plan["target_order"][:index]
    assert target["predecessor_objects"] == preceding
    assert target["endpoints"] == binding["endpoints"]
    for key in ("source_unchanged", "object_unchanged",
                "object_unchanged_after_replay",
                "strict_object_and_replayed_object_identical"):
        assert target[key] is True
    source = gate / "payload" / safe(binding["source"])
    obj = gate / "payload" / safe(binding["object"])
    assert target["source"] == str(source) and target["object"] == str(obj)
    source_raw, object_raw = read(source), read(obj)
    assert object_raw and not regular(obj).st_mode & 0o222
    assert digest(source_raw) == binding["source_sha256"] == target["source_sha256"]
    assert source_raw == read(controls / safe(binding["control_source"]))
    assert digest(object_raw) == target["object_sha256"]
    audit = gate / ("AuditTarget" + str(index) + ".lean")
    audit_raw = read(audit)
    expected_audit = ("import " + name + "\n" +
                      "".join("#print axioms " + e + "\n" for e in binding["endpoints"])).encode()
    assert audit_raw == expected_audit and digest(audit_raw) == target["audit_source_sha256"]
    stage_defs = [
        ("strict-build-" + str(index), "build",
         [str(compiler), "-j1", "-DwarningAsError=true", "-o", str(obj), str(source)]),
        ("official-same-object-replay-" + str(index), "replay", [str(checker), name]),
        ("audit-imported-endpoints-" + str(index), "endpoint_audit",
         [str(compiler), "-j1", "-DwarningAsError=true", str(audit)])
    ]
    stage_records = []
    local_files = {
        "gate/" + receipt_path.name: target_raw,
        "gate/payload/" + binding["source"]: source_raw,
        "gate/payload/" + binding["object"]: object_raw,
        "gate/" + audit.name: audit_raw
    }
    found_axioms = {}
    for stem, field, command in stage_defs:
        receipt = gate / (stem + ".json")
        log = gate / (stem + ".log")
        raw, log_raw = read(receipt), read(log)
        action = json.loads(raw)
        assert action == target[field] and master["actions"].count(action) == 1
        assert action["name"] == stem and action["command"] == command
        assert action["cwd"] == str(gate / "payload" / "sources")
        assert action["status"] == "passed" and action["exit_code"] == 0
        assert action["wall_timeout"] is False
        assert action["cpu_limit_seconds"] == 1200 and action["wall_limit_seconds"] == 1210
        assert action["address_space_limit_bytes"] == 8589934592
        assert action["LEAN_NUM_THREADS"] == "1" and len(action["cpu_affinity"]) == 1
        assert action["cpu_affinity"] == master["preflight_cpu_affinity"]
        assert action["LEAN_PATH"] == str(gate / "payload" / "lib")
        assert action["log"] == str(log) and action["log_sha256"] == digest(log_raw)
        if field in ("build", "endpoint_audit"):
            found_axioms[field] = axioms(log_raw, binding["endpoints"])
        local_files["gate/" + receipt.name] = raw
        local_files["gate/" + log.name] = log_raw
        stage_records.append({"name": stem, "receipt_sha256": digest(raw),
                              "log_sha256": digest(log_raw), "exit_code": 0})
    assert found_axioms["build"] == found_axioms["endpoint_audit"]
    assert target["build_axioms"] == target["axioms"] == found_axioms["build"]
    for key, value in local_files.items():
        assert key not in files
        files[key] = value
    return {"module": name, "index": index, "source_sha256": digest(source_raw),
            "object_sha256": digest(object_raw), "receipt_sha256": digest(target_raw),
            "endpoints": binding["endpoints"], "axioms": target["axioms"],
            "stages": stage_records, "source_path": "gate/payload/" + binding["source"],
            "object_path": "gate/payload/" + binding["object"],
            "receipt_path": "gate/" + receipt_path.name}


def main():
    if not __debug__:
        raise RuntimeError("Assertions must remain enabled")
    assert len(sys.argv) == 2 and sys.argv[1] in GROUPS
    group = sys.argv[1]
    assert digest(read(Path(__file__))) == os.environ["COLLECTOR_SHA256"]
    plan_pin = os.environ["PINS_SHA256"]
    assert re.fullmatch(r"[0-9a-f]{64}", plan_pin)
    run_id, attempt = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_RUN_ATTEMPT"]
    assert run_id.isdigit() and attempt.isdigit()
    host = Path(os.environ["RUNNER_TEMP"]).resolve() / "p196-hosted-registry-continuation26"
    controls = host / "controls"
    gate = host / "outputs" / ("hosted_registry_continuation26_" + group + "_attempt01")
    repo = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    assert ROOT == repo / "research/ci/2fda_hosted_registry_continuation26"
    wrapper_raw = read(ROOT / "hosted_pins.json")
    assert digest(wrapper_raw) == os.environ["HOSTED_PINS_SHA256"]
    wrapper = json.loads(wrapper_raw)
    assert wrapper["branch"] == os.environ["GITHUB_REF_NAME"]
    assert wrapper["collector_sha256"] == os.environ["COLLECTOR_SHA256"]
    assert wrapper["groups"] == {k: list(v) for k, v in GROUPS.items()}
    prefix = safe(wrapper["report_prefix"])
    assert prefix.parts[:2] == ("reports", "research")
    report_relative = (prefix / (run_id + "_" + attempt) / group).as_posix()
    assert os.environ["REPORT_RELATIVE_PATH"] == report_relative
    destination = repo / safe(report_relative)
    assert not destination.exists() and not destination.is_symlink()
    assert not destination.is_relative_to(host)
    destination.mkdir(parents=True)
    report = {
        "schema": "p196.hosted-registry-recovery.actual-collection.v1",
        "group": group, "source_commit": os.environ.get("GITHUB_SHA"),
        "run_id": run_id, "run_attempt": attempt, "gate_output_path": str(gate),
        "expected_plan_sha256": plan_pin,
        "collector_sha256": digest(read(Path(__file__))),
        "original_master_status": None, "original_completed_targets": None,
        "original_process_returncode": None, "exported_complete_targets": [],
        "acceptance_claimed": False, "accepted_input_count_expected": 369,
        "accepted_dependency_binary_copies_in_report": 0,
        "proof_tool_invocations": 0, "project_helper_invocations": 0,
        "query_invocations": 0, "original_files_modified": False,
        "full_original_output_is_artifact_source": True,
        "observations": {}, "capture_errors": [], "validation_errors": []
    }
    context_files = {}
    gate_inventory = {}
    transports = {}

    def capture_optional(path, label, parse=False):
        if not path.exists() and not path.is_symlink():
            report["observations"][label] = {"present": False}
            return None
        try:
            data = read(path)
            context_files[label] = data
            report["observations"][label] = dict(CAPTURE_META[path], present=True)
            if parse:
                value = json.loads(data)
                if not isinstance(value, dict):
                    raise ValueError("JSON object required: " + str(path))
                return value
            return data
        except Exception as error:
            report["capture_errors"].append({"path": str(path), "error": repr(error)})
            report["observations"][label] = {"present": True, "read_or_parse_error": repr(error)}
            return None

    runtime_plan_path = controls / "plans" / (group + ".json")
    checkout_plan_path = ROOT / "control_payload" / "plans" / (group + ".json")
    runtime_plan = capture_optional(runtime_plan_path, "runtime-plan.json", True)
    checkout_plan = capture_optional(checkout_plan_path, "checkout-plan.json", True)
    plan = None
    runtime_plan_verified = False
    for label, value in (("runtime-plan.json", runtime_plan), ("checkout-plan.json", checkout_plan)):
        if value is not None and digest(context_files[label]) == plan_pin:
            if plan is None:
                plan = value
                report["plan_context_role"] = (
                    "OBSERVED_RUNTIME_PLAN" if label == "runtime-plan.json"
                    else "CHECKOUT_SOURCE_CONTEXT_ONLY")
            if label == "runtime-plan.json":
                runtime_plan_verified = True
        elif value is not None:
            report["validation_errors"].append({"file": label, "error": "Frozen plan hash mismatch"})
    report["runtime_plan_hash_verified"] = runtime_plan_verified

    driver = capture_optional(host / ("driver-result-" + group + ".json"),
                              "driver-result.json", True)
    if driver is not None and type(driver.get("returncode")) is int:
        report["original_process_returncode"] = driver["returncode"]
    for name in ("driver-" + group + ".log", "driver-result-" + group + ".json.tmp",
                 "bootstrap-result-" + group + ".json", "bootstrap-result-" + group + ".json.tmp",
                 "bootstrap-" + group + ".log", "bootstrap.log"):
        capture_optional(host / name, name)
    for name in ("collect.py", "bootstrap.py", "driver.py", "hosted_pins.json"):
        capture_optional(ROOT / name, "checkout/" + name)

    master_path = gate / "strict-object-verification.json"
    master = capture_optional(master_path, "original-master.json", True)
    if master is not None:
        report["original_master_status"] = master.get("status")
        report["original_completed_targets"] = master.get("completed_targets")
    artifact_manifest = capture_optional(gate / "artifact_files.json",
                                         "original-artifact-files.json", True)

    accepted_payload_paths = set()
    if plan is not None:
        try:
            assert len(plan["modules"]) == 369
            for binding in plan["modules"].values():
                for kind in ("source", "object"):
                    accepted_payload_paths.add("payload/" + safe(binding[kind]).as_posix())
            assert len(accepted_payload_paths) == 738
        except Exception as error:
            report["validation_errors"].append({"scope": "input path classification",
                                                 "error": repr(error)})
            accepted_payload_paths.clear()
            plan = None

    if gate.exists():
        assert gate.is_dir() and not gate.is_symlink()
        for path in sorted(gate.rglob("*")):
            rel = path.relative_to(gate).as_posix()
            if path.is_symlink():
                gate_inventory[rel] = {"type": "symlink", "target": os.readlink(path),
                                       "followed": False}
                report["capture_errors"].append({"path": str(path), "error": "Symlink preserved as metadata"})
                continue
            if not path.is_file():
                continue
            try:
                excluded = rel in accepted_payload_paths or (
                    plan is None and rel.startswith("payload/"))
                if excluded:
                    meta = hash_file(path)
                    gate_inventory[rel] = dict(meta, type="regular",
                        report_bytes_exported=False, preserved_in_original_artifact=True,
                        role="ACCEPTED_INPUT" if plan is not None else "UNCLASSIFIED_PAYLOAD")
                else:
                    data = read(path)
                    gate_inventory[rel] = dict(CAPTURE_META[path], type="regular",
                        report_bytes_exported=True, preserved_in_original_artifact=True)
                    transports["gate/" + rel] = export_bytes(data, destination / "gate" / safe(rel))
            except Exception as error:
                report["capture_errors"].append({"path": str(path), "error": repr(error)})
    report["original_gate_inventory"] = gate_inventory

    manifest_ok = True
    if artifact_manifest is None:
        report["original_artifact_manifest_check"] = "ABSENT_OR_UNREADABLE_NO_RECONSTRUCTION"
    else:
        mismatches = []
        for rel, wanted in artifact_manifest.items():
            try:
                safe(rel)
                assert gate_inventory[rel]["sha256"] == wanted
            except Exception:
                mismatches.append(rel)
        report["original_artifact_manifest_check"] = {
            "declared_entries": len(artifact_manifest), "mismatches": mismatches,
            "original_bytes_preserved": True}
        manifest_ok = not mismatches
        if mismatches:
            report["validation_errors"].append({"scope": "original artifact manifest",
                                                 "mismatches": mismatches})

    needed_controls = {"strict_registry_gate.py", "utility.py", "ACCEPTED_PAIR_REGISTRY.json",
                       "plans/" + group + ".json"}
    if plan is not None:
        needed_controls.update(plan.get("control_hashes", {}))
        needed_controls.update(plan.get("provenance_hashes", {}))
        for binding in plan.get("targets", {}).values():
            needed_controls.add(binding["control_source"])
            needed_controls.update(v["control_path"] for v in binding["source_reviews"])
    for rel in sorted(needed_controls):
        try:
            safe(rel)
            capture_optional(controls / rel, "runtime-controls/" + rel)
        except Exception as error:
            report["capture_errors"].append({"control": rel, "error": repr(error)})

    observed = {}
    complete = []
    files = {}
    preceding = {}
    report["data_validation"] = observed
    can_validate = (plan is not None and runtime_plan_verified and master is not None
                    and master.get("all_preflight_inputs_verified") is True
                    and not report["capture_errors"] and manifest_ok)
    report["prefix_validation_available"] = can_validate
    if can_validate:
        try:
            compiler, checker = validate_context(plan, group, host, controls, gate, observed)
            assert master["group"] == group and master["source_plan_sha256"] == plan_pin
            assert master["controller_sha256"] == plan["controller_sha256"]
            assert master["strict_utility_sha256"] == UTILITY_SHA256
            assert master["registry_sha256"] == plan["registry_sha256"]
            assert master["compiler_sha256"] == COMPILER_SHA256
            assert master["checker_sha256"] == CHECKER_SHA256
            assert master["checker_commit"] == CHECKER_COMMIT
            assert master["strict_limits"] == LIMITS and master["accepted_input_count"] == 369
            assert master["existing_modules_recompiled"] is False
            assert master["existing_modules_replayed"] is False
            assert master["census_or_solver_invocations"] == 0
            assert master["all327_inputs_bound_to_root_registry"] is True
            assert master["all654_readonly_inputs_verified"] is True
            assert master["target_order"] == plan["target_order"]
            assert len(master["preflight_cpu_affinity"]) == 1
            for pair in observed["input_pairs"].values():
                for kind in ("source", "object"):
                    rel = Path(pair[kind]["payload_path"]).relative_to(gate).as_posix()
                    assert gate_inventory[rel]["sha256"] == pair[kind]["payload"]["sha256"]
            listed = master["completed_targets"]
            assert isinstance(listed, list) and listed == plan["target_order"][:len(listed)]
            for index, name in enumerate(listed):
                try:
                    result = validate_complete(index, name, plan, master, gate, controls,
                                               compiler, checker, preceding, files)
                    complete.append(result)
                    preceding[name] = result["object_sha256"]
                except Exception as error:
                    report["validation_errors"].append({
                        "scope": "completed target", "index": index, "module": name,
                        "error": repr(error), "traceback": traceback.format_exc()})
                    break
        except Exception as error:
            report["validation_errors"].append({
                "scope": "runtime controls, inputs or master",
                "error": repr(error), "traceback": traceback.format_exc()})

    for label, data in context_files.items():
        transports["context/" + label] = export_bytes(data, destination / "context" / safe(label))
    snapshot_stable = True
    for path, data in list(CAPTURED.items()):
        try:
            assert hash_file(path)["sha256"] == digest(data)
        except Exception as error:
            snapshot_stable = False
            report["capture_errors"].append({"path": str(path),
                                             "error": "Original changed or disappeared: " + repr(error)})
    report["captured_originals_still_match"] = snapshot_stable
    if not snapshot_stable:
        complete, files, preceding = [], {}, {}
        report["validation_errors"].append({"scope": "snapshot", "error": "Complete export withheld"})

    for label, data in context_files.items():
        if label in ("runtime-plan.json", "original-master.json", "original-artifact-files.json",
                     "driver-result.json") or label in (
                         "runtime-controls/strict_registry_gate.py",
                         "runtime-controls/utility.py",
                         "runtime-controls/ACCEPTED_PAIR_REGISTRY.json"):
            files["context/" + label] = data
    if plan is not None:
        for result in complete:
            binding = plan["targets"][result["module"]]
            for item in binding["source_reviews"]:
                label = "runtime-controls/" + item["control_path"]
                assert label in context_files
                files["context/" + label] = context_files[label]
    original_objects = {rel: meta for rel, meta in gate_inventory.items()
                        if rel.startswith("payload/lib/") and rel.endswith(".olean")}
    packet = {
        "schema": "p196.hosted-registry-recovery.complete-prefix-capture.v1",
        "status": "DATA_ONLY_COMPLETE_TRIPLES_NOT_ROOT_ACCEPTANCE",
        "group": group, "source_commit": report["source_commit"],
        "run_id": run_id, "run_attempt": attempt,
        "source_plan_sha256": plan_pin,
        "original_master_status": report["original_master_status"],
        "original_process_returncode": report["original_process_returncode"],
        "original_completed_targets": report["original_completed_targets"],
        "original_blocked_targets": master.get("blocked_targets") if master is not None else None,
        "captured_complete_targets": [v["module"] for v in complete],
        "captured_complete_pairs": complete,
        "captured_endpoint_count": sum(len(v["endpoints"]) for v in complete),
        "accepted_input_count": 369,
        "accepted_dependency_payloads_embedded": False,
        "acceptance_claimed": False,
        "original_master_was_not_rewritten": True,
        "terminal_or_missing_outcomes_were_not_synthesized": True,
        "unaccepted_object_inventory": {
            rel: meta for rel, meta in original_objects.items()
            if rel not in accepted_payload_paths and rel not in {
                "payload/" + plan["targets"][v["module"]]["object"] for v in complete}},
        "files": {name: encoded(data) for name, data in sorted(files.items())}
    }
    packet_raw = (json.dumps(packet, indent=2) + "\n").encode()
    report["complete_prefix_packet"] = export_bytes(
        packet_raw, destination / "complete-prefix.json")
    report["exported_complete_targets"] = packet["captured_complete_targets"]
    report["exported_endpoint_count"] = packet["captured_endpoint_count"]
    report["raw_exports"] = transports
    report["original_object_inventory_count"] = len(original_objects)
    report["sha256"] = {
        p.relative_to(destination).as_posix(): hash_file(p)["sha256"]
        for p in sorted(destination.rglob("*")) if p.is_file()}
    put_json(destination / "receipt_manifest.json", report)
    print(json.dumps({
        "report": str(destination), "group": group,
        "original_master_status": report["original_master_status"],
        "original_process_returncode": report["original_process_returncode"],
        "exported_complete_targets": report["exported_complete_targets"],
        "acceptance_claimed": False,
        "capture_errors": len(report["capture_errors"]),
        "validation_errors": len(report["validation_errors"])
    }), flush=True)
    return 1 if report["capture_errors"] or report["validation_errors"] else 0


if __name__ == "__main__":
    sys.exit(main())
