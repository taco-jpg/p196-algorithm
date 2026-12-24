"""Bounded public-log export of actually accepted target source/object bytes.

This is retention only. It does not compile, replay, infer acceptance, or
replace the authoritative artifact. A receiver must reconstruct every byte,
verify all hashes and end records, and independently validate the gate report.
"""
from pathlib import Path
import base64
import hashlib
import json
import os
import re
import resource
import sys

resource.setrlimit(resource.RLIMIT_AS, (512 * 1024**2, 512 * 1024**2))
resource.setrlimit(resource.RLIMIT_CPU, (60, 60))
os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})

ROOT = Path(os.environ["GITHUB_WORKSPACE"])
OUT = Path(os.environ["RUNNER_TEMP"]) / "aaec-spatial-target-evidence"
OVERLAY = OUT / "overlay"
PREFIX = ROOT / "reports/research/AAECSpatialCoherenceGate"
MANIFEST = PREFIX / "manifest.json"
REPORT = OUT / "TARGET_GATE_REPORT.json"
LIMITS = {
    "manifest_bytes": 4 * 1024**2,
    "report_bytes": 8 * 1024**2,
    "source_bytes_per_file": 1024**2,
    "object_bytes_per_file": 8 * 1024**2,
    "total_raw_bytes": 16 * 1024**2,
    "total_json_log_bytes": 32 * 1024**2,
    "raw_bytes_per_chunk": 3072,
    "address_space_bytes": 512 * 1024**2,
    "cpu_seconds": 60,
    "wall_seconds_workflow": 120,
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
MARKER = "AAEC_ACCEPTED_BYTES_JSON "
emitted_log_bytes = 0

def sha(path):
    digest = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()

def read_json(path, maximum):
    assert path.is_file() and not path.is_symlink(), (path, "not a regular selected file")
    assert path.stat().st_size <= maximum, (path, "metadata size limit")
    return json.loads(path.read_bytes())

def emit(record):
    global emitted_log_bytes
    line = MARKER + json.dumps(record, sort_keys=True, separators=(",", ":")) + "\n"
    size = len(line.encode("utf-8"))
    assert emitted_log_bytes + size <= LIMITS["total_json_log_bytes"], "Bounded public log budget exhausted"
    sys.stdout.write(line)
    sys.stdout.flush()
    emitted_log_bytes += size

def selected_path(module, suffix):
    assert module == "InteriorEncodingReflection" or re.fullmatch(r"P196(?:\.[A-Za-z_][A-Za-z_0-9]*)+", module)
    path = OVERLAY / Path(*module.split(".")).with_suffix(suffix)
    assert path.resolve().is_relative_to(OVERLAY.resolve()), "Selected path escaped overlay"
    assert path.is_file() and not path.is_symlink(), (module, suffix, "missing regular file")
    return path

config = read_json(MANIFEST, LIMITS["manifest_bytes"])
assert sha(Path(__file__)) == config["accepted_byte_exporter_sha256"]
assert config["accepted_byte_export_limits"] == LIMITS
assert config["runner_sha256"] == "3388edab40c48066a9aaee1d857f3cd9343e664b2896ad8cb2089268a24724f9"
assert config["canonical_verifier_changed"] is False
assert config["invented_lake_traces"] == 0
manifest_hash = sha(MANIFEST)
if not REPORT.is_file():
    emit({
        "record": "no_gate_report",
        "schema": "p196.accepted_target_bytes.v1",
        "manifest_sha256": manifest_hash,
        "accepted_pairs_exported": 0,
        "proof_acceptance_inferred": False,
        "artifact_remains_authoritative": True,
    })
    raise SystemExit(0)

report = read_json(REPORT, LIMITS["report_bytes"])
report_hash = sha(REPORT)
assert report["input_manifest_sha256"] == manifest_hash
assert report["runner_sha256"] == config["runner_sha256"]
assert report["source_commit"] == os.environ["GITHUB_SHA"]
assert str(report["run_id"]) == os.environ["GITHUB_RUN_ID"]
assert report["requested_modules"] == config["pending_modules"]
assert report["protected_baseline_dependency_rebuilds"] == 0
assert report["invented_lake_traces"] == 0
assert report["canonical_whole_closure_gate"] is False
accepted = [
    module for module in config["pending_modules"]
    if report.get("targets", {}).get(module, {}).get("passed") is True
]
if accepted:
    assert report["rules"] == "passed_using_unchanged_canonical_lean_source_functions"
    assert report["compiler_binary_sha256"] == config["expected_compiler_binary_sha256"]
    assert report["official_checker_binary_sha256"] == config["expected_checker_binary_sha256"]
    assert report["official_checker_commit"] == config["official_checker_commit"]
    assert report["validated_previous_dependency_objects"] == len(config["modules"]) - len(config["pending_modules"])
    assert report["validated_pending_targets"] == len(config["pending_modules"])

validated = []
for module in accepted:
    row = report["targets"][module]
    expected = config["modules"][module]
    assert row["module"] == module and row["passed"] is True and row["source_unchanged"] is True
    assert row["source_commit"] == report["source_commit"]
    assert str(row["run_id"]) == str(report["run_id"])
    assert row["source_sha256"] == expected["source_sha256"]
    assert row["compiled_olean_sha256"] == row["post_replay_olean_sha256"]
    assert row["official_checker_commit"] == config["official_checker_commit"]
    assert row["official_checker_binary_sha256"] == config["expected_checker_binary_sha256"]
    assert [step["step"] for step in row["steps"]] == ["compile", "kernel_replay"]
    assert all(step["exit"] == step["native_returncode"] == 0 for step in row["steps"])
    assert set(row["axioms"]) == set(expected["expected_endpoints"])
    assert all(set(axioms) <= ALLOWED for axioms in row["axioms"].values())
    for step in row["steps"]:
        log = OUT / step["log"]
        assert log.resolve().is_relative_to(OUT.resolve())
        assert sha(log) == step["log_sha256"], (module, "accepted log changed")
    custom_imports = {
        dep for dep in expected["imports"]
        if dep.startswith("P196.") or dep == "InteriorEncodingReflection"
    }
    assert set(row["dependency_source_object_hashes"]) == custom_imports
    for dependency, pins in row["dependency_source_object_hashes"].items():
        dep = config["modules"][dependency]
        assert pins["source_sha256"] == dep["source_sha256"]
        if dependency in config["pending_modules"]:
            dep_receipt = report["targets"][dependency]
            assert dep_receipt["passed"] is True
            dep_object_hash = dep_receipt["post_replay_olean_sha256"]
        else:
            assert dep["status"] == "previously_verified"
            dep_object_hash = dep["olean_sha256"]
        assert pins["olean_sha256"] == dep_object_hash
        assert sha(selected_path(dependency, ".lean")) == pins["source_sha256"]
        assert sha(selected_path(dependency, ".olean")) == pins["olean_sha256"]
    src = selected_path(module, ".lean")
    obj = selected_path(module, ".olean")
    assert sha(src) == row["source_sha256"]
    assert sha(obj) == row["compiled_olean_sha256"]
    validated.append((module, row, src, obj))

common = {
    "schema": "p196.accepted_target_bytes.v1",
    "gate_report_sha256": report_hash,
    "manifest_sha256": manifest_hash,
    "source_commit": report["source_commit"],
    "run_id": str(report["run_id"]),
}
emit({
    **common,
    "record": "export_begin",
    "accepted_modules": accepted,
    "limits": LIMITS,
    "artifact_remains_authoritative": True,
    "receiver_must_verify_all_chunk_counts_sizes_hashes_and_complete_records": True,
})
# Preserve the exact report bytes, including original JSON whitespace/order.
# Its public sorted stdout representation cannot substitute for this hash pin.
report_size = REPORT.stat().st_size
assert report_size <= LIMITS["report_bytes"]
assert report_size <= LIMITS["total_raw_bytes"]
report_count = (report_size + LIMITS["raw_bytes_per_chunk"] - 1) // LIMITS["raw_bytes_per_chunk"]
report_observed = 0
report_digest = hashlib.sha256()
with REPORT.open("rb") as stream:
    for index in range(report_count):
        data = stream.read(LIMITS["raw_bytes_per_chunk"])
        assert data, "Raw gate report ended early"
        report_observed += len(data)
        report_digest.update(data)
        emit({
            **common,
            "record": "chunk",
            "record_kind": "gate_report",
            "module": None,
            "kind": "gate_report",
            "sha256": report_hash,
            "bytes": report_size,
            "chunk_index": index,
            "chunk_count": report_count,
            "raw_chunk_bytes": len(data),
            "base64": base64.b64encode(data).decode("ascii"),
        })
    assert stream.read(1) == b"", "Raw gate report grew during transfer"
assert report_observed == report_size and report_digest.hexdigest() == report_hash
emit({
    **common,
    "record": "file_complete",
    "record_kind": "gate_report",
    "module": None,
    "kind": "gate_report",
    "sha256": report_hash,
    "bytes": report_size,
    "chunk_count": report_count,
})
exported = []
omitted = []
total_raw = report_size
for module, row, src, obj in validated:
    sizes = {"source": src.stat().st_size, "object": obj.stat().st_size}
    reason = None
    if sizes["source"] > LIMITS["source_bytes_per_file"]:
        reason = "source_file_limit"
    elif sizes["object"] > LIMITS["object_bytes_per_file"]:
        reason = "object_file_limit"
    elif total_raw + sizes["source"] + sizes["object"] > LIMITS["total_raw_bytes"]:
        reason = "aggregate_raw_limit"
    pair = {
        **common,
        "module": module,
        "source_sha256": row["source_sha256"],
        "object_sha256": row["compiled_olean_sha256"],
    }
    if reason:
        omission = {**pair, "record": "pair_omitted", "reason": reason, "sizes": sizes}
        emit(omission)
        omitted.append(omission)
        continue
    emit({**pair, "record": "pair_begin", "sizes": sizes})
    for kind, path, expected_hash in [
        ("source", src, row["source_sha256"]),
        ("object", obj, row["compiled_olean_sha256"]),
    ]:
        size = sizes[kind]
        count = (size + LIMITS["raw_bytes_per_chunk"] - 1) // LIMITS["raw_bytes_per_chunk"]
        observed = 0
        digest = hashlib.sha256()
        with path.open("rb") as stream:
            for index in range(count):
                data = stream.read(LIMITS["raw_bytes_per_chunk"])
                assert data, (module, kind, "unexpected EOF")
                digest.update(data)
                observed += len(data)
                emit({
                    **pair,
                    "record": "chunk",
                    "kind": kind,
                    "sha256": expected_hash,
                    "bytes": size,
                    "chunk_index": index,
                    "chunk_count": count,
                    "raw_chunk_bytes": len(data),
                    "base64": base64.b64encode(data).decode("ascii"),
                })
            assert stream.read(1) == b"", (module, kind, "unexpected trailing bytes")
        assert observed == size and digest.hexdigest() == expected_hash, (module, kind, "stream hash changed")
        emit({
            **pair,
            "record": "file_complete",
            "kind": kind,
            "sha256": expected_hash,
            "bytes": size,
            "chunk_count": count,
        })
    total_raw += sizes["source"] + sizes["object"]
    done = {**pair, "record": "pair_complete", "sizes": sizes}
    emit(done)
    exported.append(done)

receipt = {
    **common,
    "record": "export_complete",
    "accepted_pair_count": len(accepted),
    "exported_pair_count": len(exported),
    "all_accepted_pairs_exported": not omitted,
    "exported": exported,
    "omitted": omitted,
    "total_raw_bytes": total_raw,
    "raw_gate_report_bytes": report_size,
    "raw_gate_report_exported": True,
    "aggregate_raw_count_includes_gate_report": True,
    "json_log_bytes_before_final_record": emitted_log_bytes,
    "limits": LIMITS,
    "unaccepted_objects_exported": 0,
    "artifact_remains_authoritative": True,
    "stdout_delivery_verified_by_emitter": False,
    "receiver_must_reconstruct_and_hash": True,
    "native_mathematical_work_started_by_exporter": False,
}
(OUT / "ACCEPTED_BYTES_EXPORT.json").write_text(json.dumps(receipt, indent=2) + "\n")
emit(receipt)
