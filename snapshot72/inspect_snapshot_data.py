#!/usr/bin/env python3
"""Read-only original build-transport inspection; no Root DATA or native grant."""
from __future__ import annotations
import hashlib
import importlib.util
import json
import os
import stat
from pathlib import Path
import struct
import time

_READER_PIN = {"bytes":55304,"sha256":"cf4d853de13b046872811ec819acbad37b8b61a5b1e36a7862c7080193aa1423","git_blob":"c94fc8e217de6031b596916fbe212566724018bf"}
_reader_path = Path(__file__).with_name("durable_build_progress.py")
_reader_fd = os.open(_reader_path, os.O_RDONLY | os.O_CLOEXEC | os.O_NOFOLLOW)
try:
    _reader_stat = os.fstat(_reader_fd)
    if not stat.S_ISREG(_reader_stat.st_mode) or _reader_stat.st_size != _READER_PIN["bytes"]:
        raise ValueError("BOUNDED_REGULAR_LITERAL_READER")
    with os.fdopen(_reader_fd, "rb", closefd=False) as _stream:
        _reader_raw = _stream.read(_READER_PIN["bytes"] + 1)
finally:
    os.close(_reader_fd)
if (len(_reader_raw) != _READER_PIN["bytes"]
        or hashlib.sha256(_reader_raw).hexdigest() != _READER_PIN["sha256"]
        or hashlib.sha1(b"blob " + str(len(_reader_raw)).encode() + b"\0" + _reader_raw).hexdigest() != _READER_PIN["git_blob"]):
    raise ValueError("LITERAL_READER_BEFORE_IMPORT")
_spec = importlib.util.spec_from_file_location("literal_snapshot_data_reader", _reader_path)
D = importlib.util.module_from_spec(_spec)
exec(compile(_reader_raw, str(_reader_path), "exec"), D.__dict__)
require, canonical, parse, identity = D.require, D.canonical, D.parse, D.identity
read_file, validate_index, validate_manifest = D.read_file, D.validate_index, D.validate_manifest
StreamReader, inflated_blocks, tick, validate_cases = D.StreamReader, D.inflated_blocks, D.tick, D.validate_cases
MAGIC, MAX_INDEX, MAX_MANIFEST, CHUNK = D.MAGIC, D.MAX_INDEX, D.MAX_MANIFEST, D.CHUNK
MARKER, RUNTIME, LEDGER, CANDIDATE = D.MARKER, D.RUNTIME, D.LEDGER, D.CANDIDATE


def capture_scope(capture, index, raw_index):
    require(type(capture) is dict
            and capture.get("schema") == D.SCHEMA + ".capture.v1"
            and capture.get("status") == "COMPLETE_DURABLE_BUILD_CAPTURE"
            and capture.get("native_acceptance") is False
            and capture.get("inherited_replay_acceptance") is False
            and capture.get("native_input_admission") == "SEPARATE_TYPED_CONSUMER_REQUIRED",
            "CAPTURE_DATA_ONLY_BOUNDARY")
    for name in ("producer", "candidate", "binding", "compressed", "parts"):
        require(canonical(index[name]) == canonical(capture[name]), "CAPTURE_EXACT_" + name.upper())
    require(identity(raw_index) == capture["snapshot_index"]
            and index["manifest"] == capture["snapshot_manifest"]
            and type(capture.get("member_count")) is int
            and type(capture.get("member_bytes")) is int
            and capture["member_count"] == index["file_count"]
            and capture.get("native_attempt_status") == "timed-out"
            and type(capture.get("native_attempt_returncode")) is int
            and capture["native_attempt_returncode"] == -9,
            "EXACT_CAPTURE_INDEX_AND_FAILED_ORIGINAL")
    D.pin(capture["authority"], 1024 * 1024)
    return capture


def inspect_data(directory, capture_raw, expected_capture, canonical_pin):
    directory = Path(directory)
    require(identity(capture_raw) == expected_capture, "WHOLE_EXISTING_CAPTURE")
    capture = parse(capture_raw)
    raw_index = read_file(directory / "build-progress.index.json", MAX_INDEX)
    index = validate_index(parse(raw_index))
    require(canonical(index) == raw_index, "CANONICAL_INDEX_BYTES")
    capture_scope(capture, index, raw_index)
    stream = StreamReader(inflated_blocks(directory, index))
    require(stream.exact(len(MAGIC)) == MAGIC, "EXACT_FRAME_MAGIC")
    length = struct.unpack(">Q", stream.exact(8))[0]
    require(0 < length <= MAX_MANIFEST and length == index["manifest"]["bytes"], "EXACT_MANIFEST_LENGTH")
    raw_manifest = stream.exact(length)
    require(identity(raw_manifest) == index["manifest"], "WHOLE_MANIFEST_IDENTITY")
    manifest = validate_manifest(parse(raw_manifest))
    require(canonical(manifest) == raw_manifest
            and manifest["producer"] == index["producer"]
            and manifest["candidate"] == index["candidate"]
            and manifest["binding"] == index["binding"]
            and len(manifest["entries"]) == index["file_count"], "MANIFEST_INDEX_JOIN")
    require(manifest["producer"] == capture["producer"]
            and manifest["binding"] == capture["binding"]
            and manifest["candidate"] == capture["candidate"],
            "CAPTURE_MANIFEST_PRODUCER_JOIN")
    retained, observed = {}, []
    for entry in manifest["entries"]:
        tick()
        sha, count, chunks = hashlib.sha256(), 0, []
        keep = entry["path"] in ("cache/" + MARKER, "cache/" + RUNTIME,
                                 "evidence/source-before.json", "evidence/cache-save-guard.json",
                                 "evidence/runtime/runtime-preparation.json",
                                 "evidence/final-binding.json",
                                 "evidence/compiler-policy-authorization.json",
                                 "evidence/canonical-verification.json",
                                 "evidence/durable-progress-tests.json")
        while count < entry["bytes"]:
            block = stream.exact(min(CHUNK, entry["bytes"] - count))
            count += len(block)
            sha.update(block)
            if keep:
                require(count <= 16 * 1024 * 1024, "RETAINED_JSON_BOUND")
                chunks.append(block)
        require(count == entry["bytes"] and sha.hexdigest() == entry["sha256"], "EXACT_MEMBER_BYTES")
        if keep:
            retained[entry["path"]] = b"".join(chunks)
        observed.append({"path": entry["path"], "bytes": count, "sha256": sha.hexdigest()})
    require(stream.read(1) == b"" and stream.ended, "NO_TRAILING_UNCOMPRESSED_CONTENT")
    require(len(observed) == capture["member_count"]
            and sum(x["bytes"] for x in observed) == capture["member_bytes"],
            "CAPTURE_COMPLETE_MEMBER_CENSUS")
    require(identity(retained["evidence/canonical-verification.json"]) == canonical_pin,
            "WHOLE_ORIGINAL_FAILED_NATIVE_PHASE")
    marker = parse(retained["cache/" + MARKER])
    require(type(marker) is dict and set(marker) == {"schema_version", "source", "runtime", "contents", "native_acceptance"}
            and marker["schema_version"] == 1
            and marker["source"] == manifest["cache_source"]
            and marker["runtime"] == manifest["runtime_key"]
            and marker["contents"] == manifest["cache_census"]
            and marker["native_acceptance"] == "not-asserted; inspect original full report and final receipt",
            "SOURCE_RUNTIME_MARKER_CENSUS_JOIN")
    wire_raw = retained["evidence/final-binding.json"]
    require(identity(wire_raw) == manifest["binding"], "WHOLE_NATIVE_BINDING_MEMBER")
    wire = parse(wire_raw)
    metadata = wire.get("binding_metadata", {})
    execution = metadata.get("compiler_policy_execution", {})
    require(wire.get("schema") == "p196.full.lossless-complete-binding.v1"
            and metadata.get("candidate_commit") == CANDIDATE["commit"]
            and metadata.get("candidate_tree") == CANDIDATE["tree"]
            and metadata.get("control_files") == manifest["native_controls"]
            and metadata.get("runtime_contract", {}).get("compiler_policy") == manifest["compiler_policy"]
            and execution.get("mode") == "fresh-project-cache"
            and execution.get("cache_restore_allowed") is False
            and execution.get("cache_fallback_allowed") is False
            and execution.get("fresh_official_replays_required") == 7492
            and execution.get("accepted_unchanged_count_required") == 0
            and wire.get("source_metadata", {}).get("counts", {}).get("active_modules") == 7492,
            "EXACT_FRESH_BINDING_METADATA_JOIN")
    auth_raw = retained["evidence/compiler-policy-authorization.json"]
    auth = parse(auth_raw)
    require(identity(auth_raw) == capture["authority"]
            and auth.get("schema") == "p196.full-fresh.main-execution-authorization.v1"
            and auth.get("status") == "ROOT_AUTHORIZED_SINGLE_FRESH_POLICY_FULL_ATTEMPT"
            and auth.get("executor") == "879"
            and auth.get("binding") == manifest["binding"]
            and auth.get("candidate") == manifest["candidate"]
            and auth.get("compiler_policy") == manifest["compiler_policy"]
            and auth.get("native_acceptance") is False
            and auth.get("cache_restore_allowed") is False
            and auth.get("cache_fallback_allowed") is False, "COMPLETE_PRODUCER_AUTHORITY_JOIN")
    native = parse(retained["evidence/canonical-verification.json"])
    require(native.get("phase") == "canonical-verification"
            and native.get("status") in ("passed", "failed", "timed-out", "interrupted", "incomplete-descendants", "runner-failed")
            and type(native.get("returncode")) is int and native.get("finished_at")
            and native.get("timeout_seconds") == 18480
            and all(native.get("run", {}).get(k) == v for k, v in manifest["producer"].items()),
            "SAME_JOB_NATIVE_ATTEMPT_PRESERVED")
    validate_cases(parse(retained["evidence/durable-progress-tests.json"]))
    runtime = parse(retained["evidence/runtime/runtime-preparation.json"])
    before = parse(retained["evidence/source-before.json"])
    guard = parse(retained["evidence/cache-save-guard.json"])
    require(runtime.get("status") == "tools-prepared"
            and runtime.get("compiler_policy") == manifest["compiler_policy"]
            and parse(retained["cache/" + RUNTIME]) == runtime["replay_cache"]["expected"]
            and before.get("cache_source") == manifest["cache_source"]
            and before.get("runtime") == manifest["runtime_key"]
            and before.get("provider_context") == manifest["producer"]
            and guard.get("status") == "source-bound-progress-preserved"
            and guard.get("marker") == {k: identity(retained["cache/" + MARKER])[k] for k in ("bytes", "sha256")}
            and guard.get("native_acceptance") == "not-asserted", "COMPLETE_PRODUCER_RECORD_JOINS")
    require(native.get("status") == "timed-out"
            and type(native.get("returncode")) is int and native["returncode"] == -9
            and type(native.get("runner_exit_code")) is int and native["runner_exit_code"] == 124
            and native.get("timeout_seconds") == 18480, "ORIGINAL_TIMEOUT_NOT_NATIVE_SUCCESS")
    receipt = {
        "schema": "p196.strong-snapshot-data-inspection.v1",
        "status": "COMPLETE_ORIGINAL_TRANSPORT_INSPECTION_ONLY",
        "capture": expected_capture, "snapshot_index": identity(raw_index),
        "snapshot_manifest": identity(raw_manifest), "candidate": manifest["candidate"],
        "binding": manifest["binding"], "producer": manifest["producer"],
        "producer_authority": capture["authority"], "canonical_failure": canonical_pin,
        "compressed": index["compressed"], "stream": index["stream"], "parts": index["parts"],
        "member_count": len(observed), "member_bytes": sum(x["bytes"] for x in observed),
        "observed_members": observed, "runtime_key": manifest["runtime_key"],
        "compiler_policy": manifest["compiler_policy"], "cache_source": manifest["cache_source"],
        "cache_census": manifest["cache_census"],
        "retained_originals": {name: identity(body) for name, body in sorted(retained.items())},
        "fresh_replays_required": 7492, "accepted_unchanged_required": 0,
        "literal_audits_required": 5, "payload_execution": False, "private_restore": False,
        "Root_snapshot_DATA": None, "current_ownership": None, "native_input_authority": None,
        "native_input_admission": "SEPARATE_TYPED_CONSUMER_REQUIRED",
        "inherited_replay_acceptance": False, "native_acceptance": False,
    }
    return receipt, raw_manifest, retained


def main():
    import argparse
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, required=True)
    parser.add_argument("--capture", type=Path, required=True)
    parser.add_argument("--capture-pin", required=True)
    parser.add_argument("--canonical-pin", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    # Preserve the accepted reader's full independent resource limits.
    D.limits()
    require(not args.output.exists(), "FRESH_DATA_INSPECTION_OUTPUT")
    args.output.mkdir(mode=0o700)
    capture_raw = D.read_file(args.capture, 1024 * 1024)
    receipt, manifest, retained = inspect_data(
        args.directory, capture_raw, D.parse(args.capture_pin.encode()), D.parse(args.canonical_pin.encode()))
    rows = {}
    for ordinal, (name, raw) in enumerate(sorted(retained.items())):
        filename = "retained-%02d.json" % ordinal
        rows[name] = {"file": filename, "identity": D.write_new(args.output / filename, raw)}
    result = {"schema": "p196.strong-snapshot-data-inspection.output.v1",
              "status": "COMPLETE_DATA_ONLY_INSPECTION",
              "receipt": D.write_new(args.output / "inspection.json", canonical(receipt)),
              "manifest": D.write_new(args.output / "snapshot-manifest.json", manifest),
              "retained": rows, "limits": D.LIMITS, "Root_snapshot_DATA": None,
              "native_acceptance": False}
    result_pin = D.write_new(args.output / "result.json", canonical(result))
    print(canonical({"status": result["status"], "result": result_pin}).decode().strip(), flush=True)
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
