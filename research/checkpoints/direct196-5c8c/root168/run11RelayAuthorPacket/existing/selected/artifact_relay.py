#!/usr/bin/env python3
"""Read-only, exact original failed-maintenance artifact custody."""
import argparse
import base64
import gzip
from http import HTTPStatus
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import stat
import sys
import time
import traceback
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from native_common import require, identity, unique_json, atomic_json, safe_member, exact_write
from guard import load_activation, PACKET

POLICY_PATH = PACKET + "/ARTIFACT_RELAY_POLICY.json"
SOURCE_RESULT = "b97c9d1ec82a8463c7728d2d8a2a4f75bff24e8d"
SOURCE_ZIP_SHA = "7097a6cd3118dc3270ce9b446b9ff90ce75e686fe75d70c79bf3a840f298e06e"
SOURCE_ZIP_BYTES = 59531396
REPOSITORY = "taco-jpg/p196-algorithm"
SOURCE_RUN = 52826040458
SOURCE_ARTIFACT = 18271648914
PHASE = "preflight"

def phase(name):
    global PHASE
    PHASE = name

def equal_pin(raw, pin):
    actual = identity(raw)
    require(all(actual[k] == pin[k] for k in ("bytes", "sha256", "git_blob")),
            "Exact whole input identity differs")
    return actual

class SafeRedirect(urllib.request.HTTPRedirectHandler):
    max_redirections = 5
    def redirect_request(self, request, fp, code, message, headers, newurl):
        parsed = urllib.parse.urlsplit(newurl)
        host = (parsed.hostname or "").lower()
        require(parsed.scheme == "https" and not parsed.username and not parsed.password,
                "Non-HTTPS or credential-bearing redirect")
        require(host in ("api.github.com", "github.com", "objects.githubusercontent.com")
                or host.endswith(".blob.core.windows.net")
                or host.endswith(".actions.githubusercontent.com")
                or host.endswith(".amazonaws.com"),
                "Unexpected artifact storage host")
        next_request = super().redirect_request(request, fp, code, message, headers, newurl)
        if next_request is not None:
            next_request.remove_header("Authorization")
            next_request.remove_header("Proxy-Authorization")
        return next_request

def response(path, token, accept):
    require(path.startswith("/repos/" + REPOSITORY + "/actions/"),
            "Unexpected artifact API scope")
    request = urllib.request.Request(
        "https://api.github.com" + path,
        headers={"Accept": accept, "Authorization": "Bearer " + token,
                 "User-Agent": "p196-original-generated-relay"})
    return urllib.request.build_opener(SafeRedirect()).open(request, timeout=60)

def api_json(path, token):
    with response(path, token, "application/vnd.github+json") as stream:
        raw = stream.read(2 * 1024**2 + 1)
    require(len(raw) <= 2 * 1024**2, "API metadata exceeds bound")
    return raw, unique_json(raw)

def set_limits(policy):
    limits = policy["limits"]
    resource.setrlimit(resource.RLIMIT_AS, (limits["memory_bytes"], limits["memory_bytes"]))
    resource.setrlimit(resource.RLIMIT_CPU, (limits["cpu_seconds"], limits["cpu_seconds"]))
    resource.setrlimit(resource.RLIMIT_FSIZE, (limits["download_bytes"], limits["download_bytes"]))
    cpus = os.sched_getaffinity(0)
    require(bool(cpus), "No available CPU")
    os.sched_setaffinity(0, {min(cpus)})
    def timeout(signum, frame):
        require(False, "Bounded relay wall deadline exceeded")
    signal.signal(signal.SIGALRM, timeout)
    signal.alarm(limits["wall_seconds"])

def inputs(checkout, evidence):
    phase("bind_activation_and_policy")
    activation, binding = load_activation(checkout, evidence / "control")
    require(activation["mode"] == "maintenance_only",
            "Original artifact custody cannot authorize native execution")
    review = activation.get("independent_control_review", {})
    require(review.get("status") == "PASS" and re.fullmatch(r"[0-9a-f]{40}", review.get("map", "")),
            "Original artifact custody requires its completed distinct review")
    policy_raw = (checkout / POLICY_PATH).read_bytes()
    equal_pin(policy_raw, activation["reviewed_files"][POLICY_PATH])
    policy = unique_json(policy_raw)
    require(policy["schema"] == "p196.terminal.original-generated-relay.policy.v1",
            "Unexpected relay policy")
    original = policy["original"]
    require(policy["repository"] == REPOSITORY
            and original["run_id"] == SOURCE_RUN
            and original["artifact_id"] == SOURCE_ARTIFACT
            and original["artifact_bytes"] == SOURCE_ZIP_BYTES
            and original["artifact_sha256"] == SOURCE_ZIP_SHA
            and original["result_pin"]["git_blob"] == SOURCE_RESULT,
            "Original custody scope differs")
    require(activation["base_commit"] == policy["activation_base"]
            and activation["event_before"] == policy["activation_base"],
            "Relay base or event differs")
    require(policy["member_count"] == 39 and policy["generated_count"] == 6
            and policy["generated_bytes"] == 58696569,
            "Original member inventory differs")
    require(len(policy["selected_members"]) == policy["member_count"],
            "Selected member count differs")
    set_limits(policy)
    return policy, identity(policy_raw), activation, binding

def download_original(path, token, policy):
    original, limits = policy["original"], policy["limits"]
    digest, total = hashlib.sha256(), 0
    with response("/repos/" + REPOSITORY + "/actions/artifacts/" +
                  str(SOURCE_ARTIFACT) + "/zip", token, "application/vnd.github+json") as stream:
        require(stream.headers.get("Content-Encoding", "identity") == "identity",
                "Unexpected encoded artifact transport")
        with path.open("xb") as output:
            while True:
                block = stream.read(1024 * 1024)
                if not block:
                    break
                total += len(block)
                require(total <= limits["download_bytes"] and total <= SOURCE_ZIP_BYTES,
                        "Original artifact exceeds exact byte bound")
                digest.update(block)
                output.write(block)
            output.flush()
            os.fsync(output.fileno())
    require(total == SOURCE_ZIP_BYTES and digest.hexdigest() == SOURCE_ZIP_SHA,
            "Whole original artifact ZIP identity differs")
    path.chmod(0o400)
    return {"bytes": total, "sha256": digest.hexdigest()}

def zip_inventory(archive, policy):
    limits = policy["limits"]
    infos = archive.infolist()
    require(len(infos) <= limits["zip_member_count"], "Original ZIP member count exceeds cap")
    rows, seen, folded, total = [], set(), set(), 0
    for info in infos:
        name = info.filename
        checked = name[:-1] if info.is_dir() else name
        safe_member(checked)
        require(name not in seen and name.casefold() not in folded, "Duplicate ZIP member")
        seen.add(name); folded.add(name.casefold())
        mode = info.external_attr >> 16
        require(not stat.S_ISLNK(mode) and not info.flag_bits & 1,
                "Linked or encrypted ZIP member")
        require(info.is_dir() or stat.S_IFMT(mode) in (0, stat.S_IFREG),
                "Nonregular ZIP member")
        require(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                "Unexpected ZIP compression")
        require(info.file_size <= limits["zip_member_bytes"], "ZIP member exceeds cap")
        total += info.file_size
        require(total <= limits["zip_total_bytes"], "ZIP expansion exceeds cap")
        rows.append({"path": name, "bytes": info.file_size, "compressed_bytes": info.compress_size,
                     "crc32": "%08x" % info.CRC, "mode": mode, "directory": info.is_dir()})
    require(sum(not row["directory"] for row in rows) ==
            policy["original"]["observed_uploaded_files"], "Original45-file inventory differs")
    return rows

def compact(value):
    return (json.dumps(value, sort_keys=True, separators=(",", ":")) + "\n").encode("utf-8")

def prepare(checkout, out):
    policy, policy_pin, activation, binding = inputs(checkout, out)
    limits, original = policy["limits"], policy["original"]
    token = os.environ.get("TERMINAL_ACTIONS_TOKEN")
    require(bool(token), "Read-only Actions token is unavailable")
    phase("read_original_run_metadata")
    run_raw, run = api_json("/repos/" + REPOSITORY + "/actions/runs/" + str(SOURCE_RUN), token)
    require(run["id"] == SOURCE_RUN and run["head_sha"] == original["head_sha"]
            and run["run_attempt"] == 1 and run["workflow_id"] == original["workflow_id"]
            and run["status"] == "completed" and run["conclusion"] == "failure",
            "Original failed-run metadata differs")
    phase("read_original_artifact_metadata")
    artifact_raw, artifact = api_json("/repos/" + REPOSITORY + "/actions/artifacts/" +
                                      str(SOURCE_ARTIFACT), token)
    require(artifact["id"] == SOURCE_ARTIFACT and artifact["name"] == original["artifact_name"]
            and artifact["size_in_bytes"] == SOURCE_ZIP_BYTES
            and artifact["digest"] == "sha256:" + SOURCE_ZIP_SHA
            and not artifact["expired"]
            and artifact["workflow_run"]["id"] == SOURCE_RUN
            and artifact["workflow_run"]["head_sha"] == original["head_sha"],
            "Original artifact metadata differs")
    exact_write(out / "source_run.actual.json", run_raw)
    exact_write(out / "source_artifact.actual.json", artifact_raw)
    original_zip = out.parent / ("original-artifact-" + str(SOURCE_ARTIFACT) + ".zip")
    phase("download_exact_original_zip")
    zip_pin = download_original(original_zip, token, policy)
    del token
    expected = {}
    for row in policy["selected_members"]:
        safe_member(row["path"])
        require(row["path"] not in expected, "Duplicate selected original member")
        expected[row["path"]] = row
    shards, pending, totals = [], [], {"selected_raw_bytes": 0, "shard_bytes": 0, "chunks": 0}
    members = []
    def shard_body(chunks):
        return compact({"schema": "p196.terminal.original-member-chunks.v1",
                        "source_run": SOURCE_RUN, "source_artifact": SOURCE_ARTIFACT,
                        "source_zip_sha256": SOURCE_ZIP_SHA, "policy": policy_pin,
                        "chunks": chunks})
    def flush():
        nonlocal pending
        if not pending:
            return
        raw = shard_body(pending)
        require(len(raw) <= limits["shard_json_bytes"], "Shard JSON exceeds fixed cap")
        require(len(shards) < limits["shard_count"], "Shard count exceeds fixed cap")
        index = len(shards)
        path = "shards/%03d.json" % index
        exact_write(out / path, raw)
        pin = identity(raw)
        shards.append({"index": index, "path": path, "chunks": len(pending), **pin})
        totals["shard_bytes"] += len(raw)
        require(totals["shard_bytes"] <= limits["all_shard_bytes"],
                "Complete derived carrier exceeds fixed cap")
        pending = []
    phase("verify_original_zip_inventory")
    with zipfile.ZipFile(original_zip, "r") as archive:
        inventory = zip_inventory(archive, policy)
        by_name = {row["path"]: row for row in inventory if not row["directory"]}
        require(set(expected) <= set(by_name), "Selected original member missing")
        result_raw = archive.read("RESULT.json")
        equal_pin(result_raw, original["result_pin"])
        result = unique_json(result_raw)
        require(result["status"] == "FAILED_MAINTENANCE"
                and result["run_id"] == str(SOURCE_RUN)
                and result["commit"] == original["head_sha"]
                and result["native_actions"] == 0
                and result["failure"] == "Required maintenance command failed: checkpoints-write",
                "Original controller result scope differs")
        actual = {"RESULT.json": original["result_pin"]}
        for command in result["commands"]:
            row = command["log"]
            require(row["path"].startswith("logs/") and row["path"].endswith(".log"),
                    "Unexpected original command log path")
            require(row["path"] not in actual, "Repeated original log")
            actual[row["path"]] = row
        for row in result["generated_changes"]:
            require(not row.get("deleted") and row["mode"] == "100644",
                    "Unexpected original generated disposition")
            path = "generated/" + row["path"]
            require(path not in actual, "Repeated original generated file")
            actual[path] = row
        require(set(actual) == set(expected), "Original complete selected inventory differs")
        for name in sorted(expected, key=lambda name: (name.startswith("generated/"), name)):
            phase("verify_and_encode_original_member:" + name)
            row = expected[name]
            require(all(row[k] == actual[name][k] for k in ("bytes", "sha256", "git_blob")),
                    "Policy does not match original result member pin")
            require(by_name[name]["bytes"] == row["bytes"], "ZIP declared member size differs")
            with archive.open(name, "r") as stream:
                raw = stream.read(row["bytes"] + 1)
            pin = equal_pin(raw, row)
            totals["selected_raw_bytes"] += len(raw)
            require(totals["selected_raw_bytes"] <= limits["selected_bytes"],
                    "Selected original byte budget exceeded")
            count = max(1, (len(raw) + limits["raw_chunk_bytes"] - 1) // limits["raw_chunk_bytes"])
            members.append({"path": name, "role": row["role"], "chunks": count,
                            "target_path": row.get("target_path"), "mode": row.get("mode"),
                            **pin})
            for index in range(count):
                offset = index * limits["raw_chunk_bytes"]
                part = raw[offset:offset + limits["raw_chunk_bytes"]]
                compressed = gzip.compress(part, compresslevel=6, mtime=0)
                piece = {"path": name, "index": index, "count": count, "offset": offset,
                         "original_member": pin, "raw_chunk": identity(part),
                         "gzip_chunk": identity(compressed),
                         "data": base64.b64encode(compressed).decode("ascii")}
                candidate = pending + [piece]
                if pending and len(shard_body(candidate)) > limits["shard_json_bytes"]:
                    flush()
                pending.append(piece)
                require(len(shard_body(pending)) <= limits["shard_json_bytes"],
                        "Individual original chunk exceeds shard cap")
                totals["chunks"] += 1
        flush()
    phase("write_derived_bundle_manifest")
    atomic_json(out / "ZIP_INVENTORY.json", {"original_zip": zip_pin, "members": inventory})
    manifest = {"schema": "p196.terminal.original-generated-relay.bundle.v1",
                "status": "EXACT_ORIGINAL_BYTES_DERIVED_NO_NATIVE",
                "original": original, "policy": policy_pin,
                "relay_run_id": os.environ["GITHUB_RUN_ID"],
                "relay_run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
                "relay_commit": os.environ["GITHUB_SHA"], "activation": binding["manifest"],
                "members": members, "shards": shards, "totals": totals,
                "zip_inventory": identity((out / "ZIP_INVENTORY.json").read_bytes()),
                "native_actions": 0, "provider_actions": 0, "ref_mutations": 0,
                "original_regeneration": False, "unselected_members_exported": False}
    atomic_json(out / "BUNDLE_MANIFEST.json", manifest)
    manifest_pin = identity((out / "BUNDLE_MANIFEST.json").read_bytes())
    matrix = {"include": [{"index": "%03d" % row["index"]} for row in shards]}
    require(0 < len(shards) <= limits["shard_count"], "Empty or unbounded export matrix")
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as stream:
        stream.write("matrix=" + json.dumps(matrix, separators=(",", ":")) + "\n")
        stream.write("manifest_sha256=" + manifest_pin["sha256"] + "\n")
    return {"schema": "p196.terminal.original-generated-relay.result.v1",
            "status": "PREPARED_EXACT_ORIGINAL_CARRIERS", "manifest": manifest_pin,
            "source_artifact": SOURCE_ARTIFACT, "source_zip": zip_pin,
            "selected_members": len(members), "shards": len(shards), "totals": totals,
            "native_actions": 0, "provider_actions": 0, "ref_mutations": 0}

def emit(checkout, out, bundle, index):
    policy, policy_pin, activation, binding = inputs(checkout, out)
    limits = policy["limits"]
    require(re.fullmatch(r"\d{3}", index) and int(index) < limits["shard_count"],
            "Invalid bounded relay shard index")
    phase("bind_derived_bundle_manifest")
    manifest_path = bundle / "BUNDLE_MANIFEST.json"
    require(manifest_path.is_file() and not manifest_path.is_symlink()
            and manifest_path.stat().st_size <= 1024**2, "Unsafe bundle manifest")
    manifest_raw = manifest_path.read_bytes()
    manifest_pin = identity(manifest_raw)
    expected_sha = os.environ.get("TERMINAL_RELAY_MANIFEST_SHA256", "")
    require(re.fullmatch(r"[0-9a-f]{64}", expected_sha)
            and manifest_pin["sha256"] == expected_sha, "Producer manifest binding differs")
    manifest = unique_json(manifest_raw)
    require(manifest["schema"] == "p196.terminal.original-generated-relay.bundle.v1"
            and manifest["status"] == "EXACT_ORIGINAL_BYTES_DERIVED_NO_NATIVE"
            and manifest["original"] == policy["original"]
            and manifest["policy"] == policy_pin
            and manifest["relay_run_id"] == os.environ["GITHUB_RUN_ID"]
            and manifest["relay_run_attempt"] == "1"
            and manifest["relay_commit"] == os.environ["GITHUB_SHA"]
            and manifest["activation"] == binding["manifest"]
            and manifest["native_actions"] == 0 and manifest["provider_actions"] == 0,
            "Derived bundle original/current execution provenance differs")
    expected = {row["path"]: row for row in policy["selected_members"]}
    require(len(manifest["members"]) == len(expected)
            and {row["path"] for row in manifest["members"]} == set(expected),
            "Bundle member scope differs")
    for row in manifest["members"]:
        require(all(row[k] == expected[row["path"]][k]
                    for k in ("bytes", "sha256", "git_blob")),
                "Bundle member identity differs from frozen original")
    shards = manifest["shards"]
    require(0 < len(shards) <= limits["shard_count"]
            and [row["index"] for row in shards] == list(range(len(shards))),
            "Bundle shard inventory differs")
    require(sum(row["bytes"] for row in shards) <= limits["all_shard_bytes"],
            "Complete carrier byte budget differs")
    for row in shards:
        require(row["path"] == "shards/%03d.json" % row["index"]
                and row["bytes"] <= limits["shard_json_bytes"], "Unexpected shard path or cap")
    require(int(index) < len(shards), "Requested shard is absent")
    phase("bind_selected_shard:" + index)
    selected = shards[int(index)]
    path = bundle / selected["path"]
    require(path.is_file() and not path.is_symlink()
            and path.stat().st_size == selected["bytes"], "Unsafe selected shard")
    raw = path.read_bytes()
    equal_pin(raw, selected)
    value = unique_json(raw)
    require(value["schema"] == "p196.terminal.original-member-chunks.v1"
            and value["source_run"] == SOURCE_RUN
            and value["source_artifact"] == SOURCE_ARTIFACT
            and value["source_zip_sha256"] == SOURCE_ZIP_SHA
            and value["policy"] == policy_pin, "Shard origin differs")
    for chunk in value["chunks"]:
        require(chunk["path"] in expected, "Unexpected original member in shard")
        require(chunk["original_member"] ==
                {k: expected[chunk["path"]][k] for k in ("bytes", "sha256", "git_blob")},
                "Chunk member pin differs")
        require(0 <= chunk["index"] < chunk["count"]
                and chunk["offset"] == chunk["index"] * limits["raw_chunk_bytes"]
                and chunk["raw_chunk"]["bytes"] <= limits["raw_chunk_bytes"],
                "Chunk offset or bound differs")
    wire = base64.b64encode(raw).decode("ascii")
    pieces = [wire[i:i+32768] for i in range(0, len(wire), 32768)]
    header = {"schema": "p196.terminal.original-relay-log.v1",
              "source_run": SOURCE_RUN, "source_artifact": SOURCE_ARTIFACT,
              "source_zip_sha256": SOURCE_ZIP_SHA, "policy": policy_pin,
              "relay_run_id": os.environ["GITHUB_RUN_ID"],
              "relay_commit": os.environ["GITHUB_SHA"],
              "bundle_manifest": manifest_pin, "shard": selected,
              "parts": len(pieces), "wire_bytes": len(wire),
              "wire_sha256": hashlib.sha256(wire.encode("ascii")).hexdigest(),
              "native_actions": 0}
    output = []
    if int(index) == 0:
        output.append("TERMINAL_ORIGINAL_RELAY_MANIFEST " +
                      base64.b64encode(manifest_raw).decode("ascii"))
    output.append("TERMINAL_ORIGINAL_RELAY_BEGIN " + json.dumps(header, sort_keys=True))
    for number, piece in enumerate(pieces):
        output.append("TERMINAL_ORIGINAL_RELAY_CHUNK " + json.dumps({
            "index": number, "sha256": hashlib.sha256(piece.encode("ascii")).hexdigest(),
            "data": piece}, sort_keys=True))
    output.append("TERMINAL_ORIGINAL_RELAY_END " + header["wire_sha256"])
    require(sum(len(line.encode("utf-8")) + 1 for line in output) <
            limits["per_job_log_bytes"] - 65536, "Bounded relay output exceeds cap")
    phase("emit_selected_shard:" + index)
    for line in output:
        print(line, flush=True)
    return {"schema": "p196.terminal.original-generated-relay.result.v1",
            "status": "EXACT_SHARD_EXPORTED", "index": int(index),
            "bundle_manifest": manifest_pin, "shard": selected,
            "native_actions": 0, "provider_actions": 0, "ref_mutations": 0}

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("action", choices=("prepare", "emit"))
    parser.add_argument("--checkout", required=True)
    parser.add_argument("--evidence", required=True)
    parser.add_argument("--bundle")
    parser.add_argument("--index")
    args = parser.parse_args()
    root, out = Path(args.checkout).resolve(), Path(args.evidence).resolve()
    out.mkdir(parents=True, exist_ok=True)
    result_path = out / "RELAY_RESULT.json"
    require(not result_path.exists(), "Existing relay result must be preserved")
    begin = time.monotonic()
    try:
        if args.action == "prepare":
            result = prepare(root, out)
        else:
            require(args.bundle is not None and args.index is not None,
                    "Emit requires the exact bundle and index")
            result = emit(root, out, Path(args.bundle).resolve(), args.index)
        code = 0
    except Exception as error:
        frames = traceback.extract_tb(error.__traceback__)
        result = {"schema": "p196.terminal.original-generated-relay.result.v1",
                  "status": "FAILED_RELAY_PRESERVED", "action": args.action,
                  "failure_type": type(error).__name__, "failure_phase": PHASE,
                  "failure_locations": [{"file": Path(frame.filename).name, "line": frame.lineno,
                                         "function": frame.name} for frame in frames[-8:]],
                  "failure": str(error)[:512] if type(error).__name__ == "VerificationError"
                             else "Relay operation failed; no URL, credential or unverified bytes are printed.",
                  "native_actions": 0, "provider_actions": 0, "ref_mutations": 0}
        if isinstance(error, urllib.error.HTTPError):
            status = error.code if isinstance(error.code, int) and 100 <= error.code <= 599 else None
            result["http_status"] = status
            result["http_reason"] = (HTTPStatus(status).phrase
                                     if status in HTTPStatus._value2member_map_
                                     else "Unrecognized HTTP status")
            result["http_endpoint_class"] = ("github_api"
                if urllib.parse.urlsplit(error.url).hostname == "api.github.com"
                else "artifact_storage")
        code = 1
    result["elapsed_seconds"] = time.monotonic() - begin
    result["relay_run_id"] = os.environ.get("GITHUB_RUN_ID")
    result["relay_commit"] = os.environ.get("GITHUB_SHA")
    atomic_json(result_path, result)
    print("TERMINAL_ORIGINAL_RELAY_RESULT " + json.dumps(result, sort_keys=True), flush=True)
    return code

if __name__ == "__main__":
    sys.exit(main())
