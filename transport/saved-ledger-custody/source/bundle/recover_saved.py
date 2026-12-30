#!/usr/bin/env python3
"""Recover one saved artifact and publish recovery-only Git custody. No producer/native rerun."""
import argparse
import base64
import datetime as dt
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import shutil
import signal
import stat
import subprocess
import sys
import time
import unittest
import zipfile

SCHEMA = "p196.saved-recovery.native-custody.v1"
CONFIG_PIN = {"bytes":6761,"sha256":"d4fe08f07ae26c87d2260ed1f2b3bea69340f5d3fa12c877414a2f3f6e064df5","git_blob":"965a1d8bf298ffb02a782de1ae73f39f2e7acf23"}
HERE = Path(__file__).resolve().parent
PYTHON = str(Path(sys.executable).resolve(strict=True))
REMOTE = "https://github.com/taco-jpg/p196-algorithm.git"
PREFIX = "refs/heads/organization/physical-ledger-recovery-"
INNER_PREFIX = "p196-ledger-integration-evidence/integration/"
OUTER_PREFIX = "p196-ledger-recovery-output/"
CURRENT = {"schema": SCHEMA + ".execution", "status": "NOT_STARTED", "phases": [],
           "acquisition": None, "source_validation": None, "saved_archive": None,
           "custody": None, "publication": None, "original_producer_requests": 0,
           "original_LOG_requests": 0, "producer_rerun": False, "native_commands": 0,
           "candidate": None, "canonical_gate_acceptance": None, "Root_DATA_acceptance": None}

def raw_pin(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def module(path, name):
    spec = importlib.util.spec_from_file_location(name, path)
    value = importlib.util.module_from_spec(spec)
    sys.modules[name] = value
    spec.loader.exec_module(value)
    return value

_config_raw = (HERE / "configuration.json").read_bytes()
if raw_pin(_config_raw) != CONFIG_PIN:
    raise SystemExit("EXACT_SAVED_RECOVERY_CONFIGURATION")
CONFIG = json.loads(_config_raw)
for _name, _expected in CONFIG["programs"].items():
    if raw_pin((HERE / _name).read_bytes()) != _expected:
        raise SystemExit("LITERAL_PROGRAM_IDENTITY")
G = module(HERE / "generation_runner.py", "saved_recovery_utilities")
R = module(HERE / "relay.py", "saved_recovery_original_parser")
O = module(HERE / "relay.py", "saved_recovery_outer_transport")
D = G.load_driver(HERE / "outercatalog_driver.py")
need, pin, parsed, encoded, read, write = G.need, G.pin, G.parsed, G.encoded, G.regular_read, G.write_new
LIMITS = CONFIG["limits"]
REPORTS, regular_bytes, identity, parse = R.REPORTS, R.regular_bytes, R.identity, R.parse
for _name, _expected in CONFIG["records"].items():
    need(pin(read(HERE / _name, LIMITS["metadata_file_bytes"])) == _expected, "EXACT_PRIOR_FAILURE_RECORD")
FAILED_MANIFEST = parsed(read(HERE / "failed-manifest.json", LIMITS["metadata_file_bytes"]))
FAILED_RECEIPT = parsed(read(HERE / "failed-receipt.json", LIMITS["metadata_file_bytes"]))

def complete_pin(value, maximum=536870912):
    need(isinstance(value, dict) and set(value) == {"bytes", "sha256", "git_blob"}, "PIN_FIELDS")
    need(type(value["bytes"]) is int and 0 <= value["bytes"] <= maximum
         and isinstance(value["sha256"], str) and re.fullmatch("[0-9a-f]{64}", value["sha256"])
         and isinstance(value["git_blob"], str) and re.fullmatch("[0-9a-f]{40}", value["git_blob"]), "PIN_VALUE")
    return value

def utc(text):
    need(isinstance(text, str) and text.endswith("Z"), "UTC_TIME")
    return dt.datetime.fromisoformat(text[:-1] + "+00:00")

def fresh_scope(authority, now):
    fields = {"enabled", "scope", "nonce", "issued_at", "expires_at", "activation_limit",
              "owner_agent_id", "ownership", "main_before", "publication_base", "custody_ref",
              "custody_expected_old", "custody_push_limit", "saved_artifact_requests",
              "original_producer_artifact_requests", "original_log_requests", "native_commands",
              "main_updates", "validation_ref_updates", "existing_ref_rewrites"}
    need(isinstance(authority, dict) and set(authority) == fields, "AUTHORITY_FIELDS")
    a = authority
    need(a["enabled"] is True and a["scope"] == "one-saved-artifact-and-fresh-recovery-custody"
         and a["activation_limit"] == a["saved_artifact_requests"] == a["custody_push_limit"] == 1
         and a["original_producer_artifact_requests"] == a["original_log_requests"] == a["native_commands"] == 0
         and a["main_updates"] == a["validation_ref_updates"] == a["existing_ref_rewrites"] == 0,
         "EXACT_RECOVERY_ONLY_AUTHORITY")
    need(isinstance(a["nonce"], str) and re.fullmatch("[0-9a-f]{32,64}", a["nonce"])
         and a["custody_ref"] == PREFIX + a["nonce"] and a["custody_expected_old"] is None,
         "CREATION_ONLY_CUSTODY_REF")
    for label in ("main_before", "publication_base"):
        value = a[label]
        fields = {"commit", "tree"} if label == "main_before" else {"ref", "commit", "tree"}
        need(isinstance(value, dict) and set(value) == fields
             and all(isinstance(value[k], str) and re.fullmatch("[0-9a-f]{40}", value[k])
                     for k in ("commit", "tree")), "PUBLISHED_BASE_IDENTITY")
    need(a["publication_base"]["ref"] in ("refs/heads/main",
             "refs/heads/organization/physical-reorganization-validation"),
         "FIXED_PUBLISHED_BASE_REF")
    own = a["ownership"]
    need(type(a["owner_agent_id"]) is int and a["owner_agent_id"] > 0
         and isinstance(own, dict) and set(own) == {"agent_id", "fences", "receipt"}
         and own["agent_id"] == a["owner_agent_id"]
         and set(own["fences"]) == {"assembly", "transport", "organization"}
         and all(type(v) is int and v > 0 for v in own["fences"].values()), "CURRENT_OWNERSHIP")
    complete_pin(own["receipt"], LIMITS["metadata_file_bytes"])
    issued, expiry = utc(a["issued_at"]), utc(a["expires_at"])
    need(issued <= now <= expiry and 0 < (expiry - issued).total_seconds() <= 14400,
         "CURRENT_AUTHORITY_WINDOW")
    return a

def selection_scope(value, env, event, now):
    need(value.get("schema") == SCHEMA + ".Root-controls"
         and value.get("status") == "GENUINE_ROOT_BOUND_PENDING_ACTUAL_REVIEW"
         and value.get("configuration") == CONFIG_PIN
         and value.get("saved_target") == CONFIG["saved_target"]
         and value.get("consumed_original") == CONFIG["consumed_original"], "EXACT_CONTROL")
    for role in ("source", "Root_source_adoption", "Root_input_admission", "independent_review"):
        complete_pin(value.get(role), LIMITS["metadata_file_bytes"])
    need(value.get("candidate") is None and value.get("canonical_gate_acceptance") is None
         and value.get("native_acceptance") is None, "NO_INVENTED_CANDIDATE")
    a = fresh_scope(value.get("authority"), now)
    expected = {"GITHUB_REPOSITORY": CONFIG["repository"], "GITHUB_REPOSITORY_ID": str(CONFIG["repository_id"]),
                "GITHUB_ACTOR_ID": str(CONFIG["actor_id"]), "GITHUB_RUN_ATTEMPT": "1",
                "GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/main"}
    need(all(env.get(k) == v for k, v in expected.items()), "EXACT_EVENT_ENVIRONMENT")
    head = env.get("GITHUB_SHA", "")
    need(re.fullmatch("[0-9a-f]{40}", head) and env.get("GITHUB_WORKFLOW_SHA") == head
         and env.get("GITHUB_WORKFLOW_REF") == CONFIG["repository"] + "/" + CONFIG["workflow_path"] + "@refs/heads/main"
         and re.fullmatch("[1-9][0-9]{0,19}", env.get("GITHUB_RUN_ID", "")), "CURRENT_WORKFLOW")
    need(event.get("ref") == "refs/heads/main" and event.get("before") == a["main_before"]["commit"]
         and event.get("after") == head and head != event["before"]
         and event.get("created") is False and event.get("deleted") is False and event.get("forced") is False
         and event.get("head_commit", {}).get("id") == head
         and event.get("repository", {}).get("id") == CONFIG["repository_id"]
         and event.get("repository", {}).get("full_name") == CONFIG["repository"]
         and event.get("sender", {}).get("id") == CONFIG["actor_id"], "EXACT_PUSH_EVENT")
    need(now < utc(CONFIG["saved_expiry"]), "SAVED_ARTIFACT_EXPIRED")
    return {"run_id": int(env["GITHUB_RUN_ID"]), "attempt": 1, "head": head,
            "before": event["before"], "source_review": value["Root_source_adoption"]}

def outer_profile():
    O.TARGET = dict(CONFIG["saved_target"])
    O.RUN_URL = O.API + "/actions/runs/" + str(O.TARGET["run_id"])
    O.ARTIFACT_URL = O.API + "/actions/artifacts/" + str(O.TARGET["artifact_id"])
    O.ZIP_URL = O.ARTIFACT_URL + "/zip"
    O.ROOTS = {"p196-ledger-recovery-output", "p196-evidence-transfer-52817457326-1",
               "p196-evidence-transfer-52817457326-1-fixtures"}
    O.LIMITS = dict(O.LIMITS, wall_seconds=LIMITS["aggregate_seconds"],
                    requests=4, metadata_gets=2, archive_gets=1, signed_delivery_gets=1,
                    blob_posts=0, sent_bytes=0, received_bytes=LIMITS["outer_received_bytes"],
                    file_bytes=LIMITS["parent_file_bytes"], zip_members=LIMITS["outer_members"],
                    zip_member_bytes=LIMITS["outer_member_bytes"], zip_total_bytes=LIMITS["outer_expanded_bytes"],
                    zip_directory_bytes=LIMITS["outer_directory_bytes"])
    need(O.TARGET["artifact_id"] != R.TARGET["artifact_id"] and O.ZIP_URL != R.ZIP_URL
         and O.LIMITS["blob_posts"] == 0, "NEVER_REACQUIRE_CONSUMED_ORIGINAL")
    return O

def prior_failure_scope(manifest, receipt):
    need(manifest["source"] == receipt["source"] == CONFIG["consumed_original"]
         and manifest["complete"] is False and receipt["complete"] is False
         and manifest["stage"] == receipt["stage"] == "critical_diagnostic_publication"
         and manifest["failure"] == receipt["failure"] == {"code": "LOCAL_OR_RESPONSE_FAILURE",
                                                           "type": "RemoteDisconnected"},
         "EXACT_PRIOR_FAILURE")
    need(manifest["inventory_complete"] is True and manifest["chunks"] == []
         and manifest["archive_gzip"] is None and manifest["ledger_gzip"] is None
         and manifest["counts"] == receipt["counts"]
         and manifest["counts"]["archive_gets"] == 1 and manifest["counts"]["blob_posts"] == 24,
         "PRIOR_CONSUMED_COUNTS")
    rows = manifest["publication"]
    need(len(rows) == 24 and all(row["acknowledged"] is True for row in rows[:23])
         and rows[-1]["acknowledged"] is False
         and rows[-1]["outcome"] == "REQUEST_OUTCOME_UNKNOWN", "UNKNOWN_POST_REMAINS_UNKNOWN")
    need(manifest["original_integration_outputs"]["outputs"] == CONFIG["output_pins"]
         and manifest["original_integration_outputs"]["original_wrapper_outcome"] == "FAILED"
         and manifest["candidate"] is None and manifest["canonical_gate_acceptance"] is None,
         "EIGHT_OUTPUTS_WITHOUT_CANDIDATE")
    return manifest["original_integration_outputs"]

def stream_member(package, info, destination, expected, remaining):
    sha = hashlib.sha256(); git = hashlib.sha1(b"blob " + str(info.file_size).encode("ascii") + b"\0")
    count = 0
    target = destination.open("xb") if destination is not None else None
    try:
        with package.open(info, "r") as stream:
            while True:
                remaining()
                block = stream.read(min(65536, info.file_size + 1 - count))
                if not block:
                    break
                count += len(block); need(count <= info.file_size, "COMPLETE_MEMBER_BOUND")
                sha.update(block); git.update(block)
                if target is not None:
                    target.write(block)
        need(count == info.file_size, "COMPLETE_MEMBER_LENGTH")
        value = {"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}
        if expected is not None:
            need(value == expected, "COMPLETE_MEMBER_IDENTITY")
        if target is not None:
            target.flush(); os.fsync(target.fileno())
        return value
    finally:
        if target is not None:
            target.close()

def inspect_saved(outer, original, history, remaining):
    directory = O.zip_directory_scope(outer)
    selected = {OUTER_PREFIX + "original.zip": ("original.zip", FAILED_MANIFEST["archive_identity"]),
                OUTER_PREFIX + "manifest.json": ("failed-manifest.json", CONFIG["failed_manifest"]),
                OUTER_PREFIX + "receipt.json": ("failed-receipt.json", CONFIG["failed_receipt"])}
    names, offsets, rows, total = set(), set(), [], 0
    with zipfile.ZipFile(outer, "r", allowZip64=False) as package:
        infos = package.infolist()
        need(len(infos) == directory["member_count"], "SAVED_DIRECTORY_COUNT")
        for info in infos:
            row = O.member_scope(info); name = row["path"]
            need(name not in names and info.header_offset not in offsets, "SAVED_DUPLICATE_MEMBER")
            names.add(name); offsets.add(info.header_offset); total += info.file_size
            need(total <= LIMITS["outer_expanded_bytes"], "SAVED_EXPANSION_CAP")
            dest, expected = None, None
            if name in selected:
                leaf, expected = selected[name]
                dest = original / leaf if leaf == "original.zip" else history / leaf
            value = stream_member(package, info, dest, expected, remaining)
            row.update(identity=value, complete_CRC_checked=True)
            rows.append(row)
    need(set(selected).issubset(names), "SAVED_REQUIRED_ORIGINAL_AND_TERMINALS")
    need(read(history / "failed-manifest.json", LIMITS["metadata_file_bytes"]) == read(HERE / "failed-manifest.json", LIMITS["metadata_file_bytes"])
         and read(history / "failed-receipt.json", LIMITS["metadata_file_bytes"]) == read(HERE / "failed-receipt.json", LIMITS["metadata_file_bytes"]),
         "LITERAL_PRIOR_FAILURE_BYTES")
    prior_failure_scope(FAILED_MANIFEST, FAILED_RECEIPT)
    return {"schema": SCHEMA + ".saved-members", "target": CONFIG["saved_target"],
            "directory": directory, "members": rows, "total_uncompressed_bytes": total,
            "complete": True, "members_executed": False}

def verify_original_outputs(relay, outputs, remaining):
    need(relay.inventory_complete is True and relay.snapshot == FAILED_MANIFEST["original_snapshot"]
         and relay.integration_outputs == FAILED_MANIFEST["original_integration_outputs"]
         and relay.diagnostics == FAILED_MANIFEST["diagnostics"],
         "ORIGINAL_SNAPSHOT_AND_INTEGRATION_JOINS")
    members = {row["path"]: row for row in relay.inventory}
    phases = [phase_join(name, relay.output, members, passed) for name, passed in
              (("01-cases-wrapper", True), ("02-cases-post14d", True), ("22-post14d-integration", True),
               ("23-isolated-clone", True), ("24-isolated-checkout", True), ("25-isolated-baseline", False))]
    with zipfile.ZipFile(relay.output / "original.zip", "r", allowZip64=False) as package:
        for name, expected in CONFIG["output_pins"].items():
            path = INNER_PREFIX + name
            need(path in members and members[path]["identity"] == expected, "EXACT_EIGHT_OUTPUT_DOMAIN")
            actual = stream_member(package, package.getinfo(path), outputs / name, expected, remaining)
            need(actual == R.file_identity(outputs / name, expected["bytes"], remaining), "OUTPUT_DISK_READBACK")
    need(sorted(p.name for p in outputs.iterdir()) == sorted(CONFIG["output_pins"]), "ONLY_EIGHT_OUTPUTS")
    return {"schema": SCHEMA + ".original-validation", "complete": True,
            "original_archive": relay.archive_identity, "member_inventory_complete": True,
            "original_snapshot": relay.snapshot, "original_integration_outputs": relay.integration_outputs,
            "phase_custody": phases, "outputs": CONFIG["output_pins"],
            "original_wrapper_outcome": "FAILED", "canonical_gate_acceptance": None,
            "inverse_reexecuted": False, "Root_DATA_acceptance": None, "candidate": None,
            "native_acceptance": None}

def split_gzip(source, destination, remaining):
    expected = R.file_identity(source, CONFIG["saved_target"]["archive"]["bytes"], remaining)
    need(expected["bytes"] == CONFIG["saved_target"]["archive"]["bytes"]
         and expected["sha256"] == CONFIG["saved_target"]["archive"]["sha256"], "SAVED_WHOLE_BYTES")
    zipped = destination / "saved-artifact.zip.gz"
    with source.open("rb") as src, zipped.open("xb") as raw:
        with gzip.GzipFile(filename="", mode="wb", fileobj=raw, compresslevel=6, mtime=0) as out:
            while True:
                remaining(); block = src.read(65536)
                if not block:
                    break
                out.write(block)
                need(raw.tell() <= LIMITS["gzip_bytes"], "SAVED_GZIP_BOUND")
        raw.flush(); os.fsync(raw.fileno())
    compressed = R.file_identity(zipped, LIMITS["gzip_bytes"], remaining)
    count, sha, git = 0, hashlib.sha256(), hashlib.sha1(b"blob " + str(expected["bytes"]).encode("ascii") + b"\0")
    with gzip.open(zipped, "rb") as inverse:
        while True:
            remaining(); block = inverse.read(65536)
            if not block:
                break
            count += len(block); need(count <= expected["bytes"], "SAVED_GZIP_INVERSE_CAP")
            sha.update(block); git.update(block)
    need({"bytes": count, "sha256": sha.hexdigest(), "git_blob": git.hexdigest()} == expected,
         "SAVED_GZIP_COMPLETE_INVERSE")
    parts, offset = [], 0
    with zipped.open("rb") as stream:
        while True:
            remaining(); raw = stream.read(LIMITS["gzip_part_bytes"])
            if not raw:
                break
            need(len(parts) < LIMITS["gzip_parts"], "FINITE_SAVED_PARTS")
            name = "part-%03d.gzpart" % len(parts)
            write(destination / name, raw, LIMITS["gzip_part_bytes"])
            parts.append({"path": "archive/" + name, "offset": offset, "identity": pin(raw)})
            offset += len(raw)
    need(offset == compressed["bytes"] and R.file_identity(source, expected["bytes"], remaining) == expected,
         "SAVED_GZIP_WHOLE_STABLE")
    return {"schema": SCHEMA + ".saved-archive", "original_identity": expected,
            "compressed_identity": compressed, "compression": "gzip", "parts": parts,
            "whole_inverse_verified": True, "nested_original_identity": FAILED_MANIFEST["archive_identity"]}

def custody_domain(rows):
    need(0 < len(rows) <= LIMITS["custody_files"], "CUSTODY_FILE_COUNT")
    names, total = set(), 0
    for row in rows:
        path = row["path"]; G.relative(path)
        need(path not in names and path.split("/")[0] in {"archive", "outputs", "diagnostics", "records"},
             "CUSTODY_ONLY_PATHS")
        names.add(path); complete_pin(row["identity"], LIMITS["custody_blob_bytes"])
        total += row["identity"]["bytes"]
    need(total <= LIMITS["custody_new_bytes"], "CUSTODY_NEW_BYTES_CAP")
    return total

def publication_fit(raw_bytes, pack_bytes):
    need(type(raw_bytes) is int and 0 < raw_bytes <= LIMITS["custody_new_bytes"], "CUSTODY_NEW_BYTES_CAP")
    need(type(pack_bytes) is int and 0 < pack_bytes <= LIMITS["pack_bytes"], "MEASURED_PACK_CAP")
    return True

def push_outcome(phase, commit, ref, readback):
    if phase["status"] != "PASS" or phase["exit_code"] != 0:
        need(readback is None, "UNKNOWN_PUSH_NO_RETRY")
        return {"status": "PUSH_FAILED_OR_UNKNOWN_NO_RETRY", "push_attempts": 1,
                "commit": commit, "ref": ref, "exact_readback": None}
    need(readback == (commit + "\t" + ref + "\n").encode("ascii"), "EXACT_NEW_REF_READBACK")
    return {"status": "PUBLISHED_RECOVERY_CUSTODY", "push_attempts": 1,
            "commit": commit, "ref": ref, "exact_readback": pin(readback)}

def phase_join(name, report_dir, members, expected_success):
    prefix = "p196-ledger-integration-evidence/phases/"
    def raw(suffix):
        path = prefix + name + "." + suffix
        need(path in REPORTS and path in members, "ORIGINAL_PHASE_MEMBER")
        value = regular_bytes(report_dir / ("report-%03d.bin" % REPORTS.index(path)), R.LIMITS["report_bytes"])
        need(identity(value) == members[path]["identity"], "WHOLE_ORIGINAL_PHASE_MEMBER")
        return value
    result = parse(raw("result.json"))
    need(result.get("label") == name and type(result.get("exit_code")) is int
         and result.get("spawn_outcome") == "PROCESS_RETURNED"
         and result.get("stream_complete") is True and result.get("overflow") is False
         and result.get("cleanup", {}).get("complete") is True
         and not result["cleanup"].get("survivors") and not result["cleanup"].get("errors")
         and set(result.get("streams", {})) == {"stdout", "stderr"}, "COMPLETE_ORIGINAL_PROCESS")
    parents = set()
    for kind in ("stdout", "stderr"):
        row = result["streams"][kind]; path = PurePosixPath(row.get("path", ""))
        need(path.is_absolute() and path.name == name + "." + kind and path.parent.name == "phases"
             and row.get("identity") == identity(raw(kind)), "ORIGINAL_PROCESS_WHOLE_STREAM")
        parents.add(str(path.parent))
    need(len(parents) == 1, "ORIGINAL_PROCESS_STREAM_PARENT")
    success = result["exit_code"] == 0 and result.get("failure") is None
    need(success is expected_success and result.get("status") == ("PASS" if success else "FAILED"),
         "ORIGINAL_PROCESS_TRUE_OUTCOME")
    return {"label": name, "identity": identity(raw("result.json")), "exit_code": result["exit_code"],
            "complete_streams": True, "complete_cleanup": True, "status": result["status"],
            "original_paths_retained": True}

def verify_commit(raw, expected_sha, tree, parent):
    need(hashlib.sha1(b"commit " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest() == expected_sha,
         "COMMIT_OBJECT_HASH")
    header = raw.split(b"\n\n", 1)[0].decode("utf-8").splitlines()
    need([x[5:] for x in header if x.startswith("tree ")] == [tree]
         and [x[7:] for x in header if x.startswith("parent ")] == [parent], "EXACT_ORDERED_PARENT")
    return True

def phase_custody(phase, folder, expected_label):
    need(phase.get("label") == expected_label and type(phase.get("exit_code")) is int
         and phase.get("spawn_outcome") == "PROCESS_RETURNED"
         and phase.get("stream_complete") is True
         and phase.get("overflow") is False
         and phase.get("cleanup", {}).get("complete") is True
         and not phase["cleanup"].get("survivors")
         and not phase["cleanup"].get("errors"), "COMPLETE_PROCESS_CUSTODY")
    need(set(phase.get("streams", {})) == {"stdout", "stderr"}, "BOTH_PROCESS_STREAMS")
    for name in ("stdout", "stderr"):
        expected_path = folder / (expected_label + "." + name)
        row = phase["streams"][name]
        need(Path(row["path"]) == expected_path
             and pin(read(expected_path, LIMITS["phase_stream_bytes"])) == row["identity"], "WHOLE_PROCESS_STREAM")
    expected_status = "PASS" if phase["exit_code"] == 0 and phase.get("failure") is None else "FAILED"
    need(phase.get("status") == expected_status, "TRUE_PROCESS_OUTCOME")
    result_raw = read(folder / (expected_label + ".result.json"), 1048576)
    need(parsed(result_raw) == phase, "WHOLE_PROCESS_RESULT")
    return phase["exit_code"] == 0 and phase["status"] == "PASS"

def raw_tree_input(a):
    repo = Path(a.repo).resolve(strict=True)
    target = Path(a.out).absolute()
    need(target.parent == repo.parent and target.name in ("published-base-tree.raw", "custody-root.raw")
         and not target.exists(), "OWNED_RAW_TREE_FILE")
    need(isinstance(a.object, str) and re.fullmatch("[0-9a-f]{40}", a.object), "EXACT_RAW_TREE_OBJECT")
    program = str(Path(shutil.which("git") or "").resolve(strict=True))
    command = [program, "-c", "core.hooksPath=/dev/null", "-c", "credential.helper="]
    env = clean_environment(repo, target.parent)
    size = subprocess.run(command + ["cat-file", "-s", a.object], cwd=repo, env=env,
                          stdin=subprocess.DEVNULL, stdout=subprocess.PIPE, stderr=sys.stderr,
                          close_fds=True, check=False)
    if size.returncode != 0:
        return size.returncode
    need(len(size.stdout) <= 64 and re.fullmatch(rb"[0-9]+\n", size.stdout)
         and int(size.stdout) <= LIMITS["metadata_file_bytes"], "RAW_TREE_SIZE_CAP")
    cap = LIMITS["metadata_file_bytes"]
    soft, hard = resource.getrlimit(resource.RLIMIT_FSIZE)
    value = cap if hard == resource.RLIM_INFINITY else min(cap, hard)
    resource.setrlimit(resource.RLIMIT_FSIZE, (value, value))
    with target.open("xb") as stream:
        result = subprocess.run(command + ["cat-file", "tree", a.object], cwd=repo, env=env,
                                stdin=subprocess.DEVNULL, stdout=stream, stderr=sys.stderr,
                                close_fds=True, check=False)
        stream.flush(); os.fsync(stream.fileno())
    if result.returncode != 0:
        return result.returncode
    raw = read(target, cap)
    need(len(raw) == int(size.stdout)
         and hashlib.sha1(b"tree " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest() == a.object,
         "COMPLETE_RAW_TREE_IDENTITY")
    print("P196_RAW_TREE " + encoded({"object": a.object, "kind": "tree", "identity": pin(raw),
          "destination": target.name, "binary_stdout_emitted": False, "complete": True}).decode("ascii").strip(),
          flush=True)
    return 0

def git_input(a):
    if a.git_kind == "tree":
        return raw_tree_input(a)
    repo = Path(a.repo).resolve(strict=True)
    input_path = Path(a.input).resolve(strict=True)
    read(input_path, LIMITS["metadata_file_bytes"])
    program = str(Path(shutil.which("git") or "").resolve(strict=True))
    command = [program, "-c", "core.hooksPath=/dev/null", "-c", "pack.threads=1",
               "-c", "pack.window=0", "-c", "pack.depth=0"]
    env = clean_environment(repo, input_path.parent)
    if a.git_kind == "hash":
        command += ["hash-object", "-w", "--no-filters", "--stdin-paths"]
    elif a.git_kind == "index":
        need(a.index is not None, "OWNED_INDEX_PATH")
        env["GIT_INDEX_FILE"] = str(Path(a.index).absolute())
        command += ["update-index", "-z", "--index-info"]
    elif a.git_kind == "check":
        command += ["cat-file", "--batch-check=%(objectname) %(objecttype) %(objectsize)"]
    else:
        need(a.git_kind == "pack" and a.out is not None, "MEASURED_PACK_ARGUMENTS")
        prefix = Path(a.out).absolute()
        need(prefix.parent.is_dir() and not prefix.exists(), "FRESH_PACK_PREFIX")
        command += ["pack-objects", "--revs", "--delta-base-offset", str(prefix)]
    with input_path.open("rb") as source:
        process = subprocess.run(command, cwd=repo, env=env, stdin=source,
                                 stdout=sys.stdout, stderr=sys.stderr, close_fds=True, check=False)
    print("P196_GIT_INPUT_EXIT " + encoded({"git_kind": a.git_kind, "exit_code": process.returncode, "native_commands": 0}).decode("ascii").strip(), file=sys.stderr, flush=True)
    return process.returncode


def clean_environment(repo, out, network=False):
    env = G.clean_environment(repo, out)
    env.update({"GIT_NO_LAZY_FETCH": "1", "GIT_TERMINAL_PROMPT": "0", "GIT_TRACE": "0",
                "GIT_TRACE_CURL": "0", "GIT_CURL_VERBOSE": "0", "GIT_CONFIG_COUNT": "0"})
    if network:
        token = os.environ.get("GH_TOKEN", "")
        need(token and "\n" not in token and "\r" not in token, "CURRENT_SCOPED_TOKEN")
        header = base64.b64encode(("x-access-token:" + token).encode("utf-8")).decode("ascii")
        env.update({"GIT_CONFIG_COUNT": "2", "GIT_CONFIG_KEY_0": "http.https://github.com/.extraheader",
                    "GIT_CONFIG_VALUE_0": "AUTHORIZATION: basic " + header,
                    "GIT_CONFIG_KEY_1": "credential.helper", "GIT_CONFIG_VALUE_1": ""})
    return env

class Runtime:
    def __init__(self, controls, context, out, private, token):
        self.control, self.context, self.out, self.private, self.token = controls, context, out, private, token
        self.repo = private / "objects"; self.repo.mkdir(mode=0o700)
        self.phases = out / "phases"; self.phases.mkdir(mode=0o700)
        self.driver, self.phase_number, self.deadline = D, 0, time.monotonic() + LIMITS["aggregate_seconds"]
        self.git_program = str(Path(shutil.which("git") or "").resolve(strict=True))
        self.outer = None
        self.inner = None

    def remaining(self):
        left = self.deadline - time.monotonic()
        need(left > 0, "AGGREGATE_DEADLINE")
        st = os.statvfs(self.private)
        need(st.f_bavail * st.f_frsize >= LIMITS["minimum_free_disk_bytes"], "MINIMUM_FREE_DISK")
        return left

    def save(self):
        if self.outer is not None:
            CURRENT["acquisition"] = {"saved_target": CONFIG["saved_target"], "counts": self.outer.counts,
                                      "http": self.outer.http, "metadata": self.outer.metadata,
                                      "archive_identity": self.outer.archive_identity,
                                      "original_producer_artifact_requests": 0, "original_LOG_requests": 0}
        G.checkpoint(self.out / "execution.json", CURRENT, LIMITS["metadata_file_bytes"])

    def proc(self, name, argv, cwd=None, seconds=1200, network=False, env_extra=None, require=True):
        self.remaining(); self.phase_number += 1
        need(self.phase_number <= LIMITS["phase_commands"], "BOUNDED_COMMAND_COUNT")
        label = "%02d-%s" % (self.phase_number, name)
        limits = dict(G.LIMITS, wall_seconds=min(seconds, LIMITS["phase_seconds"]),
                      object_bytes=LIMITS["parent_file_bytes"], stream_bytes_combined=LIMITS["phase_stream_bytes"])
        env = clean_environment(cwd or self.repo, self.out, network)
        if env_extra:
            need(set(env_extra) <= {"GIT_INDEX_FILE", "GIT_AUTHOR_NAME", "GIT_AUTHOR_EMAIL",
                                   "GIT_COMMITTER_NAME", "GIT_COMMITTER_EMAIL",
                                   "GIT_AUTHOR_DATE", "GIT_COMMITTER_DATE"}, "FINITE_PROCESS_ENVIRONMENT")
            env.update(env_extra)
        phase = self.driver.run_process(label, argv, Path(cwd or self.repo), env, self.phases, limits,
                                        min(os.sched_getaffinity(0)), self.deadline)
        CURRENT["phases"].append(phase); self.save()
        passed = phase_custody(phase, self.phases, label)
        if require:
            need(passed, "REQUIRED_PROCESS_FAILED:" + label)
        return phase, read(self.phases / (label + ".stdout"), LIMITS["phase_stream_bytes"])

    def git(self, name, args, repo=None, require=True, network=False, env_extra=None, seconds=120):
        base = [self.git_program, "-c", "core.hooksPath=/dev/null", "-c", "credential.helper=",
                "-c", "http.followRedirects=false", "-c", "pack.threads=1", "-c", "pack.window=0",
                "-c", "pack.depth=0", "-c", "protocol.ext.allow=never"]
        return self.proc(name, base + args, cwd=repo, require=require, network=network,
                         env_extra=env_extra, seconds=seconds)

    def cases(self):
        for suite, count in (("relay", 26), ("saved", 14)):
            _, raw = self.proc("cases-" + suite,
                [PYTHON, "-I", "-B", str(HERE / "recover_saved.py"), "--mode", "cases", "--suite", suite],
                cwd=HERE, seconds=300)
            lines = raw.splitlines()
            need(lines, "OWNED_CASE_RESULT")
            result = parsed(lines[-1])
            need(result.get("cases") == count and result.get("failures") == result.get("errors") == result.get("skipped") == 0
                 and result.get("original_requests") == result.get("native_commands") == 0
                 and result.get("complete") is True, "ALL_OWNED_CASES_PASS")
            write(self.out / (suite + "-cases.json"), encoded(result), LIMITS["metadata_file_bytes"])
            print("P196_SAVED_RECOVERY_CASES " + encoded(result).decode("ascii").strip(), flush=True)
        CURRENT["status"] = "OWNED_CASES_PASSED"; self.save()

    def prepare_publication(self):
        a = fresh_scope(self.control["authority"], dt.datetime.now(dt.timezone.utc))
        base = a["publication_base"]
        expected = (base["commit"] + "\t" + base["ref"] + "\n").encode("ascii")
        self.git("init-owned-object-database", ["init"], repo=self.repo)
        _, advertised = self.git("published-base-advertisement",
            ["ls-remote", "--heads", REMOTE, base["ref"]], network=True)
        need(advertised == expected, "EXACT_ADVERTISED_PUBLICATION_BASE")
        self.git("published-base-fetch",
            ["fetch", "--no-tags", "--no-recurse-submodules", "--depth=1", REMOTE, base["commit"]],
            network=True, seconds=1200)
        _, raw = self.git("published-base-commit", ["cat-file", "commit", base["commit"]])
        need(hashlib.sha1(b"commit " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest() == base["commit"],
             "LOCAL_ADVERTISED_COMMIT_IDENTITY")
        header = raw.split(b"\n\n", 1)[0].decode("utf-8").splitlines()
        need([x[5:] for x in header if x.startswith("tree ")] == [base["tree"]], "LOCAL_ADVERTISED_ROOT")
        tree_path = self.private / "published-base-tree.raw"
        self.proc("published-base-tree-file", [PYTHON, "-I", "-B", str(HERE / "recover_saved.py"),
            "--mode", "git-input", "--git-kind", "tree", "--repo", str(self.repo),
            "--object", base["tree"], "--out", str(tree_path)], seconds=120)
        tree = read(tree_path, LIMITS["metadata_file_bytes"])
        need(hashlib.sha1(b"tree " + str(len(tree)).encode("ascii") + b"\0" + tree).hexdigest() == base["tree"],
             "LOCAL_ADVERTISED_TREE_HASH")
        _, absent = self.git("pre-acquisition-custody-absence",
            ["ls-remote", "--heads", REMOTE, a["custody_ref"]], network=True)
        need(absent == b"", "CUSTODY_ALREADY_EXISTS_BEFORE_ACQUISITION")
        write(self.out / "publication-base-commit.raw", raw)
        write(self.out / "publication-base-tree.raw", tree)
        write(self.out / "publication-base.json", encoded({"base": base, "advertisement": pin(advertised),
            "fetch_before_saved_archive_request": True, "exact_parent": True, "native_acceptance": None}))
        self.save()

    def download(self):
        outer_profile()
        folder = self.out / "saved-acquisition"; folder.mkdir(mode=0o700)
        self.outer = O.Relay(self.token, self.context, folder)
        self.outer.deadline = self.deadline
        self.outer.stage = "saved_run_metadata"; self.save()
        self.outer.metadata_get(O.RUN_URL, O.verify_run, "source_run")
        self.outer.stage = "saved_artifact_metadata"; self.save()
        self.outer.metadata_get(O.ARTIFACT_URL, O.verify_artifact, "source_artifact")
        self.outer.stage = "saved_archive_redirect"; self.save()
        response, record = self.outer.once("GET", O.ZIP_URL, "archive_gets")
        try:
            self.outer.expect(response, record, 302, O.LIMITS["redirect_response_bytes"])
            location = O.delivery_url(response.headers.get("Location"))
        finally:
            response.close()
        self.outer.stage = "saved_archive_delivery"; self.save()
        response, record = self.outer.once("GET", location, "signed_delivery_gets")
        try:
            if response.code != 200:
                self.outer.expect(response, record, 200, O.TARGET["archive"]["bytes"])
            self.outer.archive_stream(response, record)
        finally:
            response.close()
        need(self.outer.counts["metadata_gets"] == 2 and self.outer.counts["archive_gets"] == 1
             and self.outer.counts["signed_delivery_gets"] == 1 and self.outer.counts["blob_posts"] == 0,
             "EXACT_SAVED_ARTIFACT_BUDGET")
        self.save()
        return folder / "original.zip"

    def validate(self, saved):
        original = self.out / "original"; original.mkdir(mode=0o700)
        history = self.out / "history"; history.mkdir(mode=0o700)
        outputs = self.out / "outputs"; outputs.mkdir(mode=0o700)
        class NoNetwork:
            def open(self, *args, **kwargs):
                raise G.Refusal("NO_ORIGINAL_ENDPOINT_OR_MEMBER_EXECUTION")
        self.inner = R.Relay(self.token, self.context, original, opener=NoNetwork())
        self.inner.deadline = self.deadline
        value = inspect_saved(saved, original, history, self.remaining)
        write(self.out / "saved-member-inventory.json", encoded(value), LIMITS["metadata_file_bytes"])
        self.inner.archive_identity = FAILED_MANIFEST["archive_identity"]
        need(R.file_identity(original / "original.zip", CONFIG["consumed_original"]["archive"]["bytes"],
                             self.remaining) == self.inner.archive_identity, "COMPLETE_NESTED_ORIGINAL")
        self.inner.inspect_members()
        result = verify_original_outputs(self.inner, outputs, self.remaining)
        need(all(self.inner.counts[k] == 0 for k in ("requests", "metadata_gets", "archive_gets",
                                                    "signed_delivery_gets", "blob_posts")),
             "OFFLINE_ORIGINAL_INSPECTION_ONLY")
        write(self.out / "original-validation.json", encoded(result), LIMITS["metadata_file_bytes"])
        CURRENT["source_validation"] = {"identity": pin(encoded(result)), "complete": True,
            "outputs": CONFIG["output_pins"], "canonical_gate_acceptance": None,
            "original_wrapper_outcome": "FAILED", "candidate": None}
        archive = self.out / "archive"; archive.mkdir(mode=0o700)
        representation = split_gzip(saved, archive, self.remaining)
        write(self.out / "saved-archive.json", encoded(representation), LIMITS["metadata_file_bytes"])
        CURRENT["saved_archive"] = representation; CURRENT["status"] = "COMPLETE_RECOVERED_DATA"; self.save()

    def publish(self):
        a = fresh_scope(self.control["authority"], dt.datetime.now(dt.timezone.utc))
        base = a["publication_base"]; ref = a["custody_ref"]
        records = []
        def add(path, source):
            value = R.file_identity(source, LIMITS["custody_blob_bytes"], self.remaining)
            records.append({"path": path, "identity": value, "source": str(source)})
        for name in sorted(CONFIG["output_pins"]):
            add("outputs/" + name, self.out / "outputs" / name)
            need(records[-1]["identity"] == CONFIG["output_pins"][name], "EXACT_OUTPUT_AT_PUBLICATION")
        for row in CURRENT["saved_archive"]["parts"]:
            add(row["path"], self.out / "archive" / row["path"].rsplit("/", 1)[-1])
            need(records[-1]["identity"] == row["identity"], "EXACT_ARCHIVE_PART_AT_PUBLICATION")
        for number, row in enumerate(self.inner.diagnostics):
            add("diagnostics/%03d.bin" % number, self.inner.output / row["local_file"])
            need(records[-1]["identity"] == row["identity"], "EXACT_DIAGNOSTIC_AT_PUBLICATION")
        names = {"failed-manifest.json": self.out / "history" / "failed-manifest.json",
                 "failed-receipt.json": self.out / "history" / "failed-receipt.json",
                 "saved-member-inventory.json": self.out / "saved-member-inventory.json",
                 "original-member-inventory.json": self.inner.output / "member-inventory.json",
                 "original-validation.json": self.out / "original-validation.json",
                 "saved-archive.json": self.out / "saved-archive.json",
                 "configuration.json": HERE / "configuration.json",
                 "Root-controls.json": self.out / "Root-controls.json",
                 "relay-cases.json": self.out / "relay-cases.json", "saved-cases.json": self.out / "saved-cases.json",
                 "publication-base.json": self.out / "publication-base.json"}
        self.save()
        names["prepublication-execution.json"] = self.out / "execution.json"
        for name, path in sorted(names.items()):
            add("records/" + name, path)
        for phase in CURRENT["phases"]:
            phase_custody(phase, self.phases, phase["label"])
            for suffix in ("stdout", "stderr", "result.json"):
                name = phase["label"] + "." + suffix
                add("records/phases/" + name, self.phases / name)
        payload_bytes = custody_domain(records)
        catalog = {"schema": SCHEMA + ".catalog", "kind": "saved-artifact-recovery-custody",
            "source": self.control["source"], "Root_source_adoption": self.control["Root_source_adoption"],
            "recovery_context": self.context, "saved_target": CONFIG["saved_target"],
            "consumed_original": CONFIG["consumed_original"],
            "previous_failed_manifest": CONFIG["failed_manifest"], "previous_failed_receipt": CONFIG["failed_receipt"],
            "original_archive_identity": self.inner.archive_identity,
            "saved_archive": CURRENT["saved_archive"], "outputs": CONFIG["output_pins"],
            "original_integration_outputs": self.inner.integration_outputs,
            "original_snapshot": self.inner.snapshot, "diagnostics": self.inner.diagnostics,
            "files": [{"path": r["path"], "identity": r["identity"]} for r in records],
            "all_original_members_CRC_and_hash_checked": True, "whole_saved_gzip_inverse": True,
            "custody_parent": base, "candidate": None, "canonical_gate_acceptance": None,
            "Root_DATA_acceptance": None, "native_acceptance": None,
            "scope": "Complete prepublication recovered data. Later push receipts remain in the run evidence."}
        custody = self.private / "custody-tree"; custody.mkdir(mode=0o700)
        write(custody / "catalog.json", encoded(catalog), LIMITS["metadata_file_bytes"])
        catalog_pin = R.file_identity(custody / "catalog.json", LIMITS["metadata_file_bytes"], self.remaining)
        listing = records + [{"path": "catalog.json", "identity": catalog_pin, "source": str(custody / "catalog.json")}]
        need(len(listing) <= LIMITS["custody_files"] and payload_bytes + catalog_pin["bytes"] <= LIMITS["custody_new_bytes"],
             "WHOLE_CUSTODY_FIT")
        pathlist = self.private / "custody-paths"
        write(pathlist, "".join(row["source"] + "\n" for row in listing).encode("utf-8"), LIMITS["metadata_file_bytes"])
        _, hashed = self.proc("native-custody-blobs", [PYTHON, "-I", "-B", str(HERE / "recover_saved.py"),
            "--mode", "git-input", "--git-kind", "hash", "--repo", str(self.repo), "--input", str(pathlist)])
        need(hashed.decode("ascii").splitlines() == [row["identity"]["git_blob"] for row in listing],
             "ALL_NATIVE_GIT_BLOB_IDENTITIES")
        index = self.private / "custody.index"; extra = {"GIT_INDEX_FILE": str(index)}
        self.git("empty-recovery-tree", ["read-tree", "--empty"], env_extra=extra)
        index_rows = self.private / "custody-index-input"
        write(index_rows, b"".join(b"100644 " + row["identity"]["git_blob"].encode("ascii") + b"\t"
              + row["path"].encode("ascii") + b"\0" for row in listing), LIMITS["metadata_file_bytes"])
        self.proc("native-custody-index", [PYTHON, "-I", "-B", str(HERE / "recover_saved.py"),
            "--mode", "git-input", "--git-kind", "index", "--repo", str(self.repo),
            "--input", str(index_rows), "--index", str(index)], seconds=300)
        _, tree_raw = self.git("native-custody-tree", ["write-tree"], env_extra=extra)
        tree = tree_raw.strip().decode("ascii")
        need(re.fullmatch("[0-9a-f]{40}", tree), "CUSTODY_TREE_SHA")
        _, flat = self.git("complete-custody-tree", ["ls-tree", "-r", "-z", "--full-tree", tree])
        expected = sorted(b"100644 blob " + row["identity"]["git_blob"].encode("ascii") + b"\t"
                          + row["path"].encode("ascii") for row in listing)
        need(flat.endswith(b"\0") and sorted(flat[:-1].split(b"\0")) == expected, "EXACT_COMPLETE_CUSTODY_TREE")
        root_path = self.private / "custody-root.raw"
        self.proc("custody-root-file", [PYTHON, "-I", "-B", str(HERE / "recover_saved.py"),
            "--mode", "git-input", "--git-kind", "tree", "--repo", str(self.repo),
            "--object", tree, "--out", str(root_path)], seconds=120)
        root_raw = read(root_path, LIMITS["metadata_file_bytes"])
        need(hashlib.sha1(b"tree " + str(len(root_raw)).encode("ascii") + b"\0" + root_raw).hexdigest() == tree,
             "CUSTODY_ROOT_OBJECT_HASH")
        message = self.private / "custody-message"
        write(message, ("Retain original ledger recovery DATA\n\n"
              "Saved artifact 18267793657; consumed original 18266275085 is not requested.\n"
              "Eight successful helper outputs; original wrapper failed; no mathematical candidate.\n").encode("ascii"))
        stamp = dt.datetime.now(dt.timezone.utc).isoformat()
        commit_env = {"GIT_AUTHOR_NAME": "P196 evidence custody", "GIT_AUTHOR_EMAIL": "custody@users.noreply.github.com",
                      "GIT_COMMITTER_NAME": "P196 evidence custody", "GIT_COMMITTER_EMAIL": "custody@users.noreply.github.com",
                      "GIT_AUTHOR_DATE": stamp, "GIT_COMMITTER_DATE": stamp}
        _, commit_raw = self.git("native-custody-commit",
            ["commit-tree", tree, "-p", base["commit"], "-F", str(message)], env_extra=commit_env)
        commit = commit_raw.strip().decode("ascii")
        _, actual_commit = self.git("custody-commit-object", ["cat-file", "commit", commit])
        verify_commit(actual_commit, commit, tree, base["commit"])
        write(self.out / "custody-commit.raw", actual_commit)
        write(self.out / "custody-root.raw", root_raw)
        write(self.out / "custody-ls-tree.bin", flat)
        revisions = self.private / "pack-revisions"
        write(revisions, (commit + "\n^" + base["commit"] + "\n").encode("ascii"))
        prefix = self.private / "measured-pack"
        self.proc("measure-custody-pack", [PYTHON, "-I", "-B", str(HERE / "recover_saved.py"),
            "--mode", "git-input", "--git-kind", "pack", "--repo", str(self.repo),
            "--input", str(revisions), "--out", str(prefix)])
        packs = sorted(self.private.glob("measured-pack-*.pack"))
        need(len(packs) == 1, "ONE_MEASURED_PACK")
        pack_pin = R.file_identity(packs[0], LIMITS["pack_bytes"], self.remaining)
        publication_fit(payload_bytes + catalog_pin["bytes"], pack_pin["bytes"])
        self.git("verify-custody-pack", ["verify-pack", str(packs[0].with_suffix(".idx"))], seconds=1200)
        _, absent = self.git("fresh-custody-ref", ["ls-remote", "--heads", REMOTE, ref], network=True)
        need(absent == b"", "CUSTODY_REF_ALREADY_EXISTS")
        _, advertised = self.git("published-base-reread",
            ["ls-remote", "--heads", REMOTE, base["ref"]], network=True)
        need(advertised == (base["commit"] + "\t" + base["ref"] + "\n").encode("ascii"),
             "PUBLICATION_BASE_CHANGED_BEFORE_PUSH")
        fresh_scope(a, dt.datetime.now(dt.timezone.utc))
        prepared = {"schema": SCHEMA + ".publication", "status": "ONE_PUSH_RESERVED", "push_attempts": 1,
            "commit": commit, "tree": tree, "parent": base["commit"], "ref": ref, "catalog": catalog_pin,
            "preflight_pack": pack_pin, "new_blob_payload_bytes": payload_bytes + catalog_pin["bytes"],
            "advertised_local_exclusion": base, "measured_actual_network_wire_bytes": None,
            "creation_only_expected_old": None, "original_producer_requests": 0,
            "main_updates": 0, "validation_ref_updates": 0, "candidate": None, "native_acceptance": None}
        write(self.out / "publication.prepared.json", encoded(prepared))
        CURRENT["custody"] = {"commit": commit, "tree": tree, "parent": base["commit"], "catalog": catalog_pin}
        CURRENT["publication"] = prepared; self.save()
        phase, _ = self.git("sole-recovery-custody-push",
            ["push", "--porcelain", "--force-with-lease=" + ref + ":", REMOTE, commit + ":" + ref],
            network=True, seconds=1200, require=False)
        live = None
        if phase["status"] == "PASS" and phase["exit_code"] == 0:
            _, live = self.git("exact-custody-readback", ["ls-remote", "--heads", REMOTE, ref], network=True)
        result = dict(prepared, **push_outcome(phase, commit, ref, live))
        result["push_phase"] = phase
        CURRENT["publication"] = result; self.save()
        write(self.out / "publication.json", encoded(result))
        print("P196_RECOVERY_CUSTODY " + encoded(result).decode("ascii").strip(), flush=True)
        need(result["status"] == "PUBLISHED_RECOVERY_CUSTODY", "PUSH_FAILED_OR_UNKNOWN_NO_RETRY")
        return result

def owned_cases(kind):
    from unittest import mock
    if kind == "relay":
        suite_module = module(HERE / "test_relay.py", "saved_literal_relay_cases")
        suite_module.M, suite_module.BASE = R, parsed(read(HERE / "relay-selection.json", 65536))
        case_class, expected = suite_module.RecoveryTests, 26
    else:
        need(kind == "saved", "FINITE_OWNED_SUITE")
        suite_module = module(HERE / "test_saved.py", "saved_custody_cases")
        suite_module.M = sys.modules[__name__]
        case_class, expected = suite_module.SavedCustodyTests, 14
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(case_class)
    tests = G.flatten_suite(suite)
    names = [case.id() for case in tests]
    need(len(tests) == expected and len(set(names)) == expected, "EXACT_OWNED_COLLECTION")
    with mock.patch.object(R.urllib.request, "build_opener", side_effect=AssertionError("REAL_NETWORK_FORBIDDEN")):
        result = unittest.TextTestRunner(verbosity=2).run(suite)
    complete = result.testsRun == expected and result.wasSuccessful() and not result.skipped and not result.expectedFailures
    receipt = {"schema": SCHEMA + ".owned-cases", "suite": kind, "cases": result.testsRun,
               "names": names, "failures": len(result.failures), "errors": len(result.errors),
               "skipped": len(result.skipped), "complete": bool(complete),
               "original_requests": 0, "native_commands": 0}
    print(encoded(receipt).decode("ascii").strip(), flush=True)
    return 0 if complete else 1

def install_limits():
    for kind, value in ((resource.RLIMIT_CORE, 0), (resource.RLIMIT_CPU, LIMITS["parent_cpu_seconds"]),
                        (resource.RLIMIT_AS, LIMITS["parent_memory_bytes"]),
                        (resource.RLIMIT_FSIZE, LIMITS["parent_file_bytes"]), (resource.RLIMIT_NOFILE, 256)):
        soft, hard = resource.getrlimit(kind)
        need(hard == resource.RLIM_INFINITY or hard >= value, "REQUIRED_PARENT_RESOURCE_LIMIT")
        resource.setrlimit(kind, (value, value))

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--mode", choices=("run", "cases", "git-input"), default="run")
    parser.add_argument("--suite", choices=("relay", "saved"))
    parser.add_argument("--controls")
    parser.add_argument("--git-kind", choices=("hash", "index", "check", "pack", "tree"))
    parser.add_argument("--object")
    parser.add_argument("--repo"); parser.add_argument("--input"); parser.add_argument("--index"); parser.add_argument("--out")
    args = parser.parse_args()
    if args.mode == "cases":
        return owned_cases(args.suite)
    if args.mode == "git-input":
        return git_input(args)
    runtime, out, result = None, None, 1
    try:
        raw = read(args.controls, LIMITS["root_control_bytes"])
        need(hashlib.sha256(raw).hexdigest() == os.environ.get("P196_CONTROLS_SHA256"), "WHOLE_ROOT_CONTROLS")
        control = parsed(raw)
        for name, expected in control.get("programs", {}).items():
            need(name in ("recover_saved.py", "test_saved.py") and pin(read(HERE / name, expected["bytes"])) == expected,
                 "CURRENT_PROGRAM_IDENTITY")
        need(set(control.get("programs", {})) == {"recover_saved.py", "test_saved.py"}, "COMPLETE_CURRENT_PROGRAMS")
        context = selection_scope(control, os.environ, parsed(read(os.environ["GITHUB_EVENT_PATH"], 1048576)),
                                  dt.datetime.now(dt.timezone.utc))
        root = Path(os.environ["RUNNER_TEMP"]).resolve(strict=True)
        need(str(HERE) == str(root / "p196-ledger-integration-wire"), "OWNED_WIRE_DIRECTORY")
        out, private = root / "p196-ledger-integration-evidence", root / "p196-ledger-integration-private"
        need(not out.exists() and not private.exists(), "FRESH_OWNED_RUN_DIRECTORIES")
        st = os.statvfs(root)
        need(st.f_bavail * st.f_frsize >= LIMITS["initial_free_disk_bytes"], "INITIAL_FREE_DISK")
        out.mkdir(mode=0o700); private.mkdir(mode=0o700)
        write(out / "Root-controls.json", raw, LIMITS["root_control_bytes"])
        token = os.environ.pop("GITHUB_TOKEN", "")
        need(isinstance(token, str) and 20 <= len(token) <= 4096 and token.isascii()
             and not any(ord(c) < 33 or ord(c) == 127 for c in token), "CURRENT_JOB_TOKEN")
        os.environ["GH_TOKEN"] = token
        install_limits()
        def expired(number, frame):
            raise G.Refusal("AGGREGATE_DEADLINE")
        signal.signal(signal.SIGALRM, expired)
        signal.setitimer(signal.ITIMER_REAL, LIMITS["aggregate_seconds"])
        runtime = Runtime(control, context, out, private, token)
        runtime.save(); runtime.cases(); runtime.prepare_publication()
        saved = runtime.download(); runtime.validate(saved); runtime.publish()
        CURRENT["status"] = "COMPLETE_RECOVERY_CUSTODY"; runtime.save()
        result = 0
    except BaseException as error:
        CURRENT["status"] = "FAILED"
        message = str(error)
        CURRENT["failure"] = {"type": type(error).__name__,
                              "code": message if isinstance(error, (G.Refusal, R.Stop, O.Stop))
                                      and re.fullmatch(r"[A-Za-z0-9_.:-]{1,160}", message)
                                      else "LOCAL_OR_PROCESS_FAILURE"}
        if runtime is not None:
            runtime.save()
        elif out is not None and out.is_dir():
            G.checkpoint(out / "execution.json", CURRENT, LIMITS["metadata_file_bytes"])
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        os.environ.pop("GH_TOKEN", None)
    summary = {"schema": SCHEMA + ".terminal", "status": CURRENT["status"],
               "execution": R.file_identity(out / "execution.json", LIMITS["metadata_file_bytes"], lambda: True)
                            if out is not None and (out / "execution.json").is_file() else None,
               "publication": CURRENT["publication"], "failure": CURRENT.get("failure"),
               "original_producer_requests": 0, "original_LOG_requests": 0, "producer_rerun": False,
               "candidate": None, "canonical_gate_acceptance": None, "native_acceptance": None}
    print("P196_SAVED_RECOVERY_RESULT " + encoded(summary).decode("ascii").strip(), flush=True)
    return result

if __name__ == "__main__":
    raise SystemExit(main())
