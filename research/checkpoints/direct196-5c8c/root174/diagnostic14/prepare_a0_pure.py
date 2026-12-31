#!/usr/bin/env python3
"""Materialize exact a0 text inputs outside checkout and run the original nine pure tests."""
import argparse
import json
import os
from pathlib import Path
import re
import stat
import subprocess
import sys
import time
from native_common import require, identity, unique_json, atomic_json, safe_member
from guard import load_activation

INPUT_PIN = {"bytes":10299,"sha256":"2b598f1574d0dc67006df7ef3b49b516e4602dcd66ce2829f6b530a7db2eeb8e","git_blob":"518600ab2848adb37a9b74843af52afbdfb87783"}
SOURCE_COMMIT = "eadf4c258aa93e8424d0f3a04b1db9ff8dbdf152"
SOURCE_TREE = "ff779f5456165a24f2607b7c99fc6ed2ab6389f4"
PACKET_TREE = "2053a56e85d957783bd5414b32eb0fe3728a6715"
SOURCE_PREFIX = "research/checkpoints/direct196-5c8c/root172/a0ReceiverPacket"
MANIFEST_PIN = {"bytes":7306,"sha256":"71b058662fdb579b3d75e0dfc8601419b23eea46322e233bf9cbbb4b33679ec6","git_blob":"32e5fe91eaa259edf169c6c6b7dd7469aa8bfdce"}
TOTAL_BYTES = 3270655
MAX_FILE_BYTES = 2 * 1024**2
MAX_LOG_BYTES = 2 * 1024**2
HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")

def regular(path, bound):
    path = Path(path)
    require(not path.is_symlink() and path.resolve() == path, "Aliased pure-preparation input")
    info = path.stat()
    require(stat.S_ISREG(info.st_mode) and not info.st_mode & 0o111
            and info.st_size <= bound, "Unexpected pure-preparation file mode or size")
    with path.open("rb") as stream:
        raw = stream.read(bound + 1)
    require(len(raw) == info.st_size and len(raw) <= bound, "Pure-preparation file changed")
    return raw

def write_new(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    require(path.resolve() == path and not path.is_symlink(), "Aliased pure-preparation output")
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    path.chmod(0o644)
    require(regular(path, max(MAX_FILE_BYTES, MAX_LOG_BYTES)) == raw,
            "Pure-preparation whole write/readback differs")

def inputs():
    raw = regular(Path(__file__).resolve().with_name("a0_pure_inputs.json"), 64 * 1024)
    require(identity(raw) == INPUT_PIN, "Exact a0 inventory changed")
    value = unique_json(raw)
    require(value["schema"] == "p196.a0.exact-pure-test-source-inputs.v1"
            and value["source_commit"] == SOURCE_COMMIT
            and value["source_packet_tree"] == PACKET_TREE
            and value["source_prefix"] == SOURCE_PREFIX
            and value["manifest_pin"] == MANIFEST_PIN,
            "Original a0 inventory authority differs")
    require(value["provider_count"] == 124 and value["target_count"] == 1
            and value["input_count"] == 24 and value["total_bytes"] == TOTAL_BYTES
            and value["status"] == "UNACTIVATED_PURE_SOURCE_PREPARATION_ONLY"
            and all(value[k] == 0 for k in
                    ("native_actions", "provider_downloads", "provider_builds", "provider_replays")),
            "a0 preparation scope differs")
    entries = value["entries"]
    require(len(entries) == 24 and len({x["name"] for x in entries}) == 24,
            "Exact24 a0 inputs required")
    total = 0
    for row in entries:
        name = safe_member(row["name"]).as_posix()
        stored = safe_member(row["stored_path"]).as_posix()
        archived = name + ".txt" if name in (
            "MANIFEST.json", "CLOSED_ACCEPTED_OBJECT_MANIFEST.json") else name
        require(stored == SOURCE_PREFIX + "/" + archived and row["mode"] == "100644",
                "Original a0 archival materialization mapping differs")
        pin = row["pin"]
        require(set(pin) == {"bytes", "sha256", "git_blob"}
                and type(pin["bytes"]) is int and 0 <= pin["bytes"] <= MAX_FILE_BYTES
                and HEX40.fullmatch(pin["git_blob"]) and HEX64.fullmatch(pin["sha256"]),
                "Invalid exact text input pin")
        total += pin["bytes"]
    require(total == TOTAL_BYTES, "Original a0 input byte total differs")
    return entries

def run(root, out):
    root, out = Path(root).resolve(strict=True), Path(out).resolve()
    expected = Path(os.environ["RUNNER_TEMP"]).resolve() / "terminal-three-maintenance" / "a0-pure-preparation"
    require(out == expected and not out.is_relative_to(root)
            and not root.is_relative_to(out), "a0 inputs must remain outside the audited checkout")
    require(out.parent.is_dir() and out.parent.resolve() == out.parent,
            "Original maintenance evidence directory required")
    require(not out.exists() and not out.is_symlink(), "Never replace an earlier a0 preparation")
    out.mkdir()
    started = time.monotonic_ns()
    report = {"schema": "p196.terminal.a0-pure-preparation-caller.v1", "status": "RUNNING",
              "commit": os.environ["GITHUB_SHA"], "run_id": os.environ["GITHUB_RUN_ID"],
              "source_commit": SOURCE_COMMIT, "source_tree": SOURCE_TREE,
              "source_packet_tree": PACKET_TREE, "inventory": INPUT_PIN,
              "original_manifest": MANIFEST_PIN, "inputs": [],
              "requested_text_blob_fetches": 0, "native_actions": 0,
              "provider_downloads": 0, "provider_builds": 0, "provider_replays": 0,
              "ref_mutations": 0, "test_status": "NOT_RUN", "returncode": None}
    process_log = out / "PREPARE_RECEIVER.log"
    def save():
        atomic_json(out / "RESULT.json", report)
    save()
    try:
        activation, binding = load_activation(root, out.parent / "control")
        require(activation["mode"] == "maintenance_only"
                and activation.get("diagnostic_only") is True,
                "Only diagnostic pure preparation is authorized")
        require(activation["parents"][-1] == SOURCE_COMMIT,
                "Exact original a0 source commit must be a reviewed parent")
        report["activation_manifest"] = binding["manifest"]
        entries = inputs()
        sys.path.insert(0, str(root / "tools"))
        import git_evidence_reuse as evidence
        import prepare_git_evidence_refs as preparation
        require(preparation.check_object(root, SOURCE_COMMIT + "^{commit}"),
                "Original a0 source parent is unavailable")
        require(evidence.git(root, "rev-parse", SOURCE_COMMIT + "^{tree}").decode().strip()
                == SOURCE_TREE, "Original a0 source commit tree differs")
        observed_tree = evidence.git(root, "ls-tree", "-z", SOURCE_COMMIT, "--", SOURCE_PREFIX)
        require(observed_tree == ("040000 tree " + PACKET_TREE + "\t" + SOURCE_PREFIX + "\0").encode(),
                "Original a0 packet subtree differs")
        for row in entries:
            require(evidence.lookup(root, SOURCE_COMMIT, row["stored_path"])
                    == (row["mode"], row["pin"]["git_blob"]),
                    "Original a0 path/mode/blob differs: " + row["name"])
        missing = sorted({row["pin"]["git_blob"] for row in entries
                          if not preparation.check_object(root, row["pin"]["git_blob"])})
        require(len(missing) <= 24, "Text input acquisition bound differs")
        if missing:
            report["requested_text_blob_fetches"] = len(missing)
            report["requested_text_blob_fetch_batches"] = 1
            save()
            preparation.fetch(root, "origin", *missing)
        packet = out / "packet"
        packet.mkdir()
        for row in entries:
            blob = row["pin"]["git_blob"]
            require(preparation.check_object(root, blob), "Pinned a0 text blob unavailable")
            require(int(evidence.git(root, "cat-file", "-s", blob)) == row["pin"]["bytes"],
                    "Original a0 text blob size differs")
            raw = evidence.git(root, "cat-file", "blob", blob)
            require(identity(raw) == row["pin"], "Original a0 whole text bytes differ")
            raw.decode("utf-8", errors="strict")
            write_new(packet / row["name"], raw)
            report["inputs"].append({"name": row["name"], "stored_path": row["stored_path"],
                                     "mode": row["mode"], "pin": row["pin"]})
        manifest = unique_json(regular(packet / "MANIFEST.json", 64 * 1024))
        require(identity(regular(packet / "MANIFEST.json", 64 * 1024)) == MANIFEST_PIN,
                "Original unactivated manifest changed")
        require(manifest["files"] == [
            {"name": row["name"], "mode": row["mode"], "pin": row["pin"]}
            for row in entries if row["name"] != "MANIFEST.json"],
            "All23 original manifest rows must remain literal")
        config = unique_json(regular(packet / "CONFIG.unactivated.json", 64 * 1024))
        require(config["enabled"] is False and config["task"] is None
                and config["current_control_review_pin"] is None,
                "Pure preparation cannot enable native or infer a current native lease")
        command = [sys.executable, "-B", str(packet / "prepare_receiver.py"),
                   "--packet", str(packet), "--manifest-sha256", MANIFEST_PIN["sha256"],
                   "--stage-root", str(out / "stage")]
        report["command"] = command
        report["test_status"] = "ORIGINAL_PREPARATION_STARTED_TEST_OUTCOME_PENDING"
        save()
        env = {k: os.environ[k] for k in
               ("PATH", "LANG", "LC_ALL", "HOME", "TMPDIR", "SYSTEMROOT") if k in os.environ}
        env["PYTHONDONTWRITEBYTECODE"] = "1"
        with process_log.open("xb") as stream:
            try:
                result = subprocess.run(command, cwd=packet, env=env, stdout=stream,
                                        stderr=subprocess.STDOUT, timeout=180, check=False)
                report["returncode"] = result.returncode
            except subprocess.TimeoutExpired:
                report["timed_out"] = True
                raise
        preparation_log = regular(process_log, MAX_LOG_BYTES)
        report["original_prepare_process_log"] = identity(preparation_log)
        source_report = out / "stage/evidence/PREPARATION.json"
        source_tests = out / "stage/evidence/PREPARATION_TESTS.log"
        require(source_report.is_file() and source_tests.is_file(),
                "Original producer did not retain a complete pure-test result")
        result_raw = regular(source_report, 128 * 1024)
        tests_raw = regular(source_tests, MAX_LOG_BYTES)
        value = unique_json(result_raw)
        report["original_producer_status"] = value.get("status")
        report["original_test_exit_code"] = value.get("test_exit_code")
        report["original_preparation_result"] = identity(result_raw)
        report["original_nine_test_log"] = identity(tests_raw)
        print("A0_ORIGINAL_NINE_TESTS_BEGIN", flush=True)
        sys.stdout.flush()
        sys.stdout.buffer.write(tests_raw)
        sys.stdout.buffer.flush()
        print("A0_ORIGINAL_NINE_TESTS_END", flush=True)
        require(report["returncode"] == 0
                and value["schema"] == "p196.a0.receiver.pure-preparation.v1"
                and value["status"] == "PASS_PURE_PREPARATION_UNACTIVATED"
                and value["manifest_sha256"] == MANIFEST_PIN["sha256"]
                and value["test_exit_code"] == 0
                and value["test_output_pin"] == identity(tests_raw)
                and value["inputs"] == [
                    {"name": row["name"], "pin": row["pin"]}
                    for row in entries if row["name"] != "MANIFEST.json"]
                and all(value[k] == 0 for k in
                        ("native_actions", "provider_downloads", "provider_builds", "provider_replays")),
                "Original pure preparation did not pass with the exact unactivated scope")
        require(re.findall(rb"(?m)^Ran ([0-9]+) tests in [^\r\n]+\r?$", tests_raw) == [b"9"]
                and re.findall(rb"(?m)^OK\r?$", tests_raw) == [b"OK"],
                "The original nine tests must all execute successfully without skips")
        for row in entries:
            require(identity(regular(packet / row["name"], MAX_FILE_BYTES)) == row["pin"],
                    "An original a0 input changed during pure preparation")
        require(unique_json(regular(out / "stage/evidence/control/ACTIVATION.json", 64 * 1024))
                == config, "Original staged configuration must remain exactly unactivated")
        report["test_status"] = "PASS_ORIGINAL_NINE_TESTS"
        report["status"] = "PASS_PURE_PREPARATION_NATIVE_DISABLED"
    except BaseException as error:
        report["status"] = "FAILED_PURE_PREPARATION"
        report["failure_type"] = type(error).__name__
        report["failure"] = str(error)
    finally:
        if process_log.is_file():
            try:
                raw = regular(process_log, MAX_LOG_BYTES)
                report["original_prepare_process_log"] = identity(raw)
                if report["status"] != "PASS_PURE_PREPARATION_NATIVE_DISABLED":
                    print("A0_ORIGINAL_PREPARATION_FAILURE_BEGIN", flush=True)
                    sys.stdout.flush()
                    sys.stdout.buffer.write(raw)
                    sys.stdout.buffer.flush()
                    print("A0_ORIGINAL_PREPARATION_FAILURE_END", flush=True)
            except BaseException as error:
                report["process_log_capture_failure"] = {
                    "type": type(error).__name__, "message": str(error)}
        report["elapsed_ns"] = time.monotonic_ns() - started
        save()
        print("A0_PURE_PREPARATION_RESULT " + json.dumps(report, sort_keys=True), flush=True)
    return 0 if report["status"] == "PASS_PURE_PREPARATION_NATIVE_DISABLED" else 1

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--checkout", required=True)
    parser.add_argument("--evidence", required=True)
    args = parser.parse_args()
    return run(args.checkout, args.evidence)

if __name__ == "__main__":
    raise SystemExit(main())
