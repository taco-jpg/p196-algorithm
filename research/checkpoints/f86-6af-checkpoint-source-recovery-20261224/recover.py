#!/usr/bin/env python3
"""Restore exact historical Git inputs and recheck an unchanged source snapshot."""
from __future__ import annotations
import ast
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

REPO = Path.cwd().resolve()
OUT = Path(sys.argv[1]).resolve()
CONFIG_PATH = Path(sys.argv[2]).resolve()
CONFIG = json.loads(CONFIG_PATH.read_text())
if OUT == REPO or REPO in OUT.parents:
    raise SystemExit("Evidence must be outside the checkout")
OUT.mkdir(parents=True, exist_ok=True)
COMMANDS = []
RECEIPT = {
    "schema_version": 1,
    "status": "STARTED_NO_ACCEPTANCE",
    "source_commit": CONFIG["source_commit"],
    "source_tree": CONFIG["source_tree"],
    "config_sha256": hashlib.sha256(CONFIG_PATH.read_bytes()).hexdigest(),
    "helper_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    "run_id": os.environ.get("GITHUB_RUN_ID"),
    "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
    "activation_commit": os.environ.get("GITHUB_SHA"),
    "canonical_lean_verifier_invoked": False,
    "solver_or_native_query_invoked": False,
    "source_or_manifest_rewritten": False,
    "remote_ref_written": False,
    "cache_written": False,
}
ENV = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def save(name, data):
    path = OUT / name
    path.write_text(json.dumps(data, indent=2, sort_keys=True) + "\n")

def command(name, argv, *, required=True, timeout=300):
    started = time.monotonic()
    stdout = OUT / (name + ".stdout")
    stderr = OUT / (name + ".stderr")
    with stdout.open("wb") as out, stderr.open("wb") as err:
        try:
            result = subprocess.run(argv, cwd=REPO, env=ENV, stdout=out,
                                    stderr=err, timeout=timeout, check=False)
            code = result.returncode
            error = None
        except subprocess.TimeoutExpired:
            code = None
            error = "TIMEOUT"
    row = {
        "name": name, "argv": argv, "exit_code": code, "error": error,
        "wall_seconds": time.monotonic() - started,
        "stdout": {"path": stdout.name, "bytes": stdout.stat().st_size,
                   "sha256": sha(stdout.read_bytes())},
        "stderr": {"path": stderr.name, "bytes": stderr.stat().st_size,
                   "sha256": sha(stderr.read_bytes())},
    }
    COMMANDS.append(row)
    save("commands.json", COMMANDS)
    print(json.dumps({"command": name, "exit_code": code, "error": error}), flush=True)
    if code != 0 and required:
        print(stdout.read_text(errors="replace")[-12000:], flush=True)
        print(stderr.read_text(errors="replace")[-12000:], flush=True)
        raise RuntimeError("Required command failed: " + name)
    return row, stdout.read_bytes()

def git_value(*args):
    return subprocess.check_output(["git", *args], cwd=REPO, env=ENV).decode().strip()

def source_state():
    assert git_value("rev-parse", "HEAD") == CONFIG["source_commit"]
    assert git_value("rev-parse", "HEAD^{tree}") == CONFIG["source_tree"]
    assert not git_value("status", "--porcelain", "--untracked-files=all")
    pins = {}
    for name, expected in CONFIG["expected_source_pins"].items():
        raw = (REPO / name).read_bytes()
        actual = {"sha256": sha(raw), "bytes": len(raw)}
        assert actual == expected, (name, actual, expected)
        pins[name] = actual
    return {"head": CONFIG["source_commit"], "tree": CONFIG["source_tree"],
            "clean": True, "pins": pins}

def literal_bindings():
    names = {"HISTORICAL_TRANSPORT_BINDINGS", "HISTORICAL_CHECKPOINT_DOCUMENTS"}
    found = {}
    tree = ast.parse((REPO / "tools/audit_checkpoints.py").read_text())
    for node in tree.body:
        if isinstance(node, ast.Assign):
            for target in node.targets:
                if isinstance(target, ast.Name) and target.id in names:
                    assert target.id not in found
                    found[target.id] = ast.literal_eval(node.value)
    assert set(found) == names
    commits = {
        entry[field]
        for name, field in (("HISTORICAL_TRANSPORT_BINDINGS", "output_commit"),
                            ("HISTORICAL_CHECKPOINT_DOCUMENTS", "source_commit"))
        for entry in found[name].values()
    }
    assert sorted(commits) == CONFIG["required_historical_commits"]
    assert all(re.fullmatch(r"[0-9a-f]{40}", x) for x in commits)
    return found

def original_fetch_set():
    commits = {"4d4dd7f7a6b7310187c28fd19a79ecd81b584b27",
               "ac6c154bdc8d5c9a4dafc08ffba9e34579f28476"}
    for path in REPO.rglob("source_manifest.json"):
        manifest = json.loads(path.read_text())
        source = manifest.get("verified_source_commit") or manifest.get("source_commit")
        if source is None:
            continue
        assert isinstance(source, str) and re.fullmatch(r"[0-9a-f]{40}", source), str(path)
        commits.add(source)
    return sorted(commits)

def check_historical_objects(bindings):
    checks = []
    for manifest, binding in bindings["HISTORICAL_TRANSPORT_BINDINGS"].items():
        raw = (REPO / manifest).read_bytes()
        assert sha(raw) == binding["manifest_sha256"]
        assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == binding["manifest_git_blob_sha1"]
        value = json.loads(raw)
        rows = ([dict(row, path=path) for path, row in value["files"].items()]
                if isinstance(value.get("files"), dict) else value["entries"])
        for row in rows:
            if row["path"] in binding["retained_paths"]:
                continue
            checks.append({"manifest": manifest, "declared_path": row["path"],
                           "commit": binding["output_commit"], "path": row["path"],
                           "sha256": row["sha256"], "bytes": row["bytes"],
                           "git_blob_sha1": row["git_blob_sha1"]})
    for manifest, binding in bindings["HISTORICAL_CHECKPOINT_DOCUMENTS"].items():
        raw = (REPO / manifest).read_bytes()
        assert sha(raw) == binding["manifest_sha256"]
        assert hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest() == binding["manifest_git_blob_sha1"]
        value = json.loads(raw)
        for relative, row in binding["documents"].items():
            assert row["sha256"] == value["files"][relative]["sha256"]
            assert row["bytes"] == value["files"][relative]["bytes"]
            checks.append({"manifest": manifest, "declared_path": relative,
                           "commit": binding["source_commit"],
                           "path": (Path(manifest).parent / relative).as_posix(),
                           "sha256": row["sha256"], "bytes": row["bytes"],
                           "git_blob_sha1": row["git_blob_sha1"]})
    actual_keys = {(x["manifest"], x["declared_path"]) for x in checks}
    expected_keys = {(x["manifest"], x["declared_path"]) for x in CONFIG["original_failure"]["errors"]}
    assert len(checks) == 23 and actual_keys == expected_keys
    results = []
    for item in checks:
        ref = item["commit"] + ":" + item["path"]
        raw = subprocess.check_output(["git", "show", ref], cwd=REPO, env=ENV)
        blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        assert (sha(raw), len(raw), blob) == (item["sha256"], item["bytes"], item["git_blob_sha1"]), ref
        assert git_value("rev-parse", ref) == blob
        results.append({**item, "status": "EXACT_HISTORICAL_BYTES_VERIFIED"})
    save("historical_object_checks.json", results)
    return results

try:
    RECEIPT["initial_source_state"] = source_state()
    bindings = literal_bindings()
    save("auditor_literal_bindings.json", bindings)
    original_sources = original_fetch_set()
    RECEIPT["original_fetch_sources"] = original_sources
    for index, commit in enumerate(original_sources):
        command("original_fetch_%02d" % index,
                ["git", "fetch", "--no-tags", "--depth=1", "origin", commit], timeout=180)
    availability = []
    for index, commit in enumerate(CONFIG["required_historical_commits"]):
        row, _ = command("before_presence_%02d" % index,
                         ["git", "cat-file", "-e", commit + "^{commit}"], required=False)
        availability.append({"commit": commit, "present_before_restoration": row["exit_code"] == 0})
    RECEIPT["historical_presence_before"] = availability
    assert all(not x["present_before_restoration"] for x in availability)
    before, raw = command("before_checkpoints",
                          [sys.executable, "-B", "tools/audit_checkpoints.py", "--check"], required=False)
    before_text = raw.decode()
    failures = []
    for line in before_text.splitlines():
        match = re.fullmatch(r"(.*?): (missing|digest-mismatch|size-mismatch): (.+)", line)
        if match:
            failures.append({"manifest": match[1], "status": match[2], "declared_path": match[3]})
    key = lambda row: (row["manifest"], row["status"], row["declared_path"])
    assert before["exit_code"] == 1
    assert sorted(failures, key=key) == sorted(CONFIG["original_failure"]["errors"], key=key)
    assert re.search(r"failures: 23\b", before_text)
    RECEIPT["initial_23_errors_reproduced"] = True
    RECEIPT["initial_failures"] = failures
    fetched = []
    for index, commit in enumerate(CONFIG["required_historical_commits"]):
        command("restore_history_%02d" % index,
                ["git", "fetch", "--no-tags", "--depth=1", "origin", commit], timeout=180)
        assert git_value("rev-parse", commit + "^{commit}") == commit
        fetched.append({"commit": commit, "tree": git_value("rev-parse", commit + "^{tree}")})
    RECEIPT["restored_historical_commits"] = fetched
    RECEIPT["historical_object_checks"] = check_historical_objects(bindings)
    checks = [
        ("regression_tests", [sys.executable, "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"]),
        ("catalog", [sys.executable, "-B", "tools/research_catalog.py", "--check"]),
        ("references", [sys.executable, "-B", "tools/check_references.py", "--check"]),
        ("checkpoints", [sys.executable, "-B", "tools/audit_checkpoints.py", "--check"]),
        ("preservation", [sys.executable, "-B", "tools/audit_preservation.py", "--check"]),
    ]
    for name, argv in checks:
        command("after_" + name, argv, timeout=600)
    RECEIPT["final_source_state"] = source_state()
    RECEIPT["status"] = "PASS_EXACT_HISTORY_RESTORATION_AND_UNCHANGED_MAINTENANCE"
except BaseException as exc:
    RECEIPT["status"] = "FAILED_OR_INCOMPLETE"
    RECEIPT["error_type"] = type(exc).__name__
    RECEIPT["error"] = str(exc)
    raise
finally:
    RECEIPT["commands"] = COMMANDS
    save("receipt.json", RECEIPT)
    members = []
    for path in sorted(OUT.rglob("*")):
        if path.is_file() and path.name != "FILE_MANIFEST.json":
            raw = path.read_bytes()
            members.append({"path": path.relative_to(OUT).as_posix(), "bytes": len(raw),
                            "sha256": sha(raw), "mode": path.stat().st_mode & 0o7777})
    save("FILE_MANIFEST.json", {"schema_version": 1, "files": members})
    print("EXACT_MAINTENANCE_RECEIPT " + json.dumps(RECEIPT, sort_keys=True), flush=True)
