#!/usr/bin/env python3
"""Run current repository metadata checks without invoking Lean or modifying proof bytes."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[3]
HERE = Path(__file__).resolve().parent
HEX40 = re.compile(r"[0-9a-f]{40}")
HEX64 = re.compile(r"[0-9a-f]{64}")
REPORT = "reports/research/W20Accepted50MainReconciliation/maintenance.json"
AUDIT_OUTPUTS = {"docs/audit/checkpoint_audit.json", "docs/audit/frozen_source_map.tsv"}
EVIDENCE = None


def need(value, message):
    if not value:
        raise RuntimeError(message)


def digest(data):
    return hashlib.sha256(data).hexdigest()


def blob_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def safe_rel(name):
    need(isinstance(name, str), "path must be text")
    rel = PurePosixPath(name)
    need(name and not rel.is_absolute() and ".." not in rel.parts and str(rel) == name,
         "unsafe relative path: " + repr(name))
    p = ROOT.joinpath(*rel.parts)
    for ancestor in [p, *p.parents]:
        if ancestor == ROOT:
            break
        need(not ancestor.is_symlink(), "symlink in source path: " + name)
    need(p.resolve().is_relative_to(ROOT), "source path escapes checkout")
    return p


def raw_file(name):
    p = safe_rel(name)
    need(p.is_file(), "missing regular file: " + name)
    return p.read_bytes()


def check_pin(name, pin):
    data = raw_file(name)
    if "git_blob" in pin:
        need(blob_id(data) == pin["git_blob"], "Git blob mismatch: " + name)
    if "sha256" in pin:
        need(digest(data) == pin["sha256"], "SHA256 mismatch: " + name)
    if "bytes" in pin:
        need(len(data) == pin["bytes"], "byte count mismatch: " + name)
    return data


def git(*args):
    return subprocess.run(["git", *args], cwd=ROOT, check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE).stdout


def read_json(name, pin=None):
    data = check_pin(name, pin) if pin else raw_file(name)
    return json.loads(data)


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n", encoding="utf-8")


def tracked_tree(ref):
    records = {}
    for entry in git("ls-tree", "-r", "-z", ref).split(b"\0"):
        if not entry:
            continue
        header, name = entry.split(b"\t", 1)
        mode, kind, sha = header.decode().split()
        records[name.decode()] = {"mode": mode, "type": kind, "sha": sha}
    return records


def settings():
    global EVIDENCE
    cfg_data = (HERE / "INPUTS.json").read_bytes()
    need(digest(cfg_data) == os.environ.get("INPUTS_SHA256"), "INPUTS hash mismatch")
    cfg = json.loads(cfg_data)
    need(cfg["ready"] is True and cfg["mode"] == "metadata-only", "inert or wrong mode")
    need(cfg["repository"] == os.environ.get("GITHUB_REPOSITORY"), "repository mismatch")
    need(cfg["branch"] == os.environ.get("GITHUB_REF_NAME"), "branch mismatch")
    source = os.environ.get("GITHUB_SHA", "")
    need(HEX40.fullmatch(source), "invalid source commit")
    need(git("rev-parse", "HEAD").decode().strip() == source, "HEAD/GITHUB_SHA mismatch")
    need(os.environ.get("GITHUB_RUN_ID", "").isdigit(), "missing actual run ID")
    need(os.environ.get("GITHUB_RUN_ATTEMPT", "").isdigit(), "missing actual attempt")
    temporary = Path(os.environ["RUNNER_TEMP"]).resolve()
    need(temporary.is_absolute() and not temporary.is_relative_to(ROOT),
         "RUNNER_TEMP must be outside checkout")
    EVIDENCE = temporary / "p196-accepted50-main-maintenance"
    EVIDENCE.mkdir(parents=True, exist_ok=True)
    for name, pin in cfg["support_files"].items():
        check_pin(name, pin)
    inv = read_json(cfg["inventory_path"], cfg["inventory"])
    need(inv["base"]["commit"] == cfg["base_commit"], "inventory/base mismatch")
    need(inv["repository"] == cfg["repository"], "inventory/repository mismatch")
    need(len(inv["entries"]) == 825, "payload count changed")
    need(len(inv["source_files"]) == 50 and len(inv["registry_files"]) == 19,
         "selected source/registry counts changed")
    return cfg, inv, source


def fetch_history(cfg):
    commits = set(cfg["historical_commits"])
    for path in ROOT.rglob("source_manifest.json"):
        if ".git" in path.relative_to(ROOT).parts:
            continue
        obj = json.loads(path.read_text(encoding="utf-8"))
        source = obj.get("verified_source_commit") or obj.get("source_commit")
        if source is not None:
            need(isinstance(source, str) and HEX40.fullmatch(source),
                 "invalid pinned source in " + str(path))
            commits.add(source)
    need(all(HEX40.fullmatch(x) for x in commits), "invalid historical commit")
    observations = []
    for number, source in enumerate(sorted(commits)):
        started = time.monotonic()
        proc = subprocess.run(["git", "fetch", "--no-tags", "--depth=1", "origin", source],
                              cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                              timeout=180)
        (EVIDENCE / ("fetch-%03d.stdout" % number)).write_bytes(proc.stdout)
        (EVIDENCE / ("fetch-%03d.stderr" % number)).write_bytes(proc.stderr)
        observations.append({"source_commit": source, "returncode": proc.returncode,
                             "seconds": time.monotonic() - started})
        write_json(EVIDENCE / "historical-fetches.json", observations)
        need(proc.returncode == 0, "historical fetch failed: " + source)


def source_guard(cfg, inv, source):
    tree = tracked_tree("HEAD")
    expected = {}
    for entry in inv["entries"]:
        name = entry["path"]
        need(name not in expected, "duplicate inventory path")
        expected[name] = entry["sha"]
        need(tree.get(name) == {"mode": entry.get("mode", "100644"),
                               "type": "blob", "sha": entry["sha"]},
             "staged payload mismatch: " + name)
        check_pin(name, {"git_blob": entry["sha"]})
    for name, pin in inv["source_files"].items():
        check_pin(name, pin)
    for name, pin in inv["registry_files"].items():
        check_pin(name, pin)
    closure = inv["import_closure_comparison"]
    need(len(closure) == 87, "accepted import closure changed")
    for item in closure:
        check_pin(item["path"], {"git_blob": item["accepted"]})
    for name, pin in cfg["protected_files"].items():
        check_pin(name, pin)
        need(git("rev-parse", cfg["base_commit"] + ":" + name).decode().strip() == pin["git_blob"],
             "protected base pin mismatch: " + name)
    allowed = set(expected) | set(cfg["own_source_paths"])
    delta = git("diff", "--no-renames", "--name-status", cfg["base_commit"], "HEAD").decode()
    observed = set()
    for line in delta.splitlines():
        status, name = line.split("\t")
        need(status == "A" and name in allowed, "unexpected base delta: " + line)
        observed.add(name)
    need(observed == allowed, "base delta is incomplete")
    verification = read_json(cfg["original_report"] + "/verification.json",
                             cfg["raw_receipts"]["verification.json"])
    need(verification["source_commit"] == cfg["original_source_commit"], "original source changed")
    need(verification["status"] == "passed" and verification["errors"] == [],
         "original mathematical receipt is not passed")
    kr = verification["phases"]["kernel_replay"]
    need((kr["module_count"], kr["accepted_unchanged_count"], kr["requested_replay_count"])
         == (50, 40, 10), "original replay counts changed")
    need(verification["phases"]["axioms"]["endpoint_entries_checked"] == 133,
         "original endpoint count changed")
    for name, pin in inv["source_files"].items():
        module = name.removeprefix("lean/").removesuffix(".lean").replace("/", ".")
        need(verification["source_modules_sha256"][module] == pin["sha256"],
             "selected source is not bound to original verification")
    for name, pin in cfg["raw_receipts"].items():
        check_pin(cfg["original_report"] + "/" + name, pin)
    recovery = read_json(cfg["recovery_receipt_path"], cfg["recovery_receipt"])
    need(recovery["schema"] == "w20-original-math-publication-recovery-v1"
         and recovery["status"] == "maintenance-passed-original-math-preserved",
         "wrong recovery receipt")
    need(recovery["source_commit"] == cfg["recovery_source_commit"]
         and recovery["run_id"] == cfg["recovery_run_id"], "recovery identity changed")
    need(recovery["original_run"]["source_commit"] == cfg["original_source_commit"]
         and recovery["original_run"]["conclusion"] == "failure"
         and recovery["original_run"]["mathematical_stages"] == "success",
         "original failure/success distinction changed")
    need(recovery["source_registry_unchanged"] is True
         and recovery["new_lean_invocations"] == [], "recovery scope changed")
    need(recovery["raw_receipts"] == cfg["raw_receipts"]
         and recovery["accepted_module_keys"] == kr["accepted_module_keys"],
         "original key/receipt preservation mismatch")
    need(len(kr["accepted_module_keys"]) == 50, "accepted key count changed")
    return {"payload_files": len(expected), "selected_sources": 50, "projects": 19,
            "endpoint_audits": 133, "import_closure_sources": 87,
            "current_source_commit": source, "base_commit": cfg["base_commit"],
            "accepted_module_keys_sha256": digest(json.dumps(kr["accepted_module_keys"],
                sort_keys=True, separators=(",", ":")).encode()),
            "new_lean_invocations": [], "original_whole_run_conclusion": "failure",
            "separate_recovery_run_id": cfg["recovery_run_id"],
            "source_and_registry_bytes_preserved": True}


def outputs():
    spec = importlib.util.spec_from_file_location("current_research_catalog",
                                                 ROOT / "tools/research_catalog.py")
    sys.path.insert(0, str(ROOT / "tools"))
    module = importlib.util.module_from_spec(spec)
    sys.modules[spec.name] = module
    spec.loader.exec_module(module)
    result = {str(p) for p in module.OUTPUTS}
    need(result and all(not Path(p).is_absolute() for p in result), "invalid current OUTPUTS")
    return result | AUDIT_OUTPUTS | {REPORT}


def worktree_guard(allowed):
    paths = set()
    for record in git("status", "--porcelain=v1", "-z", "--untracked-files=all").split(b"\0"):
        if not record:
            continue
        state = record[:2].decode()
        name = record[3:].decode()
        need("R" not in state and "C" not in state and "D" not in state,
             "unexpected removal/rename: " + name)
        need(name in allowed, "unexpected working-tree change: " + name)
        paths.add(name)
    return sorted(paths)


def command(argv, index):
    need(isinstance(argv, list) and all(isinstance(x, str) for x in argv), "bad command")
    started = time.monotonic()
    stdout = EVIDENCE / ("%02d.stdout.log" % index)
    stderr = EVIDENCE / ("%02d.stderr.log" % index)
    with stdout.open("wb") as out, stderr.open("wb") as err:
        try:
            proc = subprocess.run(argv, cwd=ROOT, stdout=out, stderr=err, timeout=600)
            result = proc.returncode
        except subprocess.TimeoutExpired:
            result = 124
    record = {"argv": argv, "returncode": result, "seconds": time.monotonic() - started,
              "stdout": stdout.name, "stderr": stderr.name,
              "stdout_sha256": digest(stdout.read_bytes()), "stderr_sha256": digest(stderr.read_bytes())}
    print(json.dumps(record), flush=True)
    for path in [stdout, stderr]:
        tail = path.read_text(encoding="utf-8", errors="replace")[-12000:]
        if tail:
            print(tail, flush=True)
    return record


def prepare():
    cfg, inv, source = settings()
    need(git("status", "--porcelain=v1", "--untracked-files=all").strip() == b"",
         "checkout is not clean")
    fetch_history(cfg)
    observations = source_guard(cfg, inv, source)
    observations.update({"schema": "w20-current-main-metadata-preparation-v1",
                         "inputs_sha256": os.environ["INPUTS_SHA256"]})
    write_json(EVIDENCE / "preparation.json", observations)


def maintain():
    cfg, inv, source = settings()
    preparation = json.loads((EVIDENCE / "preparation.json").read_text())
    need(preparation["current_source_commit"] == source
         and preparation["inputs_sha256"] == os.environ["INPUTS_SHA256"], "stale preparation")
    source_guard(cfg, inv, source)
    allowed = outputs()
    need(worktree_guard(allowed) == [], "maintenance did not begin cleanly")
    results = []
    final_results = []
    try:
        for argv in cfg["maintenance_commands"]:
            record = command(argv, len(results) + 1)
            results.append(record)
            write_json(EVIDENCE / "maintenance-results.json", results)
            need(record["returncode"] == 0, "maintenance command failed")
        receipt = {
            "schema": "w20-current-main-metadata-reconciliation-v1",
            "status": "maintenance-passed-historical-mathematics-preserved",
            "source_commit": source, "base_commit": cfg["base_commit"],
            "run_id": int(os.environ["GITHUB_RUN_ID"]),
            "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
            "workflow": cfg["workflow"], "branch": cfg["branch"],
            "inputs_sha256": os.environ["INPUTS_SHA256"],
            "inventory": cfg["inventory"],
            "historical_mathematical_acceptance": inv["mathematical_acceptance"],
            "separate_successful_recovery": inv["publication_recovery"],
            "selected_source_count": 50, "selected_project_count": 19, "historical_endpoint_audits": 133,
            "source_registry_unchanged": True, "current_tools_unchanged": True,
            "current_canonical_verification_executed": False,
            "new_lean_invocations": [], "cache_or_ledger_writes": [],
            "maintenance_commands": cfg["maintenance_commands"], "maintenance_results": results,
            "final_checks_required_before_publish": cfg["final_commands"],
            "publication_run_must_finish_successfully": True,
            "excluded_packets_remain_excluded": True,
        }
        write_json(safe_rel(REPORT), receipt)
        for argv in cfg["final_commands"]:
            record = command(argv, len(results) + len(final_results) + 1)
            final_results.append(record)
            write_json(EVIDENCE / "final-check-results.json", final_results)
            need(record["returncode"] == 0, "post-receipt check failed")
        source_guard(cfg, inv, source)
        changed = worktree_guard(allowed)
        members = {}
        for name in changed:
            data = raw_file(name)
            dest = EVIDENCE / "reviewed-changes" / name
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(data)
            members[name] = {"bytes": len(data), "sha256": digest(data), "git_blob": blob_id(data)}
        complete = {"schema": "w20-current-main-metadata-completion-v1", "status": "passed",
                    "source_commit": source, "inputs_sha256": os.environ["INPUTS_SHA256"],
                    "maintenance_results": results, "final_check_results": final_results,
                    "changed_files": members, "new_lean_invocations": []}
        write_json(EVIDENCE / "completion.json", complete)
    except BaseException as exc:
        write_json(EVIDENCE / "failure.json", {"source_commit": source, "error": str(exc),
                   "maintenance_results": results, "final_check_results": final_results,
                   "new_lean_invocations": []})
        raise


def publish():
    cfg, inv, source = settings()
    complete = json.loads((EVIDENCE / "completion.json").read_text())
    need(complete["status"] == "passed" and complete["source_commit"] == source
         and complete["inputs_sha256"] == os.environ["INPUTS_SHA256"], "no successful maintenance")
    source_guard(cfg, inv, source)
    paths = worktree_guard(outputs())
    need(set(paths) == set(complete["changed_files"]), "changed-file set changed after checks")
    for name, pin in complete["changed_files"].items():
        check_pin(name, pin)
    remote = git("ls-remote", "origin", "refs/heads/" + cfg["branch"]).decode().split()
    need(len(remote) == 2 and remote[0] == source, "temporary branch advanced; refusing publication")
    need(paths, "no metadata/report files to publish")
    git("config", "user.name", "github-actions[bot]")
    git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    git("add", "--", *paths)
    staged = set(git("diff", "--cached", "--name-only", "-z").decode().split("\0")) - {""}
    need(staged == set(paths), "staged files differ from reviewed metadata")
    git("commit", "-m", "[skip ci] Reconcile accepted W20 evidence with current main metadata")
    child = git("rev-parse", "HEAD").decode().strip()
    need(git("show", "-s", "--format=%P", child).decode().strip() == source,
         "publication commit must be a direct child")
    git("push", "origin", "HEAD:refs/heads/" + cfg["branch"])
    write_json(EVIDENCE / "publication.json", {"source_commit": source, "receipt_commit": child,
                "branch": cfg["branch"], "new_lean_invocations": [], "force_push": False})


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=["prepare", "maintain", "publish"])
    args = parser.parse_args()
    {"prepare": prepare, "maintain": maintain, "publish": publish}[args.mode]()


if __name__ == "__main__":
    main()
