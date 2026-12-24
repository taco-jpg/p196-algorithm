#!/usr/bin/env python3
"""Read-only scope check for a canonical gate above an already accepted source baseline."""
import argparse, hashlib, json, subprocess
from pathlib import Path

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def git(root, *args):
    return subprocess.run(["git", "-C", str(root), *args], capture_output=True, check=True).stdout

def blob(root, commit, path):
    return git(root, "show", commit + ":" + path)

def main():
    need(__debug__, "Python optimization is forbidden")
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    root = args.root.resolve()
    raw = args.manifest.read_bytes()
    plan = json.loads(raw)
    baseline = plan["accepted_source_baseline"]
    commit = baseline["commit"]
    need(git(root, "rev-parse", commit).decode().strip() == commit, "Baseline is not the exact frozen commit")
    historical = blob(root, commit, baseline["report_path"])
    need(sha(historical) == baseline["report_sha256"], "Historical primary receipt changed")
    report = json.loads(historical)
    need(report.get("status") == "passed" and not report.get("errors") and
         report["source_commit"] == baseline["source_commit"], "Baseline receipt did not pass its source")
    phases = report["phases"]
    for phase in ("build", "kernel_replay", "axioms"):
        need(phases[phase]["status"] == "passed", "Historical gate incomplete: " + phase)
    need(phases["kernel_replay"]["incomplete_count"] == 0, "Historical replay incomplete")
    imported = baseline["modules"]
    expected = {row["module"] for row in imported}
    keys = phases["kernel_replay"]["accepted_module_keys"]
    need(set(keys) == expected and
         phases["build"]["selected_module_count"] == len(expected) and
         phases["kernel_replay"]["module_count"] == len(expected),
         "Historical receipt covers a different imported source set")
    need(phases["axioms"]["endpoint_entries_checked"] == baseline["endpoint_count"],
         "Historical endpoint count changed")
    for row in imported:
        module = row["module"]
        path = "lean/" + module.replace(".", "/") + ".lean"
        old = blob(root, commit, path)
        current = (root / path).read_bytes()
        need(sha(old) == sha(current) == row["source_sha256"] ==
             report["source_modules_sha256"][module], "Imported accepted source changed: " + module)
        need(keys[module] == row["accepted_key"], "Historical accepted key changed: " + module)
    shared_registry = baseline["registry_path"]
    need((root / shared_registry).read_bytes() == blob(root, commit, shared_registry),
         "Previously accepted project registry changed")
    policy = ["tools/verify.py", "tools/lean_source.py", "lean/lean-toolchain",
              "lean/lakefile.toml", "lean/lake-manifest.json", "lean/registry.json"]
    for path in policy:
        need((root / path).read_bytes() == blob(root, commit, path),
             "Canonical gate input changed from the accepted baseline: " + path)
    owned = plan["modules"]
    modules = {row["module"] for row in owned}
    need(len(modules) == len(owned) == plan["source_count"] and not (modules & expected),
         "Owned and prior accepted source scopes overlap")
    for row in owned:
        path = "lean/" + row["module"].replace(".", "/") + ".lean"
        current = (root / path).read_bytes()
        need(sha(current) == row["source_sha256"], "Owned source changed: " + path)
        need(git(root, "hash-object", path).decode().strip() == row["git_blob"],
             "Owned Git blob changed: " + path)
    changed = set(git(root, "diff", "--name-only", "--no-renames", "-z", commit, "--").decode().split("\0"))
    changed |= set(git(root, "ls-files", "--others", "--exclude-standard", "-z").decode().split("\0"))
    changed_lean = {path[5:-5].replace("/", ".") for path in changed
                    if path.startswith("lean/P196/") and path.endswith(".lean")}
    need(changed_lean == modules, "Changed Lean source set is not exactly the owned gate")
    registry = json.loads((root / plan["registry_path"]).read_bytes())[plan["project"]]
    endpoints = [endpoint for row in owned for endpoint in row["endpoints"]]
    need(set(registry["modules"]) == modules and len(registry["modules"]) == len(modules),
         "Owned registry contains a foreign or missing module")
    need(registry["endpoints"] == endpoints and len(endpoints) == plan["audited_endpoint_count"],
         "Owned endpoint registry changed")
    need(registry["endpoint_modules"] == {e: row["module"] for row in owned for e in row["endpoints"]},
         "Owned endpoint/module correspondence changed")
    receipt = {"schema": "p196-accepted-source-baseline-preflight-v1",
               "status": "PASS_READ_ONLY_ACCEPTED_BASELINE_SCOPE",
               "manifest_sha256": sha(raw), "baseline_commit": commit,
               "primary_receipt_sha256": sha(historical),
               "historical_imported_modules": sorted(expected),
               "historical_accepted_keys": keys,
               "owned_modules": sorted(modules), "owned_endpoint_count": len(endpoints),
               "current_live_fingerprints_assigned_prior_acceptance": False,
               "Lean_invocations": 0, "official_replays": 0, "ledger_writes": 0}
    need(not args.receipt.exists(), "Preflight receipt already exists")
    args.receipt.parent.mkdir(parents=True, exist_ok=True)
    args.receipt.write_text(json.dumps(receipt, indent=2) + "\n")
    print(json.dumps({"status": receipt["status"], "owned": len(modules), "imported_prior": len(expected)}))

if __name__ == "__main__":
    main()
