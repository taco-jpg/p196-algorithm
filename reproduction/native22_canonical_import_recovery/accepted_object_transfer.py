#!/usr/bin/env python3
"""Restore source-bound accepted objects, or check them without running Lean."""
import argparse
import hashlib
import json
import os
import re
import shutil
from pathlib import Path

MODULE = re.compile(r"P196(?:\.[A-Za-z0-9_]+)+\Z")

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha_bytes(raw):
    return hashlib.sha256(raw).hexdigest()

def sha_file(path):
    h = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            h.update(block)
    return h.hexdigest()

def confined(base, name):
    relative = Path(name)
    require(not relative.is_absolute() and ".." not in relative.parts, "Unsafe relative path")
    result = base / relative
    require(result.resolve().is_relative_to(base.resolve()), "Path leaves its declared root")
    return result

def object_paths(root, module):
    require(MODULE.fullmatch(module) is not None, "Invalid module name")
    base = root / "lean/.lake/build/lib/lean" / module.replace(".", "/")
    return {".olean": Path(str(base) + ".olean"), ".trace": Path(str(base) + ".trace")}

def replay_key(toolchain, olean, trace):
    h = hashlib.sha256(toolchain.decode().strip().encode())
    with olean.open("rb") as handle:
        for block in iter(lambda: handle.read(1 << 20), b""):
            h.update(block)
    if trace is not None:
        h.update(trace.read_bytes())
    return h.hexdigest()

def load_groups(root, manifest):
    toolchain = (root / "lean/lean-toolchain").read_bytes()
    require(toolchain.decode().strip() == "leanprover/lean4:v4.19.0", "Unexpected toolchain")
    groups = manifest["accepted_dependency_receipts"]
    require(isinstance(groups, list) and groups, "Missing accepted dependency receipts")
    result, seen = [], set()
    for group in groups:
        raw = confined(root, group["report_path"]).read_bytes()
        require(sha_bytes(raw) == group["report_sha256"], "Primary receipt byte pin changed")
        report = json.loads(raw)
        require(report.get("status") == "passed" and not report.get("errors"), "Primary gate did not pass")
        require(report["source_commit"] == group["source_commit"], "Primary source commit changed")
        require(report["toolchain"] == toolchain.decode().strip(), "Primary toolchain changed")
        phases = report["phases"]
        require(phases["build"]["status"] == "passed", "Primary compilation incomplete")
        replay = phases["kernel_replay"]
        require(replay["status"] == "passed" and replay["incomplete_count"] == 0,
                "Primary official replay incomplete")
        require(replay["requested_replay_count"] + replay["accepted_unchanged_count"] ==
                replay["module_count"] == len(replay["accepted_module_keys"]),
                "Incomplete primary replay partition")
        require(phases["axioms"]["status"] == "passed", "Primary axiom audit failed")
        require(group["required_modules"], "Empty required-module group")
        for row in group["required_modules"]:
            module = row["module"]
            require(MODULE.fullmatch(module) is not None and module not in seen,
                    "Invalid or duplicate dependency module")
            seen.add(module)
            source = root / "lean" / (module.replace(".", "/") + ".lean")
            require(sha_file(source) == row["source_sha256"] ==
                    report["source_modules_sha256"].get(module), "Source pin changed: " + module)
            require(row["accepted_key"] == replay["accepted_module_keys"].get(module),
                    "Primary accepted object key changed: " + module)
        result.append((group, report, raw))
    return toolchain, result

def check_objects(root, toolchain, groups, require_ledger):
    ledger_path = root / "lean/.lake/kernel-replay-ok.json"
    ledger = json.loads(ledger_path.read_text()) if require_ledger else {}
    rows = []
    for group, _, _ in groups:
        for row in group["required_modules"]:
            module = row["module"]
            source = root / "lean" / (module.replace(".", "/") + ".lean")
            require(sha_file(source) == row["source_sha256"], "Source changed during transfer: " + module)
            paths = object_paths(root, module)
            require(paths[".olean"].is_file(), "Missing accepted object: " + module)
            trace = paths[".trace"] if paths[".trace"].exists() else None
            key = replay_key(toolchain, paths[".olean"], trace)
            require(key == row["accepted_key"], "Object/trace differs from primary acceptance: " + module)
            if require_ledger:
                require(ledger.get(module) == key, "Accepted ledger key missing or different: " + module)
            rows.append({"module": module, "source_sha256": row["source_sha256"],
                         "accepted_key": key, "report_sha256": group["report_sha256"],
                         "olean_sha256": sha_file(paths[".olean"]),
                         "trace_sha256": sha_file(trace) if trace is not None else None})
    return rows

def validate_exports(root, download_root, manifest, toolchain, groups):
    exports = manifest["accepted_dependency_exports"]
    require(len(exports) == len(groups), "Require one export per receipt group")
    indices = [item["report_index"] for item in exports]
    require(sorted(indices) == list(range(len(groups))), "Export receipt indices differ")
    plan = []
    for item in exports:
        group, report, raw_report = groups[item["report_index"]]
        directory = confined(download_root, item["download_subdirectory"])
        require(confined(directory, item["report_filename"]).read_bytes() == raw_report,
                "Downloaded primary report differs")
        base = confined(directory, item["export_directory"])
        metadata = json.loads((base / "accepted_objects.json").read_text())
        require(metadata["source_commit"] == group["source_commit"] and
                metadata["report_sha256"] == group["report_sha256"],
                "Export is not bound to the primary receipt")
        require((base / "lean-toolchain").read_bytes() == toolchain and
                metadata["toolchain_sha256"] == sha_bytes(toolchain), "Export toolchain differs")
        exported = {}
        for row in metadata["modules"]:
            require(row["module"] not in exported, "Duplicate exported module")
            exported[row["module"]] = row
        require(set(exported) == set(report["phases"]["kernel_replay"]["accepted_module_keys"]),
                "Exported module set differs from complete primary acceptance")
        for expected in group["required_modules"]:
            module = expected["module"]
            row = exported[module]
            names = set(row["files"])
            require(names in ({"source.lean", "module.olean"},
                              {"source.lean", "module.olean", "module.trace"}),
                    "Unexpected object export payload: " + module)
            require(row["accepted_key"] == expected["accepted_key"], "Export key differs")
            folder = confined(base, module.replace(".", "/"))
            files = {}
            for name, identity in row["files"].items():
                path = confined(folder, name)
                require(path.is_file() and path.stat().st_size == identity["bytes"] and
                        sha_file(path) == identity["sha256"], "Export payload differs: " + module + "/" + name)
                files[name] = path
            source = root / "lean" / (module.replace(".", "/") + ".lean")
            require(source.read_bytes() == files["source.lean"].read_bytes() and
                    sha_file(files["source.lean"]) == expected["source_sha256"],
                    "Exported source differs from current source: " + module)
            trace = files.get("module.trace")
            require(replay_key(toolchain, files["module.olean"], trace) == expected["accepted_key"],
                    "Exported bytes lack the exact official accepted fingerprint: " + module)
            plan.append({"module": module, "expected": expected, "files": files,
                         "identities": row["files"], "artifact_id": item["artifact_id"],
                         "report_sha256": group["report_sha256"]})
    return plan

def backup_existing(path, directory, module, suffix):
    if not path.exists():
        return None
    backup = directory / module.replace(".", "/") / ("prior" + suffix)
    backup.parent.mkdir(parents=True, exist_ok=True)
    require(not backup.exists(), "Refuse to overwrite a previous object backup")
    shutil.copyfile(path, backup)
    require(sha_file(path) == sha_file(backup), "Object backup did not match")
    return str(backup)

def install_file(source, target, identity):
    target.parent.mkdir(parents=True, exist_ok=True)
    temporary = Path(str(target) + ".accepted-restore.tmp")
    require(not temporary.exists(), "Previous incomplete object transfer exists")
    h, count = hashlib.sha256(), 0
    with source.open("rb") as incoming, temporary.open("xb") as outgoing:
        for block in iter(lambda: incoming.read(1 << 20), b""):
            h.update(block)
            count += len(block)
            outgoing.write(block)
    require(count == identity["bytes"] and h.hexdigest() == identity["sha256"],
            "Payload changed during transfer")
    os.replace(temporary, target)

def restore_objects(root, plan, backup_root):
    records = []
    for item in plan:
        module = item["module"]
        paths = object_paths(root, module)
        for suffix, target in paths.items():
            name = "module" + suffix
            source = item["files"].get(name)
            expected = item["identities"].get(name)
            same = (source is None and not target.exists()) or (
                source is not None and target.is_file() and
                target.stat().st_size == expected["bytes"] and sha_file(target) == expected["sha256"])
            backup = None
            if not same:
                backup = backup_existing(target, backup_root, module, suffix)
                if source is None:
                    target.unlink()
                else:
                    install_file(source, target, expected)
            records.append({"module": module, "suffix": suffix,
                            "action": "reused-identical" if same else "restored-exact-export",
                            "previous_file_backup": backup})
    return records

def prepare_ledger(root, groups):
    path = root / "lean/.lake/kernel-replay-ok.json"
    raw = path.read_bytes() if path.exists() else None
    ledger = json.loads(raw) if raw is not None else {}
    require(isinstance(ledger, dict) and all(isinstance(k, str) and isinstance(v, str)
            for k, v in ledger.items()), "Malformed existing accepted ledger")
    desired = {row["module"]: row["accepted_key"]
               for group, _, _ in groups for row in group["required_modules"]}
    for module, key in desired.items():
        require(module not in ledger or ledger[module] == key,
                "Refuse to replace a different accepted ledger key: " + module)
    return path, raw, ledger, desired

def restore_ledger(prepared, backup_root):
    path, before, ledger, desired = prepared
    current = path.read_bytes() if path.exists() else None
    require(current == before, "Accepted ledger changed concurrently")
    additions = {m: k for m, k in desired.items() if m not in ledger}
    if not additions:
        return 0
    backup_root.mkdir(parents=True, exist_ok=True)
    if before is not None:
        backup = backup_root / "kernel-replay-ok.before.json"
        require(not backup.exists(), "Previous ledger backup exists")
        backup.write_bytes(before)
    ledger.update(additions)
    temporary = Path(str(path) + ".accepted-transfer.tmp")
    require(not temporary.exists(), "Previous incomplete ledger transfer exists")
    path.parent.mkdir(parents=True, exist_ok=True)
    with temporary.open("x") as handle:
        json.dump(ledger, handle, sort_keys=True)
    os.replace(temporary, path)
    return len(additions)

def write_receipt(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = Path(str(path) + ".tmp")
    temporary.write_text(json.dumps(value, indent=2) + "\n")
    os.replace(temporary, path)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("restore", "check"))
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--manifest", required=True)
    parser.add_argument("--download-root", type=Path)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--restore-ledger", action="store_true",
                        help="Transport only the already accepted keys bound to the validated objects.")
    parser.add_argument("--require-ledger", action="store_true")
    args = parser.parse_args()
    require(not args.receipt.exists(), "Use a fresh output receipt path")
    require(not args.restore_ledger or args.mode == "restore", "Ledger restoration requires restore mode")
    root = args.root.resolve()
    record = {"schema": "p196-accepted-object-transfer-v1", "status": "STARTED",
              "mode": args.mode, "lean_invocations": 0, "solver_calls": 0,
              "new_proof_acceptance": False, "ledger_entries_restored": 0,
              "ledger_entries_overwritten": 0, "outer_zip_digest_recomputed": False}
    write_receipt(args.receipt, record)
    try:
        manifest_raw = confined(root, args.manifest).read_bytes()
        record["manifest_sha256"] = sha_bytes(manifest_raw)
        manifest = json.loads(manifest_raw)
        toolchain, groups = load_groups(root, manifest)
        if args.mode == "restore":
            require(args.download_root is not None, "Restore requires the downloaded artifact directory")
            plan = validate_exports(root, args.download_root.resolve(), manifest, toolchain, groups)
            prepared = prepare_ledger(root, groups) if args.restore_ledger else None
            backup_root = args.receipt.parent / (args.receipt.stem + ".prior")
            record["object_transfers"] = restore_objects(root, plan, backup_root)
            record["bindings"] = check_objects(root, toolchain, groups, False)
            if prepared is not None:
                record["ledger_entries_restored"] = restore_ledger(prepared, backup_root)
        record["bindings"] = check_objects(root, toolchain, groups,
            args.require_ledger or args.restore_ledger)
        record["ledger_checked"] = args.require_ledger or args.restore_ledger
        record["status"] = ("PASS_RESTORED_EXACT_ACCEPTED_OBJECTS" if args.mode == "restore"
                            else "PASS_READ_ONLY_ACCEPTED_OBJECT_PREFLIGHT")
        record["proof_authority"] = "The pinned successful primary official replay receipts."
        write_receipt(args.receipt, record)
        print(json.dumps({"status": record["status"], "modules": len(record["bindings"]),
                          "ledger_entries_restored": record["ledger_entries_restored"]}))
    except Exception as error:
        record["status"] = "FAILED_OR_INCOMPLETE_NO_NEW_ACCEPTANCE"
        record["error"] = str(error)
        write_receipt(args.receipt, record)
        raise

if __name__ == "__main__":
    main()
