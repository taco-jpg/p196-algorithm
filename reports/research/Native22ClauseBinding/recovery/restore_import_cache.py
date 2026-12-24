#!/usr/bin/env python3
"""Restore or inspect pinned imports; validate new hash sidecars with read-only official Lake IO."""
import argparse
import hashlib
import importlib.util
import json
import os
import resource
import subprocess
import tempfile
from pathlib import Path

TRANSFER_SHA = "70af44bf223aef377d65a04277f4379218e14b21b8d04099b3d172bd9c62f060"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def slots(module, llvm):
    rel = module.replace(".", "/")
    lib, ir = "lean/.lake/build/lib/lean/" + rel, "lean/.lake/build/ir/" + rel
    mandatory = {lib + ext for ext in (".olean", ".ilean", ".trace")} | {ir + ".c"}
    if llvm:
        mandatory.add(ir + ".bc")
    optional = {lib + ext for ext in (".olean.hash", ".ilean.hash")}
    optional |= {ir + ext for ext in (".c.hash", ".bc", ".bc.hash")}
    return mandatory, optional - mandatory

QUERY_SHA = "e47a7fbb979e6791ec8a2941c6c3ea9dc0ae43a9b99aa612dd3f7bd6aabad114"
LEAN_BINARY_SHA = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
SDK_SOURCE_SHA = {
    "src/lean/lake/Lake/Build/Trace.lean": "965ef62be2586ab447fa69e9884232c2104244a6c9cad81793cd46de90a02a54",
    "src/lean/lake/Lake/Build/Common.lean": "27f6b608d91e7e2eaef4dcfe3d2720fd386a0ef7427909cad95d30e2d0491843",
}

def hash_query_limits():
    limit = 8 * 1024 ** 3
    soft, hard = resource.getrlimit(resource.RLIMIT_AS)
    for bound in (soft, hard):
        if bound != resource.RLIM_INFINITY:
            limit = min(limit, bound)
    resource.setrlimit(resource.RLIMIT_AS, (limit, limit))

def validate_new_hash_sidecars(root, pending, record, helper, lean_bin):
    if not pending:
        return
    source = Path(__file__).with_name("lake_file_hash.lean.txt").read_bytes()
    need(helper.sha_bytes(source) == QUERY_SHA, "Lake hash query source differs")
    env = os.environ.copy()
    env["LEAN_PATH"] = ""
    env["LEAN_NUM_THREADS"] = "1"
    env.pop("LEAN_SRC_PATH", None)
    record["toolchain_hash_query"] = {
        "status": "STARTED", "source_sha256": QUERY_SHA,
        "project_modules_imported": 0, "project_compilations": 0,
        "official_kernel_replays": 0, "timeout_seconds": 120,
        "maximum_address_space_bytes": 8 * 1024 ** 3,
    }
    record["lean_invocations"] += 1
    prefix_result = subprocess.run(
        [lean_bin, "--print-prefix"], cwd=root / "lean", env=env,
        text=True, capture_output=True, timeout=120, preexec_fn=hash_query_limits)
    need(prefix_result.returncode == 0 and not prefix_result.stderr,
         "Pinned Lean prefix query failed")
    prefix = Path(prefix_result.stdout.strip()).resolve()
    need(prefix.is_absolute() and prefix.is_dir(), "Invalid Lean prefix")
    binary = prefix / "bin/lean"
    need(helper.sha_file(binary) == LEAN_BINARY_SHA, "Lean binary differs from pinned 4.19 release")
    for relative, digest in SDK_SOURCE_SHA.items():
        need(helper.sha_file(prefix / relative) == digest, "Installed Lake source differs: " + relative)
    names = [str(item["data_file"]) for item in pending]
    need(len(set(names)) == len(names), "Duplicate derived-hash data file")
    observed = [item["sidecar"].read_bytes() for item in pending]
    need(all(0 < len(raw) <= 32 for raw in observed), "Unexpected Lake hash encoding length")
    with tempfile.TemporaryDirectory(prefix="p196-lake-hash-") as folder:
        script = Path(folder) / "LakeFileHash.lean"
        script.write_bytes(source)
        record["lean_invocations"] += 1
        result = subprocess.run(
            [str(binary), "--run", str(script), *names], cwd=folder, env=env,
            text=True, capture_output=True, timeout=120, preexec_fn=hash_query_limits)
        need(result.returncode == 0 and not result.stderr, "Pinned Lake hash query failed")
        rows = [json.loads(line) for line in result.stdout.splitlines()]
        need(len(rows) == len(names), "Lake hash query output count differs")
        need(helper.sha_file(script) == QUERY_SHA, "Lake hash query source changed")
    checks = []
    for item, before, output in zip(pending, observed, rows):
        need(isinstance(output, list) and len(output) == 2 and
             output[0] == str(item["data_file"]) and isinstance(output[1], str),
             "Lake hash query output binding differs")
        need(before == output[1].encode("ascii"), "Derived Lake hash differs: " + item["cache_path"])
        need(item["sidecar"].read_bytes() == before, "Derived Lake hash changed during query")
        checks.append({
            "module": item["module"], "cache_path": item["cache_path"],
            "data_sha256": helper.sha_file(item["data_file"]),
            "observed_ascii": before.decode("ascii"),
            "observed_sha256": helper.sha_bytes(before),
            "expected_ascii_from_pinned_Lake": output[1],
            "status": "MATCHES_PINNED_LAKE_BINARY_HASH",
        })
    record["derived_optional_hashes"] = checks
    record["toolchain_hash_query"].update({
        "status": "PASSED", "lean_binary_sha256": LEAN_BINARY_SHA,
        "sdk_source_sha256": SDK_SOURCE_SHA, "file_count": len(names),
        "stdout_sha256": helper.sha_bytes(result.stdout.encode()),
        "stderr_sha256": helper.sha_bytes(result.stderr.encode()),
    })

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("mode", choices=("restore", "check"))
    parser.add_argument("--root", type=Path, default=Path.cwd())
    parser.add_argument("--bundle-root", type=Path, required=True)
    parser.add_argument("--bundle-json", required=True)
    parser.add_argument("--bundle-sha256", required=True)
    parser.add_argument("--required-root", action="append", default=[])
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--lean-bin", default="lean")
    args = parser.parse_args()
    need(__debug__, "Python optimization is forbidden")
    need(not args.receipt.exists(), "Use a fresh consumer receipt")
    root, bundle_root = args.root.resolve(), args.bundle_root.resolve()
    helper_path = Path(__file__).with_name("accepted_object_transfer.py")
    need(hashlib.sha256(helper_path.read_bytes()).hexdigest() == TRANSFER_SHA, "Transfer helper differs")
    spec = importlib.util.spec_from_file_location("accepted_transfer", helper_path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    record = {"schema": "p196-genuine-import-cache-transfer-v3", "status": "STARTED",
              "mode": args.mode, "lean_invocations": 0, "official_kernel_replays": 0,
              "ledger_writes": 0, "new_proof_acceptance": False, "actions": []}
    helper.write_receipt(args.receipt, record)
    try:
        raw = helper.confined(bundle_root, args.bundle_json).read_bytes()
        need(helper.sha_bytes(raw) == args.bundle_sha256, "Bundle metadata changed")
        data = json.loads(raw)
        need(data["schema"] == "p196-canonical-import-cache-repair-v2" and
             data["status"] in ("FACTORING_PREFIX_READY", "FULL_IMPORT_CLOSURE_READY") and
             data["cache_only"] is True and data["new_proof_acceptance"] is False and
             data["official_kernel_replays"] == data["ledger_writes"] == 0, "Incomplete/non-cache bundle")
        toolchain = (root / "lean/lean-toolchain").read_bytes()
        need(data["toolchain"] == toolchain.decode().strip() == "leanprover/lean4:v4.19.0" and
             data["toolchain_sha256"] == helper.sha_bytes(toolchain), "Toolchain differs")
        ledger = root / "lean/.lake/kernel-replay-ok.json"
        ledger_before = helper.sha_file(ledger) if ledger.exists() else None
        record.update({"bundle_sha256": args.bundle_sha256, "source_base": data["source_base"],
                       "producer_sha256": data["producer_sha256"],
                       "inventory_sha256": data["inventory_sha256"]})
        reports = {}

        for item in data["prior_receipts"]:
            report_raw = helper.confined(bundle_root, item["artifact_member"]).read_bytes()
            need(helper.sha_bytes(report_raw) == item["sha256"], "Original acceptance receipt differs")
            report = json.loads(report_raw)
            need(report["status"] == "passed" and not report.get("errors") and
                 report["source_commit"] == item["source_commit"] and report["toolchain"] == data["toolchain"],
                 "Invalid original acceptance receipt")
            replay = report["phases"]["kernel_replay"]
            need(report["phases"]["build"]["status"] == report["phases"]["axioms"]["status"] ==
                 replay["status"] == "passed" and replay["incomplete_count"] == 0 and
                 replay["requested_replay_count"] + replay["accepted_unchanged_count"] ==
                 replay["module_count"] == len(replay["accepted_module_keys"]), "Original gates incomplete")
            need(item["sha256"] not in reports, "Duplicate original receipt")
            reports[item["sha256"]] = report
        modules, copies = {}, []
        for row in data["modules"]:
            module = row["module"]
            need(helper.MODULE.fullmatch(module) is not None and module not in modules, "Invalid module row")
            source = root / "lean" / (module.replace(".", "/") + ".lean")
            need(helper.sha_file(source) == row["source_sha256"], "Current source differs: " + module)
            mandatory, optional = slots(module, data["llvm_backend"])
            entries = {file["cache_path"]: file for file in row["files"]}
            need(len(entries) == len(row["files"]) and mandatory <= set(entries) <= mandatory | optional,
                 "Missing/foreign genuine Lake files: " + module)
            for cache_path, file in entries.items():
                need(file["artifact_member"] == "files/" + cache_path, "Unexpected payload mapping")
                incoming = helper.confined(bundle_root, file["artifact_member"])
                need(incoming.is_file() and incoming.stat().st_size == file["bytes"] and
                     helper.sha_file(incoming) == file["sha256"], "Payload changed: " + cache_path)
                target = helper.confined(root, cache_path)
                copies.append((module, incoming, target, file))
            old = row["prior_acceptance"]
            if old is not None:
                report = reports.get(old["primary_report_sha256"])
                need(report is not None and report["source_commit"] == old["primary_source_commit"] and
                     report["source_modules_sha256"].get(module) == row["source_sha256"] and
                     report["phases"]["kernel_replay"]["accepted_module_keys"].get(module) == old["accepted_key"] and
                     old["byte_for_byte_retained_olean_equality"] is True, "Retained acceptance binding differs")
                rel = "files/lean/.lake/build/lib/lean/" + module.replace(".", "/")
                olean = helper.confined(bundle_root, rel + ".olean")
                live_trace = helper.confined(bundle_root, rel + ".trace")
                evidence_member = "historical_acceptance/" + module.replace(".", "/") + ".trace"
                need(old["historical_trace_artifact_member"] == evidence_member and
                     old["live_trace_acceptance_not_inferred"] is True,
                     "Historical and live trace roles are not explicit")
                trace = helper.confined(bundle_root, evidence_member)
                need(helper.replay_key(toolchain, olean, trace) == old["accepted_key"] and
                     helper.sha_file(olean) == old["original_olean_sha256"] and
                     helper.sha_file(trace) == old["original_trace_sha256"] and
                     helper.sha_file(live_trace) == old["generated_trace_sha256"],
                     "Historical acceptance or genuine live trace differs")
            modules[module] = row
        need(set(args.required_root) <= set(modules), "Required root missing from genuine bundle")
        for row in modules.values():
            need({m for m in row["imports"] if m.startswith("P196.")} <= set(modules),
                 "Bundle is not closed under P196 imports")
        record["validated_modules"] = list(modules)
        record["historical_official_keys"] = {m: row["prior_acceptance"]["accepted_key"]
                                             for m, row in modules.items() if row["prior_acceptance"] is not None}
        record["cache_only_module_count"] = sum(row["prior_acceptance"] is None for row in modules.values())
        record["live_trace_acceptance_not_inferred"] = True
        record["historical_evidence_root"] = str(bundle_root)
        helper.write_receipt(args.receipt, record)

        backup_root = args.receipt.with_name(args.receipt.stem + ".prior")
        for module, incoming, target, file in copies:
            same = target.is_file() and target.stat().st_size == file["bytes"] and helper.sha_file(target) == file["sha256"]
            action = "reused-identical"
            backup = None
            if not same:
                need(args.mode == "restore", "Cache file missing/different: " + file["cache_path"])
                suffix = target.name[len(module.split(".")[-1]):]
                backup = helper.backup_existing(target, backup_root, module, suffix)
                helper.install_file(incoming, target, file)
                action = "restored-genuine-cache-file"
            record["actions"].append({"module": module, "cache_path": file["cache_path"],
                                      "action": action, "backup": backup, "sha256": file["sha256"]})
        pending_hashes = []
        for module, row in modules.items():
            _, optional = slots(module, data["llvm_backend"])
            supplied = {file["cache_path"] for file in row["files"]}
            for cache_path in sorted(optional - supplied):
                target = helper.confined(root, cache_path)
                if target.exists():
                    if args.mode == "check" and cache_path.endswith(".hash") and cache_path[:-5] in supplied:
                        pending_hashes.append({"module": module, "cache_path": cache_path,
                                               "sidecar": target,
                                               "data_file": helper.confined(root, cache_path[:-5])})
                        continue
                    need(args.mode == "restore", "Stale optional Lake file remains: " + cache_path)
                    suffix = target.name[len(module.split(".")[-1]):]
                    backup = helper.backup_existing(target, backup_root, module, suffix)
                    target.unlink()
                    record["actions"].append({"module": module, "cache_path": cache_path,
                                               "action": "removed-stale-optional-after-backup", "backup": backup})
        validate_new_hash_sidecars(root, pending_hashes, record, helper, args.lean_bin)
        for module, incoming, target, file in copies:
            need(helper.sha_file(target) == file["sha256"] == helper.sha_file(incoming),
                 "Cache/payload changed during transfer")
        for module, row in modules.items():
            source = root / "lean" / (module.replace(".", "/") + ".lean")
            need(helper.sha_file(source) == row["source_sha256"], "Source changed during transfer")
            old = row["prior_acceptance"]
            if old is not None:
                paths = helper.object_paths(root, module)
                historical_trace = helper.confined(bundle_root, old["historical_trace_artifact_member"])
                need(helper.replay_key(toolchain, paths[".olean"], historical_trace) == old["accepted_key"] and
                     helper.sha_file(paths[".trace"]) == old["generated_trace_sha256"],
                     "Historical proof object or genuine live build trace changed")
        need((helper.sha_file(ledger) if ledger.exists() else None) == ledger_before,
             "This cache-only transfer changed an acceptance ledger")
        record["ledger_sha256_before_and_after"] = ledger_before
        record["status"] = "PASS_GENUINE_CACHE_RESTORED" if args.mode == "restore" else "PASS_GENUINE_CACHE_PRESENT"
    except Exception as error:
        record["status"] = "FAILED_OR_INCOMPLETE"
        record["error"] = str(error)
        raise
    finally:
        helper.write_receipt(args.receipt, record)

if __name__ == "__main__":
    main()
