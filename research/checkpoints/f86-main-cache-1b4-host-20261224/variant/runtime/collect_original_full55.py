#!/usr/bin/env python3
"""Inactive original-full55 cache carrier preparation. Never invoke Lean or Lake.

The collector consumes a separately authenticated exact-key restore observation.
It neither restores a cache nor creates a current incremental acceptance export.
"""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import traceback

from recovery_helpers import need, file_sha, member, checked, write_json, replay_key

PACKET = Path(__file__).resolve().parent
AUTHORITY_SHA256 = "66759d0ac13041244fd572f30473fc38e8d6c675c5963467c0c179537c10ce99"
HELPERS_SHA256 = "3482d8127bb50b723fedc859461cf9389f8551d2f1e70c3ea37903cb5e652227"
ALLOWED_LIB = (".olean", ".ilean", ".trace", ".hash", ".olean.hash",
               ".ilean.hash", ".olean.trace", ".ilean.trace")
ALLOWED_IR = (".c", ".c.hash", ".c.trace", ".trace")


def git_read(repo, *arguments):
    # This is the complete subprocess surface: read-only Git identity commands.
    need(arguments and arguments[0] in ("rev-parse", "status"),
         "Non-read-only Git request.")
    return subprocess.check_output(
        ["git", "-C", str(repo), *arguments], text=True).strip()


def canonical_root(path):
    path = path.absolute()
    need(path.is_dir(), "Missing directory: " + str(path))
    for parent in (path, *path.parents):
        need(not parent.is_symlink(), "Symlink directory: " + str(parent))
    return path.resolve()


def observed_file(root, relative):
    path = member(root, relative)
    return {"path": relative, "sha256": file_sha(path),
            "bytes": path.stat().st_size, "mode": stat.S_IMODE(path.stat().st_mode)}


def git_blob_sha1(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def validate_restore(evidence, config, authority):
    pin = config["actual_restore_receipt"]
    need(isinstance(pin, dict) and all(pin.get(k) is not None
         for k in ("path", "sha256", "bytes")),
         "No real exact-key restore receipt has been bound.")
    receipt_path = checked(evidence, pin)
    receipt = json.loads(receipt_path.read_bytes())
    candidate = authority["candidate_caches"]["full55_observed_main_1b4"]
    need(config["candidate"] == "full55_observed_main_1b4",
         "This variant supports only the genuine recorded observed 1b4 main cache.")
    need(receipt["schema"] == "p196-exact-cache-restore-observation-v1",
         "Unsupported restore receipt.")
    need(receipt["repository"] == authority["repository"], "Wrong repository.")
    need(receipt["action_commit"] == authority["original_cache_action_commit"],
         "Unreviewed cache action.")
    need(receipt["path"] == authority["original_cache_relative_path"] == "lean/.lake",
         "Original cache path/version inputs were changed.")
    need(receipt["primary_key"] == receipt["matched_key"] == candidate["key"],
         "Cache did not restore the exact original saved key.")
    need(receipt["cache_hit"] is True and receipt["action_outcome"] == "success",
         "Cache miss, partial match, or action failure.")
    need(receipt["restore_keys"] == [] and receipt["lookup_only"] is False,
         "Fallback keys or lookup-only observation are not object recovery.")
    need(receipt["enable_cross_os_archive"] is False, "Unreviewed cross-OS restore.")
    need(receipt["cache_save_performed"] is False and receipt["ref_recreated"] is False,
         "This route must not save caches or recreate retired refs.")
    need(receipt["actual_run_id"] and receipt["actual_job_id"]
         and receipt["actual_attempt"] == 1, "Missing actual single-attempt provenance.")
    need(receipt["legitimate_ref"] == config["reviewed_legitimate_ref"]
         and receipt["legitimate_ref"], "Restore ref has no independent binding.")
    need(receipt["bootstrap_sha"] == config["reviewed_host_bootstrap_sha"]
         and len(receipt["bootstrap_sha"]) == 40,
         "Restore host has no independently reviewed source binding.")
    # Raw success/failure output is retained; this observation is never invented
    # from a cache-save log or from an accepted module key.
    files = {pin["path"]: receipt_path}
    for kind in ("raw_job_log", "action_step_record"):
        child = receipt[kind]
        files[child["path"]] = checked(evidence, child)
    return receipt, files


def validate_report(repo, evidence, authority):
    paths = {name: checked(evidence, pin)
             for name, pin in authority["evidence"].items()}
    report = json.loads(paths["report"].read_bytes())
    inputs = json.loads(paths["inputs"].read_bytes())
    need(report["status"] == "passed" and report["errors"] == []
         and report["mode"] == "full" and report["base"] is None,
         "Not the unchanged genuine full55 report.")
    need(report["source_commit"] == inputs["checked_out_commit"]
         == authority["source_commit"], "Original source identity mismatch.")
    need(inputs["working_copy_matches_pinned_git_tree"] is True
         and inputs["lean_git_tree"] == authority["lean_git_tree"],
         "Original input identity is not established.")
    need(report["toolchain"] == authority["toolchain"]
         and report["compiler_version"] == authority["compiler_version"],
         "Original compiler/toolchain mismatch.")
    need(set(report["allowed_axioms"]) == {"propext", "Classical.choice", "Quot.sound"},
         "Original axiom policy mismatch.")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        need(report["phases"][phase]["status"] == "passed", "Incomplete original phase: " + phase)
    replay = report["phases"]["kernel_replay"]
    need(replay["incomplete_count"] == 0, "Incomplete original kernel record.")
    sources = report["source_modules_sha256"]
    keys = replay["accepted_module_keys"]
    need(sources == inputs["source_modules_sha256"]
         and set(keys) == set(sources)
         and len(keys) == authority["original_report_count"],
         "Original full report module inventory changed.")
    material = {"modules": sources, "registry": report["registry_sha256"],
                "toolchain": report["toolchain"]}
    digest = hashlib.sha256(json.dumps(material, sort_keys=True).encode()).hexdigest()
    need(digest == report["source_tree_sha256"] == inputs["source_tree_sha256"]
         == authority["accepted_source_tree_sha256"], "Original source fingerprint mismatch.")
    for module, pin in authority["roots"].items():
        need(sources[module] == pin["source_sha256"]
             and keys[module] == pin["accepted_module_key"], "Requested root binding mismatch.")
    need(git_read(repo, "rev-parse", "HEAD") == authority["source_commit"],
         "Recovery source checkout is not the original full55 commit.")
    need(git_read(repo, "rev-parse", "HEAD:lean") == authority["lean_git_tree"],
         "Recovery Lean Git tree mismatch.")
    need(git_read(repo, "status", "--porcelain", "--untracked-files=no") == "",
         "Tracked source checkout changed.")
    for relative, pin in authority["tools"].items():
        checked(repo, dict(pin, path=relative))
    need(report["verification_script_sha256"] == authority["tools"]["tools/verify.py"]["sha256"]
         and report["verification_support_sha256"]["lean_source.py"]
         == authority["tools"]["tools/lean_source.py"]["sha256"],
         "Original verifier/source parser identity mismatch.")
    for relative in ("lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json"):
        raw = member(repo, relative).read_bytes()
        need(git_blob_sha1(raw) == inputs["input_git_blob_sha1"][relative],
             "Original Lake/toolchain input differs: " + relative)
    need(member(repo, "lean/lean-toolchain").read_text().strip() == authority["toolchain"],
         "Checkout toolchain differs.")
    return report, inputs, paths


def validate_closure(repo, report, inputs, authority):
    # Exact authenticated parser code; suppress bytecode writes into the source checkout.
    sys.dont_write_bytecode = True
    parser_path = member(repo, "tools/lean_source.py")
    spec = importlib.util.spec_from_file_location("original_full55_lean_source", parser_path)
    parser = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parser)
    ledger_path = member(repo, "lean/.lake/kernel-replay-ok.json")
    ledger_bytes = ledger_path.read_bytes()
    ledger = json.loads(ledger_bytes)
    need(isinstance(ledger, dict), "Original replay ledger is not a map.")
    accepted = report["phases"]["kernel_replay"]["accepted_module_keys"]
    rows = {}
    pending = list(authority["roots"])
    paths = {"lean/.lake/kernel-replay-ok.json"}
    while pending:
        module = pending.pop()
        if module in rows:
            continue
        need((module == "P196" or module.startswith("P196."))
             and all(part.isidentifier() for part in module.split(".")), "Unsafe module.")
        need(module in accepted, "Import has no unchanged full55 accepted key: " + module)
        stem = module.replace(".", "/")
        relative = "lean/" + stem + ".lean"
        path = member(repo, relative)
        raw = path.read_bytes()
        need(hashlib.sha256(raw).hexdigest() == report["source_modules_sha256"][module]
             and git_blob_sha1(raw) == inputs["input_git_blob_sha1"][relative],
             "Original import source differs: " + module)
        if module in authority["roots"]:
            need(len(raw) == authority["roots"][module]["source_bytes"], "Root source size differs.")
        imports = parser.imports(raw.decode("utf-8"))
        base = "lean/.lake/build/lib/lean/" + stem
        # The unchanged key helper permits an absent trace. This carrier is stricter:
        # exact original trace bytes are required before computing/comparing the key.
        member(repo, base + ".olean")
        member(repo, base + ".trace")
        key = replay_key(repo, module, authority["toolchain"])
        need(key == accepted[module] == ledger.get(module),
             "Object/trace does not match both untouched ledger and full55 report: " + module)
        associated = set()
        for directory, suffixes in (("lean/.lake/build/lib/lean/", ALLOWED_LIB),
                                    ("lean/.lake/build/ir/", ALLOWED_IR)):
            for suffix in suffixes:
                rel = directory + stem + suffix
                candidate = repo / rel
                if candidate.exists() or candidate.is_symlink():
                    member(repo, rel)
                    associated.add(rel)
        paths.add(relative)
        paths.update(associated)
        rows[module] = {"module": module, "source": relative,
                        "source_sha256": report["source_modules_sha256"][module],
                        "imports": imports, "olean": base + ".olean", "trace": base + ".trace",
                        "official_replay_key": key,
                        "replay_scope": "EXACT_ORIGINAL_FULL55_REPORT_AND_UNCHANGED_LEDGER_MATCH",
                        "associated_files": sorted(associated)}
        pending.extend(dep for dep in imports if dep == "P196" or dep.startswith("P196."))
    need(ledger_path.read_bytes() == ledger_bytes, "Original ledger changed during inspection.")
    return rows, paths, ledger_bytes


def copy_verified(source, target, expected):
    need(not target.exists() and not target.is_symlink(), "Destination already exists.")
    before = (source.stat().st_size, file_sha(source), stat.S_IMODE(source.stat().st_mode))
    need(before == (expected["bytes"], expected["sha256"], expected["mode"]), "Input changed before copy.")
    target.parent.mkdir(parents=True, exist_ok=True)
    with source.open("rb") as src, target.open("xb") as dst:
        shutil.copyfileobj(src, dst, 1 << 20)
        dst.flush()
        os.fsync(dst.fileno())
    os.chmod(target, expected["mode"])
    need((source.stat().st_size, file_sha(source), stat.S_IMODE(source.stat().st_mode)) == before,
         "Input changed during copy.")
    need((target.stat().st_size, file_sha(target), stat.S_IMODE(target.stat().st_mode)) == before,
         "Copied byte/mode mismatch.")


def collect(args, out):
    config_path = args.activation.absolute()
    need(file_sha(config_path) == args.activation_sha256, "Activation bytes are unreviewed.")
    config = json.loads(config_path.read_bytes())
    need(config["ready"] is True and config["schema"] == "p196-original-full55-recovery-activation-v1",
         "Inactive source-only draft; no recovery is authorized.")
    need(config["runtime"]["collector_sha256"] == file_sha(Path(__file__))
         and config["runtime"]["helpers_sha256"] == HELPERS_SHA256,
         "Collector/helper has no exact runtime binding.")
    authority_path = PACKET.parent / "AUTHORITY.json"
    need(file_sha(authority_path) == AUTHORITY_SHA256
         and config["runtime"]["authority_sha256"] == AUTHORITY_SHA256,
         "Original authority changed.")
    need(file_sha(PACKET / "recovery_helpers.py") == HELPERS_SHA256, "Exact reused helper changed.")
    authority = json.loads(authority_path.read_bytes())
    repo, evidence = canonical_root(args.repo), canonical_root(args.evidence)
    need(not out.is_relative_to(repo) and not out.is_relative_to(evidence),
         "Output must be separate from original cache/source/evidence.")
    restore, restore_files = validate_restore(evidence, config, authority)
    report, inputs, evidence_paths = validate_report(repo, evidence, authority)
    rows, source_paths, ledger_bytes = validate_closure(repo, report, inputs, authority)
    source_paths.update(authority["tools"])
    source_paths.update(("lean/lean-toolchain", "lean/lakefile.toml", "lean/lake-manifest.json"))
    plan = []
    for relative in sorted(source_paths):
        pin = observed_file(repo, relative)
        plan.append((member(repo, relative), "original/" + relative, pin))
    for name, original in sorted(evidence_paths.items()):
        pin = observed_file(evidence, original.relative_to(evidence).as_posix())
        plan.append((original, "evidence/" + pin["path"], pin))
    for relative, original in sorted(restore_files.items()):
        pin = observed_file(evidence, relative)
        plan.append((original, "restore_observation/" + relative, pin))
    need(len({target for _, target, _ in plan}) == len(plan), "Duplicate output members.")
    total = sum(pin["bytes"] for _, _, pin in plan)
    need(shutil.disk_usage(repo).free >= (64 << 20), "Original 64MiB workspace headroom failed.")
    need(shutil.disk_usage(out).free >= total + (64 << 20), "Insufficient carrier copy headroom.")
    write_json(out / "COPY_PLAN.json", {"files": [
        dict(pin, path=target) for _, target, pin in plan], "total_bytes": total,
        "all_sources_objects_traces_keys_validated_before_copy": True})
    carrier = out / "carrier"
    carrier.mkdir()
    copied = []
    for original, relative, pin in plan:
        target = carrier / relative
        copy_verified(original, target, pin)
        copied.append(dict(pin, path=relative))
    need(member(repo, "lean/.lake/kernel-replay-ok.json").read_bytes() == ledger_bytes,
         "Original ledger changed after copying.")
    need(member(carrier / "original", "lean/.lake/kernel-replay-ok.json").read_bytes() == ledger_bytes,
         "Copied ledger is not the unchanged original byte sequence.")
    for module, row in rows.items():
        need(file_sha(member(carrier / "original", row["source"])) == row["source_sha256"],
             "Copied source no longer matches original acceptance: " + module)
        need(replay_key(repo, module, authority["toolchain"]) == row["official_replay_key"]
             == replay_key(carrier / "original", module, authority["toolchain"]),
             "Original or copied object/trace key changed: " + module)
    need(git_read(repo, "status", "--porcelain", "--untracked-files=no") == "",
         "Original tracked source changed during preservation.")
    result = {
        "schema": "p196-original-full55-provenance-carrier-v1",
        "status": "EXACT_ORIGINAL_FULL55_IMPORT_CARRIER_COPIED_NOT_CURRENT_EXPORT",
        "original_source_commit": authority["source_commit"],
        "original_full_report_sha256": authority["evidence"]["report"]["sha256"],
        "original_source_fingerprint": authority["accepted_source_tree_sha256"],
        "original_toolchain": authority["toolchain"],
        "original_cache_restore": restore,
        "original_job_postprocessor_status": "FAILED_PRESERVED_SEPARATELY_FROM_OFFICIAL_PASS",
        "requested_roots": sorted(authority["roots"]),
        "P196_import_closure": [rows[m] for m in sorted(rows)],
        "original_ledger_sha256": hashlib.sha256(ledger_bytes).hexdigest(),
        "official_ledger_copied_unchanged": True,
        "ledger_entries_created_or_modified": False,
        "current_source_equivalence_established": False,
        "current_incremental_acceptance_established": False,
        "merged_export_authorized": False,
        "frozen_ac20_compatible_export": False,
        "new_build": False, "new_replay": False, "new_axiom_audit": False, "new_native_query": False,
        "downstream_integration_contract": "UNRESOLVED_SEPARATE_REVIEW_REQUIRED",
        "files": copied, "file_count": len(copied),
        "total_bytes": sum(row["bytes"] for row in copied)}
    write_json(carrier / "CARRIER_INVENTORY.json", result)
    write_json(out / "RESULT.json", {
        "status": result["status"], "exit_code": 0,
        "carrier_inventory_sha256": file_sha(carrier / "CARRIER_INVENTORY.json"),
        "current_incremental_acceptance_established": False})


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--repo", required=True, type=Path)
    ap.add_argument("--evidence", required=True, type=Path)
    ap.add_argument("--out", required=True, type=Path)
    ap.add_argument("--activation", required=True, type=Path)
    ap.add_argument("--activation-sha256", required=True)
    args = ap.parse_args()
    out = args.out.absolute()
    need(not out.exists() and not out.is_symlink(), "Receipt output must be fresh.")
    parent = canonical_root(out.parent)
    out = parent / out.name
    repo, evidence = canonical_root(args.repo), canonical_root(args.evidence)
    need(not out.is_relative_to(repo) and not out.is_relative_to(evidence),
         "Receipt output must be outside all original inputs.")
    out.mkdir()
    write_json(out / "INTENT.json", {
        "operation": "validate_and_copy_original_full55_carrier",
        "collector_sha256": file_sha(Path(__file__)),
        "activation_sha256": args.activation_sha256,
        "source_checkout": str(args.repo), "evidence_root": str(args.evidence),
        "no_cache_restore_performed_by_this_program": True,
        "new_build": False, "new_replay": False, "new_native_query": False})
    try:
        collect(args, out)
    except BaseException as error:
        write_json(out / "FAILURE.json", {
            "status": "RECOVERY_FAILED_INSPECT_RETAINED_INPUTS_AND_PARTIAL_OUTPUT",
            "error_type": type(error).__name__, "message": str(error),
            "traceback": traceback.format_exc(),
            "no_current_acceptance_claim": True,
            "partial_carrier_may_exist": (out / "carrier").exists(),
            "inputs_or_ledger_not_modified_by_collector": True,
            "automatic_retry_or_key_fallback": False})
        raise


if __name__ == "__main__":
    main()
