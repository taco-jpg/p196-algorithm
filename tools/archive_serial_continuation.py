#!/usr/bin/env python3
"""Use the reviewed serial profile and the unchanged original archive gates."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

import archive_continuation_plan as scheduling
import archive_serial_profile

BRANCH = "maintenance/archive-serial-continuation-20261224"
ARCHIVE_SHA256 = "2518bcfca41540e9280a62b4f01328d1831fb13582f13c2e8569d2cd658aaa50"
PROFILE_HELPER_SHA256 = "6af4304edc5dd6d23f64c53b37ca8c36ac4afadd47f9e0c8cb12dca77b474b53"
TOOLS = {
    "verify_archive.py": "194a375611e84d2c74c396a2475b3efab50c917fb889288e530cb9501e7faaa3",
    "verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
    "lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764",
}


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def original_contract(root):
    root = root.resolve()
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=root).decode().strip()
    if head != scheduling.CONTRACT:
        raise ValueError("Original proof-contract checkout differs")
    for name, expected in TOOLS.items():
        if digest((root / "tools" / name).read_bytes()) != expected:
            raise ValueError("Original canonical verifier differs: " + name)
    archive = root / "calculation/math_v7.zip"
    if digest(archive.read_bytes()) != ARCHIVE_SHA256:
        raise ValueError("Original archive bytes differ")
    sys.path.insert(0, str(root / "tools"))
    spec = importlib.util.spec_from_file_location("p196_original_archive_contract", root / "tools/verify_archive.py")
    runner = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runner)
    return root, archive, runner


def staged_identity(work, package):
    preparation_bytes = (work / "archive-preparation.json").read_bytes()
    preparation = json.loads(preparation_bytes)
    if preparation.get("selected_packages") != [package]:
        raise ValueError("Staged package selection differs")
    actual = {path.relative_to(work / "lean").with_suffix("").as_posix().replace("/", "."):
              digest(path.read_bytes()) for path in (work / "lean/P196").rglob("*.lean")}
    if actual != preparation["source_modules_sha256"]:
        raise ValueError("Staged mathematical sources differ from exact preparation")
    configuration = {name: digest((work / name).read_bytes())
                     for name in preparation["staged_configuration_sha256"]}
    if configuration != preparation["staged_configuration_sha256"]:
        raise ValueError("Staged canonical configuration or verifier differs")
    return {"preparation_sha256": digest(preparation_bytes),
            "source_modules_sha256": actual, "configuration_sha256": configuration,
            "input_fingerprint": preparation["input_fingerprint"]}


def attempt(args):
    if (os.environ.get("GITHUB_REPOSITORY") != scheduling.REPOSITORY
            or os.environ.get("GITHUB_REF") != "refs/heads/" + BRANCH
            or os.environ.get("GITHUB_EVENT_NAME") != "workflow_dispatch"
            or os.environ.get("ARCHIVE_RETRY_EXECUTION") != "true"):
        raise ValueError("Retry execution requires the explicitly enabled isolated controller dispatch")
    root, _archive, _runner = original_contract(args.contract_root)
    if digest(Path(archive_serial_profile.__file__).read_bytes()) != PROFILE_HELPER_SHA256:
        raise ValueError("Reviewed serial-profile helper bytes differ")
    plan = scheduling.live_plan(int(os.environ["GITHUB_RUN_ID"]))
    write_json(args.diagnostics / "live-prebuild-plan.json", plan)
    if args.package not in plan["eligible_packages"]:
        write_json(args.diagnostics / "attempt-outcome.json", {
            "status": "blocked-no-build-started", "package": args.package,
            "reason": "Package is passed, excluded, not a completed failure, or covered by another continuation",
            "proof_success_claimed": False})
        return 0
    before = staged_identity(args.work, args.package)
    write_json(args.diagnostics / "original-inputs-before.json", before)
    environment, profile = archive_serial_profile.prepare_serial_profile(args.work, args.diagnostics, dict(os.environ))
    environment.update(LEAN_NUM_THREADS="1", KERNEL_REPLAY_JOBS="1", KERNEL_REPLAY_BATCH_SIZE="1",
                       KERNEL_REPLAY_BUDGET_MIN="270")
    # Re-read live coverage after preparation, immediately before the first Lean process.
    final_plan = scheduling.live_plan(int(os.environ["GITHUB_RUN_ID"]))
    write_json(args.diagnostics / "live-launch-plan.json", final_plan)
    if args.package not in final_plan["eligible_packages"]:
        write_json(args.diagnostics / "attempt-outcome.json", {
            "status": "blocked-after-preparation-no-build-started", "package": args.package,
            "proof_success_claimed": False})
        return 0
    command = [sys.executable, str(root / "tools/verify_archive.py"), "--package", args.package,
        "--work-dir", str(args.work), "--resume", "--memory-gib", "16", "--threads", "1",
        "--timeout-seconds", "19200", "--report-json", str(args.work / "verification.json"),
        "--receipt-json", str(args.work / "receipt.json")]
    completed = subprocess.run(command, cwd=root, env=environment, check=False)
    after = staged_identity(args.work, args.package)
    write_json(args.diagnostics / "original-inputs-after.json", after)
    if before != after:
        raise ValueError("Original mathematical or canonical verification inputs changed during attempt")
    write_json(args.diagnostics / "attempt-outcome.json", {
        "status": "canonical-attempt-completed", "package": args.package,
        "return_code": completed.returncode, "execution_profile": profile,
        "original_source_and_configuration_bytes_unchanged": True,
        "canonical_acceptance_unchanged": True,
        "scope": "Only the unchanged canonical receipt and complete aggregate establish verification success."})
    return completed.returncode


def select_receipts(runner, archive, history, selected, report_path):
    """Retain failed/duplicate history, but pass one validated receipt per package to the sole aggregator."""
    if selected.exists() and any(selected.iterdir()):
        raise ValueError("Selected receipt directory must be fresh")
    selected.mkdir(parents=True, exist_ok=True)
    bundle = runner.read_bundle(archive)
    packages = set(scheduling.PACKAGES)
    records, chosen = [], {}
    for index, path in enumerate(sorted(history.rglob("receipt.json"))):
        record = {"path": str(path.relative_to(history)), "selected": False}
        try:
            if path.is_symlink() or not path.resolve().is_relative_to(history.resolve()):
                raise ValueError("Receipt escapes retained history")
            receipt_bytes = path.read_bytes()
            receipt = json.loads(receipt_bytes)
            record["receipt_sha256"] = digest(receipt_bytes)
            record["original_status"] = receipt.get("status")
            names = receipt.get("selected_packages", [])
            if len(names) != 1 or names[0] not in packages:
                raise ValueError("Receipt does not name one original archive package")
            package = names[0]
            record["package"] = package
            if receipt.get("status") != "passed":
                record["disposition"] = "failed-or-incomplete-history-retained"
                records.append(record)
                continue
            with tempfile.TemporaryDirectory(prefix="archive-canonical-receipt-") as tmp:
                probe = Path(tmp)
                for name in ("receipt.json", "verification.json", "verification.log"):
                    source = path.with_name(name)
                    if source.is_symlink() or not source.resolve().is_relative_to(history.resolve()):
                        raise ValueError("Receipt evidence escapes retained history")
                    shutil.copyfile(source, probe / name)
                probe_report = report_path.parent / "individual" / (str(index) + ".json")
                runner.aggregate(archive, probe, probe_report, bundle)
                check = json.loads(probe_report.read_bytes())
            expected_missing = "missing or unverified packages: " + ", ".join(sorted(packages - {package}))
            if (check.get("verified_packages") != [package] or check.get("errors") != [expected_missing,
                    "verified source union does not equal every Lean member of the ZIP"]):
                raise ValueError("Original canonical aggregate rejects this individual receipt")
            record["individual_canonical_validation"] = "passed"
            record["input_fingerprint"] = check["package_input_fingerprints"][package]
            if package in chosen:
                record["disposition"] = "valid-duplicate-history-retained"
            else:
                target = selected / package
                target.mkdir()
                for name in ("receipt.json", "verification.json", "verification.log"):
                    shutil.copyfile(path.with_name(name), target / name)
                chosen[package] = record["path"]
                record.update(selected=True, disposition="selected-canonical-pass")
        except (OSError, ValueError, KeyError, TypeError) as error:
            record.update(disposition="rejected-history-retained", error=str(error))
        records.append(record)
    result = runner.aggregate(archive, selected, report_path, bundle)
    summary = {"schema": 1, "source_contract_commit": scheduling.CONTRACT,
        "selected_receipts": chosen, "retained_candidates": records,
        "original_history_edited": False, "canonical_aggregate_return_code": result,
        "complete_acceptance_requires_unchanged_aggregate_pass": True}
    write_json(report_path.with_name("receipt-selection.json"), summary)
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    sub = parser.add_subparsers(dest="command", required=True)
    run = sub.add_parser("attempt")
    run.add_argument("--contract-root", type=Path, required=True)
    run.add_argument("--package", choices=scheduling.PACKAGES, required=True)
    run.add_argument("--work", type=Path, required=True)
    run.add_argument("--diagnostics", type=Path, required=True)
    collect = sub.add_parser("select")
    collect.add_argument("--contract-root", type=Path, required=True)
    collect.add_argument("--history", type=Path, required=True)
    collect.add_argument("--selected", type=Path, required=True)
    collect.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    if args.command == "attempt":
        args.work = args.work.resolve()
        args.diagnostics = args.diagnostics.resolve()
        return attempt(args)
    _root, archive, runner = original_contract(args.contract_root)
    args.report.parent.mkdir(parents=True, exist_ok=True)
    return select_receipts(runner, archive, args.history, args.selected, args.report)


if __name__ == "__main__":
    raise SystemExit(main())
