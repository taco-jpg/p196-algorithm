#!/usr/bin/env python3
"""One bounded unaccepted TwoInverses diagnostic; accepted imports are copied only."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time

sys.dont_write_bytecode = True
root = Path(".").resolve()
tmp = Path(os.environ["RUNNER_TEMP"]).resolve()
out = tmp / "serotine90-isolated-two-inverses-evidence"
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/nongrowth-control-ancestors"
accepted_donor = tmp / "serotine90-isolated-two-inverses-accepted-donor"
failed_donor = tmp / "serotine90-isolated-two-inverses-failed-donor"
PRODUCER = "e7ed0790f45139fff9a6f4822577df4a6ba49b91"
TWO = "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsTwoInverses"
THREE = "P196.Actual196NongrowthAdjacency.ZeroGapNonemptyControlsThreeInverses"
SOURCE_BLOB = "04845735edddd48f77c8e2bd3eda99c70fd376c1"
THREE_BLOB = "0ca166187be8e7c278605f100412862b18b8fec2"
REPORT_NAME = "serotine90-nongrowth-control-ancestors-verification.json"
INTAKE_NAME = "serotine90-nongrowth-control-ancestors-intake.json"
SOURCE_CHECKPOINT = (
    "research/checkpoints/serotine90-zero-gap-predecessor/"
    "nongrowth-control-ancestors/ZeroGapNonemptyControlsTwoInverses.lean.txt"
)
RESTORER_BLOB = "b672d6056c8d3305aff4567de84eea52c936f58e"


def sha(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def identity(name):
    path = root / name
    assert path.is_file() and not path.is_symlink(), name
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": sha(data)}


def fingerprint(name):
    path = root / name
    assert path.is_file() and not path.is_symlink(), name
    stat = path.stat()
    return {"inode": stat.st_ino, "mtime_ns": stat.st_mtime_ns,
            "ctime_ns": stat.st_ctime_ns}


def save_json(name, value):
    path = out / name
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def preserve(relative, data):
    path = out / relative
    assert not path.exists() and not path.is_symlink(), relative
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(data)
    assert path.read_bytes() == data, relative


def main():
    base = os.environ.get("BASE_COMMIT")
    assert isinstance(base, str) and re.fullmatch(r"[0-9a-f]{40}", base), "Diagnostic base remains pending"
    assert subprocess.check_output(["git", "rev-parse", "HEAD^"], text=True).strip() == base
    assert not out.exists() and not out.is_symlink(), "Diagnostic evidence directory already exists"
    out.mkdir(parents=True)
    save_json("diagnostic.json", {
        "status": "VALIDATING_ORIGINAL_DIAGNOSTIC_INPUTS",
        "official_acceptance": False, "compiler_invocations": 0,
        "old_proof_compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "imported_endpoint_audits": 0,
        "original_source_git_blob": SOURCE_BLOB,
    })
    assert not accepted_donor.is_symlink() and accepted_donor.is_dir()
    assert not failed_donor.is_symlink() and failed_donor.is_dir()
    assert accepted_donor.resolve() != failed_donor.resolve()

    restorer_path = packet / "restore_inputs.py"
    assert git_blob(restorer_path.read_bytes()) == RESTORER_BLOB
    spec = importlib.util.spec_from_file_location("serotine90_pinned_ancestor_inputs", restorer_path)
    assert spec is not None and spec.loader is not None
    helpers = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helpers)
    helpers.require_producer_acceptance_pins()
    accepted_payload, accepted_binding = helpers.read_original_packet(accepted_donor)
    for name in helpers.CONTROLS:
        assert helpers.regular_bytes(root, name) == accepted_payload[name], name
        if name in helpers.CONTROL_PINS:
            assert sha(accepted_payload[name]) == helpers.CONTROL_PINS[name], name
    assert accepted_payload["lean/lean-toolchain"].decode().strip() == helpers.TOOLCHAIN
    parser_spec = importlib.util.spec_from_file_location(
        "serotine90_pinned_source_parser", root / "tools/lean_source.py")
    assert parser_spec is not None and parser_spec.loader is not None
    parser = importlib.util.module_from_spec(parser_spec)
    parser_spec.loader.exec_module(parser)
    accepted_report, acceptance, original_ledger = helpers.validate_producer(accepted_payload, parser)
    helpers.validate_foundation(accepted_payload, accepted_report, acceptance, parser)
    assert helpers.FOUNDATION not in original_ledger or original_ledger[helpers.FOUNDATION] == helpers.FOUNDATION_KEY
    assert all(module not in original_ledger for module in [TWO, THREE])
    keys = {
        helpers.FOUNDATION: helpers.FOUNDATION_KEY,
        helpers.ONE_INVERSE: helpers.PRODUCER_ACCEPTED_KEYS[helpers.ONE_INVERSE],
    }
    for module in helpers.MODULES:
        name = helpers.source_path(module)
        assert helpers.regular_bytes(root, name) == accepted_payload[name], name

    binding_raw = helpers.regular_bytes(failed_donor, "artifact-bindings.json")
    helpers.check_pin(binding_raw, (
        22044, "c7fb10a9df0243f7f379626ea1735f476ff509572611cc4777e2590276b95810"),
        "Original failed controls bindings")
    binding = helpers.parse_json(binding_raw, "Original failed controls bindings")
    assert binding["source_commit"] == PRODUCER
    assert str(binding["run_id"]) == "51692500676" and str(binding["run_attempt"]) == "1"
    assert len(binding["files"]) == 102
    assert set(binding["missing"]) == set(helpers.build_paths(TWO)) | {
        "serotine90-nongrowth-control-ancestors-acceptance.json"}
    assert len(binding["missing"]) == 8
    failed_names = helpers.CONTROLS + [
        helpers.LEDGER, REPORT_NAME, INTAKE_NAME,
        helpers.source_path(TWO), helpers.source_path(THREE),
    ]
    for module in helpers.MODULES:
        failed_names += [helpers.source_path(module)] + helpers.build_paths(module)
    # Preserve every actually present target product, including any partial output.
    available_target_products = [
        name for module in [TWO, THREE] for name in helpers.build_paths(module)
        if name in binding["files"]
    ]
    assert set(available_target_products) == set(helpers.build_paths(THREE))
    failed_names += available_target_products
    failed_payload = {"artifact-bindings.json": binding_raw}
    for name in sorted(set(failed_names)):
        data = helpers.regular_bytes(failed_donor, name)
        helpers.check_record(data, binding["files"][name], name)
        failed_payload[name] = data

    helpers.check_pin(failed_payload[REPORT_NAME], (
        805753, "1b123b856c35a0ca1fc605ee3bcaa346f26312481c3b0ae45d3596e5c0406560"),
        "Original failed controls canonical report")
    helpers.check_pin(failed_payload[helpers.LEDGER], helpers.PRODUCER_LEDGER_PIN,
                      "Original failed controls unchanged ledger")
    report = helpers.parse_json(failed_payload[REPORT_NAME], "Original failed controls report")
    assert report["schema"] == 1 and report["source_commit"] == PRODUCER
    assert report["toolchain"] == helpers.TOOLCHAIN and report["status"] != "passed"
    assert not report.get("endpoint_audits")
    replayed = report.get("phases", {}).get("kernel_replay", {}).get("accepted_module_keys", {})
    assert all(module not in replayed for module in [TWO, THREE])
    if "requested_build_modules" in report:
        assert report["requested_build_modules"] == sorted([TWO, THREE])
    if "requested_audit_projects" in report:
        assert report["requested_audit_projects"] == [helpers.TARGET_PROJECT]
    assert report["verification_script_sha256"] == helpers.CONTROL_PINS["tools/verify.py"]
    assert report["verification_support_sha256"]["lean_source.py"] == helpers.CONTROL_PINS["tools/lean_source.py"]
    assert set(report["allowed_axioms"]) == helpers.AXIOMS
    for name in helpers.CONTROLS:
        assert failed_payload[name] == accepted_payload[name], name
    for module in helpers.MODULES:
        for name in [helpers.source_path(module)] + helpers.build_paths(module):
            assert failed_payload[name] == accepted_payload[name], name
        assert report["source_modules_sha256"][module] == sha(accepted_payload[helpers.source_path(module)])
    assert failed_payload[helpers.LEDGER] == accepted_payload[helpers.LEDGER]
    assert helpers.parse_json(failed_payload[helpers.LEDGER], "Failed unchanged ledger") == original_ledger
    source = failed_payload[helpers.source_path(TWO)]
    three_source = failed_payload[helpers.source_path(THREE)]
    assert git_blob(source) == SOURCE_BLOB and git_blob(three_source) == THREE_BLOB
    assert parser.imports(source.decode()) == [helpers.ONE_INVERSE]
    assert parser.imports(three_source.decode()) == [helpers.FOUNDATION]
    assert report["source_modules_sha256"][TWO] == sha(source)
    assert report["source_modules_sha256"][THREE] == sha(three_source)
    assert helpers.regular_bytes(root, SOURCE_CHECKPOINT) == source
    install = {
        name: accepted_payload[name] for module in helpers.MODULES
        for name in helpers.build_paths(module)
    }
    assert len(install) == 14
    install[helpers.LEDGER] = accepted_payload[helpers.LEDGER]
    assert len(install) == 15
    original_install = {name: helpers.record(data) for name, data in install.items()}
    old_intake = helpers.parse_json(failed_payload[INTAKE_NAME], "Original failed controls intake")
    assert old_intake["status"] == helpers.SUCCESS and old_intake["carrier_commit"] == PRODUCER
    assert old_intake["accepted_module_keys"] == keys
    assert old_intake["target_modules"] == [TWO, THREE]
    assert old_intake["requested_new_audits"] == helpers.ENDPOINTS
    assert old_intake["installed_original_files"] == old_intake["validated_install_plan"] == original_install
    assert old_intake["target_ledger_entry_absent"] is True
    assert all(old_intake[name] == 0 for name in (
        "compiler_invocations", "lake_build_invocations", "kernel_replay_invocations",
        "ledger_entries_synthesized"))
    target_products = [name for module in [TWO, THREE] for name in helpers.build_paths(module)]
    assert len(target_products) == 14 and all(not helpers.safe_path(root, name).exists() for name in target_products)

    protected = {name: accepted_payload[name] for name in helpers.CONTROLS}
    protected[SOURCE_CHECKPOINT] = source
    protected[str(restorer_path.relative_to(root))] = restorer_path.read_bytes()
    protected[str(Path(__file__).resolve().relative_to(root))] = Path(__file__).read_bytes()
    for module in helpers.MODULES:
        protected[helpers.source_path(module)] = accepted_payload[helpers.source_path(module)]
    for module, data in [(TWO, source), (THREE, three_source)]:
        name = helpers.source_path(module)
        if helpers.safe_path(root, name).exists():
            assert helpers.regular_bytes(root, name) == data
            protected[name] = data
    for name in ["AGENTS.md", "lean/registry.json", "lean/registry_policy.json",
                 ".github/workflows/verify.yml",
                 "lean/registry.d/Actual196ZeroGapMarkerNeighbourRestrictions.json"]:
        if helpers.safe_path(root, name).exists():
            protected[name] = helpers.regular_bytes(root, name)
    for name, data in install.items():
        helpers.install_exact(root, name, data)
    assert {name: identity(name) for name in install} == original_install
    assert helpers.parse_json(helpers.regular_bytes(root, helpers.LEDGER), "Installed accepted ledger") == original_ledger
    assert all(not helpers.safe_path(root, name).exists() for name in target_products)
    protected_records = {name: helpers.record(data) for name, data in protected.items()}

    for name, data in failed_payload.items():
        preserve("original/failed/" + name, data)
    accepted_names = [
        "artifact-bindings.json", helpers.LEDGER, helpers.PRODUCER_REPORT,
        helpers.PRODUCER_ACCEPTANCE, helpers.PRODUCER_INTAKE,
        helpers.FULL_REPORT, helpers.OWN_BINDING,
    ]
    accepted_names += helpers.CONTROLS
    for module in helpers.MODULES:
        accepted_names += [helpers.source_path(module)] + helpers.build_paths(module)
    for name in sorted(set(accepted_names)):
        preserve("original/accepted/" + name, accepted_payload[name])
    preserve("original-two-inverses-source.lean.txt", source)
    three_trace = failed_payload[helpers.object_stem(THREE) + ".trace"]
    preserve("original-pending-three-inverses.trace", three_trace)
    print("ORIGINAL_FAILED_REPORT_STATUS " + json.dumps({
        "source_commit": report["source_commit"], "status": report["status"],
        "build_phase": report.get("phases", {}).get("build"),
        "kernel_replay_phase": report.get("phases", {}).get("kernel_replay"),
        "axiom_phase": report.get("phases", {}).get("axioms"),
        "official_acceptance": False,
    }, sort_keys=True), flush=True)
    print("BEGIN_ORIGINAL_PENDING_THREE_TRACE", flush=True)
    print(three_trace.decode("utf-8", errors="replace"), flush=True)
    print("END_ORIGINAL_PENDING_THREE_TRACE", flush=True)

    old_option = b"set_option maxHeartbeats 16000000\n"
    new_option = b"set_option maxHeartbeats 200000\n"
    assert source.count(old_option) == 1 and source.count(new_option) == 0
    controlled_source = source.replace(old_option, new_option, 1)
    assert controlled_source.replace(new_option, old_option, 1) == source
    diagnostic_name = (
        "lean/P196/Actual196NongrowthAdjacency/"
        "ZeroGapNonemptyControlsTwoInversesDiagnostic.lean")
    diagnostic_path = helpers.safe_path(root, diagnostic_name)
    assert not diagnostic_path.exists()
    with diagnostic_path.open("xb") as stream:
        stream.write(controlled_source)
    preserve("controlled-two-inverses-source.lean.txt", controlled_source)
    inputs = original_install
    before = {name: identity(name) for name in inputs}
    before_stats = {name: fingerprint(name) for name in inputs}
    assert before == inputs and len(inputs) == 15
    assert {name: identity(name) for name in protected} == protected_records
    cmd = ["lake", "env", "lean", "-Dtrace.profiler=true",
           "-Dtrace.profiler.threshold=100",
           "-o", str(out / "TwoInversesDiagnostic.olean"),
           diagnostic_name.removeprefix("lean/")]
    record = {
        "status": "ISOLATED_UNACCEPTED_TWO_INVERSES_DIAGNOSTIC_PREPARED",
        "diagnostic_commit": os.environ.get("GITHUB_SHA"),
        "diagnostic_run_id": os.environ.get("GITHUB_RUN_ID"),
        "diagnostic_base": base,
        "failed_candidate": PRODUCER, "failed_run_id": 51692500676,
        "failed_artifact_id": 17811758239,
        "failed_artifact_name": "serotine90-nongrowth-control-ancestors-evidence-51692500676-1",
        "failed_artifact_zip_bytes": 12848364,
        "failed_artifact_zip_sha256": "420db5dfbaf59e2c1663446397b8e46b0e4fcf1c02d46139c96d3099576ae8eb",
        "original_report_status": report["status"],
        "original_source_git_blob": SOURCE_BLOB,
        "original_source": helpers.record(source),
        "controlled_source_git_blob": git_blob(controlled_source),
        "controlled_source": helpers.record(controlled_source),
        "only_source_change": {
            "original": old_option.decode().strip(),
            "diagnostic": new_option.decode().strip(),
            "replacement_count": 1,
        },
        "accepted_import_keys": keys,
        "accepted_import_file_count": 15,
        "accepted_producer": {
            "source_commit": helpers.PRODUCER_COMMIT,
            "run_id": helpers.PRODUCER_RUN_ID,
            "artifact_id": helpers.PRODUCER_ARTIFACT_ID,
            "validated_fresh_modules": helpers.PRODUCER_MODULES,
            "validated_audited_endpoints": helpers.PRODUCER_ENDPOINTS,
            "official_acceptance": True,
        },
        "used_accepted_original_files": {
            name: helpers.record(data) for name, data in accepted_payload.items()},
        "used_failed_original_files": {
            name: helpers.record(data) for name, data in failed_payload.items()},
        "preserved_failed_target_products": available_target_products,
        "pending_three_products_installed": 0,
        "command": cmd, "compiler_invocations": 0,
        "old_proof_compiler_invocations": 0, "lake_build_invocations": 0,
        "kernel_replay_invocations": 0, "imported_endpoint_audits": 0,
        "official_acceptance": False,
        "original_files_before": before,
        "original_file_stats_before": before_stats,
        "protected_checkout_files": protected_records,
    }
    save_json("diagnostic.json", record)

    start = time.monotonic()
    timed_out = False
    with (out / "stdout.log").open("xb") as stdout_file, (out / "stderr.log").open("xb") as stderr_file:
        p = subprocess.Popen(cmd, cwd=root / "lean", stdin=subprocess.DEVNULL,
                             stdout=stdout_file, stderr=stderr_file, start_new_session=True)
        try:
            p.wait(timeout=300)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(p.pid, signal.SIGKILL)
            p.wait()
    elapsed = time.monotonic() - start
    stdout = (out / "stdout.log").read_bytes()
    stderr = (out / "stderr.log").read_bytes()
    after = {name: identity(name) for name in inputs}
    after_stats = {name: fingerprint(name) for name in inputs}
    protected_after = {name: identity(name) for name in protected}
    unchanged = after == before and after_stats == before_stats
    protected_unchanged = protected_after == protected_records
    canonical_products_absent = all(
        not helpers.safe_path(root, name).exists() for name in target_products)
    assert diagnostic_path.read_bytes() == controlled_source
    diagnostic_path.unlink()
    log_text = (stdout + b"\n" + stderr).decode("utf-8", errors="replace")
    unexpected_old_build_lines = [
        line for line in log_text.splitlines()
        if any(module in line for module in helpers.MODULES)
        and any(word in line for word in ["Built ", "Rebuilt ", "Building ", "Compiling "])
    ]
    record.update({
        "status": "ISOLATED_UNACCEPTED_TWO_INVERSES_DIAGNOSTIC",
        "returncode": 124 if timed_out else p.returncode,
        "timed_out": timed_out, "elapsed_seconds": elapsed,
        "compiler_invocations": 1,
        "original_files_after": after,
        "original_file_stats_after": after_stats,
        "original_files_unchanged": unchanged,
        "protected_checkout_files_unchanged": protected_unchanged,
        "canonical_target_products_absent": canonical_products_absent,
        "temporary_diagnostic_source_removed": True,
        "unexpected_old_build_log_lines": unexpected_old_build_lines,
        "stdout": helpers.record(stdout), "stderr": helpers.record(stderr),
    })
    save_json("diagnostic.json", record)
    print(json.dumps({key: value for key, value in record.items()
                      if not key.startswith("original_file")
                      and key not in {"used_accepted_original_files", "used_failed_original_files",
                                      "protected_checkout_files"}}, sort_keys=True))
    print("BEGIN_FULL_ISOLATED_LEAN_STDOUT")
    print(stdout.decode("utf-8", errors="replace"))
    print("END_FULL_ISOLATED_LEAN_STDOUT")
    print("BEGIN_FULL_ISOLATED_LEAN_STDERR")
    print(stderr.decode("utf-8", errors="replace"))
    print("END_FULL_ISOLATED_LEAN_STDERR")
    assert unchanged, "An accepted cached input changed during the isolated diagnostic"
    assert protected_unchanged, "A protected checkout input changed during the isolated diagnostic"
    assert canonical_products_absent, "Diagnostic wrote an original control target product"
    assert not unexpected_old_build_lines, unexpected_old_build_lines
    assert helpers.regular_bytes(root, helpers.LEDGER) == accepted_payload[helpers.LEDGER]
    assert all(module not in helpers.parse_json(
        helpers.regular_bytes(root, helpers.LEDGER), "Final unchanged ledger")
        for module in [TWO, THREE])
    return 0 if p.returncode == 0 and not timed_out else 1


if __name__ == "__main__":
    try:
        result = main()
    except BaseException as error:
        if out.is_dir():
            save_json("driver-failure.json", {
                "status": "FAILED_CLOSED", "official_acceptance": False,
                "failure_type": type(error).__name__, "message": str(error),
            })
        raise
    sys.exit(result)
