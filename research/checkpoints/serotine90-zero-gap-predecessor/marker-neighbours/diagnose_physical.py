#!/usr/bin/env python3
"""Bounded, unaccepted Physical diagnostic using exact original cached inputs."""
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time

root = Path(".").resolve()
tmp = Path(os.environ["RUNNER_TEMP"]).resolve()
out = tmp / "serotine90-isolated-physical-evidence"
out.mkdir(parents=True, exist_ok=True)
packet = root / "research/checkpoints/serotine90-zero-gap-predecessor/marker-neighbours"
donor = tmp / "serotine90-isolated-physical-compiled-donor"
PRODUCER = "be373a554e902a762526daf86c0d5011c676be87"
ARITHMETIC = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourArithmetic"
PHYSICAL = "P196.Actual196NongrowthAdjacency.ZeroGapMarkerNeighbourRestrictions"
FOUNDATION = "P196.Foundations.LychrelDigitSums"
SOURCE_BLOB = "366031983250997c46c23b040af3ae364b2e8e24"
ARITHMETIC_BLOB = "689bfeda04b761e5f755aa13f869c80d7e8db888"
REPORT_NAME = "serotine90-marker-neighbours-verification.json"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def identity(name):
    path = root / name
    assert path.is_file() and not path.is_symlink(), name
    data = path.read_bytes()
    return {"bytes": len(data), "sha256": sha(data)}

restorer_path = packet / "restore_inputs.py"
assert git_blob(restorer_path.read_bytes()) == "81e132f5486459c78c6e0dfac62c41d6d5cad64b"
manifest_data = (packet / "candidate-inputs.json").read_bytes()
assert git_blob(manifest_data) == "4e1eb4dc2d081d319c88c4cf4d3e2771aea2c919"
spec = importlib.util.spec_from_file_location("serotine90_pinned_input_helpers", restorer_path)
assert spec is not None and spec.loader is not None
helpers = importlib.util.module_from_spec(spec)
spec.loader.exec_module(helpers)

receipt_data = (tmp / "serotine90-marker-neighbours-intake.json").read_bytes()
receipt = json.loads(receipt_data)
assert receipt["status"] == "EXACT_ACCEPTED_NEIGHBOUR_IMPORTS_READY"
accepted = receipt["installed_original_files"]
pending_one = receipt["installed_unaccepted_target_files"]
assert len(accepted) == 183 and len(pending_one) == 7
assert pending_one == receipt["unaccepted_target_install_plan"]
assert set(pending_one) == set(helpers.build_paths(helpers.ONE_INVERSE))
assert receipt["unaccepted_compiled_target"]["official_acceptance"] is False
assert receipt["target_ledger_entry_absent"] is True
assert not set(accepted).intersection(pending_one)
for name, wanted in {**accepted, **pending_one}.items():
    assert identity(name) == wanted, name
for name, wanted in receipt["unaccepted_target_stat_fingerprints"].items():
    stat = (root / name).stat()
    assert {"inode": stat.st_ino, "mtime_ns": stat.st_mtime_ns,
            "ctime_ns": stat.st_ctime_ns} == wanted, name
protected = receipt["protected_checkout_files"]
for name, wanted in protected.items():
    assert identity(name) == wanted, name

binding_raw = helpers.regular_bytes(donor, "artifact-bindings.json")
helpers.check_pin(binding_raw, (
    120624, "d5a0650e61ed44906b99676aae415015871734fbf0cd55c69ffd0aa2a89a5796"),
    "Original timed-out producer bindings")
binding = helpers.parse_json(binding_raw, "Original timed-out producer bindings")
assert binding["source_commit"] == PRODUCER
assert str(binding["run_id"]) == "51687687576"
assert str(binding["run_attempt"]) == "1"
assert len(binding["files"]) == 604
assert all(name in binding["missing"] for name in helpers.build_paths(PHYSICAL))
assert all(name not in binding["missing"] for name in helpers.build_paths(ARITHMETIC))
names = helpers.CONTROLS + [
    helpers.LEDGER, REPORT_NAME, helpers.source_path(PHYSICAL),
    helpers.source_path(ARITHMETIC), helpers.source_path(FOUNDATION),
] + helpers.build_paths(ARITHMETIC) + helpers.build_paths(FOUNDATION)
payload = {}
for name in sorted(set(names)):
    data = helpers.regular_bytes(donor, name)
    helpers.check_record(data, binding["files"][name], name)
    payload[name] = data
helpers.check_pin(payload[REPORT_NAME], (
    805465, "f74498fd80430681b45b0368f5e2b8c6170d353c0aba718b5250cbc9b7955fd2"),
    "Original timed-out canonical report")
report = helpers.parse_json(payload[REPORT_NAME], "Original timed-out canonical report")
assert report["source_commit"] == PRODUCER
assert report["status"] != "passed"
assert not report.get("endpoint_audits")
replayed = report.get("phases", {}).get("kernel_replay", {}).get("accepted_module_keys", {})
assert all(module not in replayed for module in helpers.TARGET_MODULES)
if "requested_build_modules" in report:
    assert report["requested_build_modules"] == sorted(helpers.TARGET_MODULES)
assert report["toolchain"] == helpers.TOOLCHAIN
for name in helpers.CONTROLS:
    assert payload[name] == helpers.regular_bytes(root, name), name
    if name in helpers.CONTROL_PINS:
        assert sha(payload[name]) == helpers.CONTROL_PINS[name], name
for name in [helpers.source_path(FOUNDATION)] + helpers.build_paths(FOUNDATION):
    assert payload[name] == helpers.regular_bytes(root, name), name
assert payload[helpers.LEDGER] == helpers.regular_bytes(root, helpers.LEDGER)
ledger = helpers.parse_json(payload[helpers.LEDGER], "Unchanged accepted live ledger")
assert all(module not in ledger for module in helpers.TARGET_MODULES)

arithmetic_source = payload[helpers.source_path(ARITHMETIC)]
source = payload[helpers.source_path(PHYSICAL)]
assert git_blob(arithmetic_source) == ARITHMETIC_BLOB
assert git_blob(source) == SOURCE_BLOB
assert helpers.regular_bytes(root, helpers.source_path(ARITHMETIC)) == arithmetic_source
assert helpers.regular_bytes(root, helpers.source_path(PHYSICAL)) == source
assert report["source_modules_sha256"][ARITHMETIC] == sha(arithmetic_source)
assert report["source_modules_sha256"][PHYSICAL] == sha(source)
assert report["source_modules_sha256"][FOUNDATION] == sha(payload[helpers.source_path(FOUNDATION)])
arithmetic_products = {name: payload[name] for name in helpers.build_paths(ARITHMETIC)}
assert len(arithmetic_products) == 7
for name in arithmetic_products:
    assert not helpers.safe_path(root, name).exists(), name
for name, data in arithmetic_products.items():
    helpers.install_exact(root, name, data)
    assert helpers.regular_bytes(root, name) == data, name
for name in helpers.build_paths(PHYSICAL):
    assert not helpers.safe_path(root, name).exists(), name

original_trace = arithmetic_products[helpers.object_stem(ARITHMETIC) + ".trace"]
(out / "original-arithmetic.trace").write_bytes(original_trace)
(out / "original-arithmetic-source.lean.txt").write_bytes(arithmetic_source)
(out / "original-producer-bindings.json").write_bytes(binding_raw)
(out / "original-producer-verification.json").write_bytes(payload[REPORT_NAME])
(out / "original-input-intake.json").write_bytes(receipt_data)
(out / "original-physical-source.lean.txt").write_bytes(source)
print("ORIGINAL_PRODUCER_REPORT_STATUS " + json.dumps({
    "source_commit": report["source_commit"], "status": report["status"],
    "build_phase": report.get("phases", {}).get("build"),
    "kernel_replay_phase": report.get("phases", {}).get("kernel_replay"),
    "axiom_phase": report.get("phases", {}).get("axioms"),
    "official_acceptance": False,
}, sort_keys=True), flush=True)
print("BEGIN_ORIGINAL_ARITHMETIC_TRACE", flush=True)
print(original_trace.decode("utf-8", errors="replace"), flush=True)
print("END_ORIGINAL_ARITHMETIC_TRACE", flush=True)

old_option = b"set_option maxHeartbeats 16000000\n"
new_option = b"set_option maxHeartbeats 200000\n"
assert source.count(old_option) == 1
controlled_source = source.replace(old_option, new_option, 1)
assert controlled_source.replace(new_option, old_option, 1) == source
diagnostic_name = (
    "lean/P196/Actual196NongrowthAdjacency/"
    "ZeroGapMarkerNeighbourRestrictionsDiagnostic.lean")
diagnostic_path = helpers.safe_path(root, diagnostic_name)
assert not diagnostic_path.exists()
with diagnostic_path.open("xb") as stream:
    stream.write(controlled_source)
(out / "controlled-physical-source.lean.txt").write_bytes(controlled_source)

inputs = dict(accepted)
inputs.update(pending_one)
for name, data in arithmetic_products.items():
    assert name not in inputs
    inputs[name] = helpers.record(data)
assert len(inputs) == 197
before = {name: identity(name) for name in inputs}
assert before == inputs
before_stats = {}
for name in inputs:
    stat = (root / name).stat()
    before_stats[name] = {"inode": stat.st_ino, "mtime_ns": stat.st_mtime_ns,
                          "ctime_ns": stat.st_ctime_ns}
cmd = ["lake", "env", "lean", "-Dtrace.profiler=true",
       "-Dtrace.profiler.threshold=100",
       "-o", str(out / "PhysicalDiagnostic.olean"),
       diagnostic_name.removeprefix("lean/")]
record = {
    "status": "ISOLATED_UNACCEPTED_PHYSICAL_DIAGNOSTIC_PREPARED",
    "diagnostic_commit": os.environ.get("GITHUB_SHA"),
    "diagnostic_run_id": os.environ.get("GITHUB_RUN_ID"),
    "failed_candidate": PRODUCER,
    "failed_run_id": 51687687576,
    "failed_artifact_id": 17808918326,
    "failed_artifact_name": "serotine90-marker-neighbours-evidence-51687687576-1",
    "failed_artifact_zip_bytes": 49327152,
    "failed_artifact_zip_sha256": "21c8918e2e74073830224e471e9e4050576553403278945d7a2f960f6b3c6ca2",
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
    "arithmetic_source_git_blob": ARITHMETIC_BLOB,
    "arithmetic_input_products": {name: helpers.record(data)
                                  for name, data in arithmetic_products.items()},
    "command": cmd,
    "compiler_invocations": 0,
    "old_proof_compiler_invocations": 0,
    "lake_build_invocations": 0,
    "kernel_replay_invocations": 0,
    "imported_endpoint_audits": 0,
    "official_acceptance": False,
    "original_files_before": before,
    "original_file_stats_before": before_stats,
}
(out / "diagnostic.json").write_text(json.dumps(record, indent=2) + "\n")
start = time.monotonic()
p = subprocess.Popen(cmd, cwd=root / "lean", stdin=subprocess.DEVNULL,
                     stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                     start_new_session=True)
timed_out = False
try:
    stdout, stderr = p.communicate(timeout=300)
except subprocess.TimeoutExpired:
    timed_out = True
    os.killpg(p.pid, signal.SIGKILL)
    stdout, stderr = p.communicate()
elapsed = time.monotonic() - start
(out / "stdout.log").write_bytes(stdout)
(out / "stderr.log").write_bytes(stderr)
after = {name: identity(name) for name in inputs}
after_stats = {}
for name in inputs:
    stat = (root / name).stat()
    after_stats[name] = {"inode": stat.st_ino, "mtime_ns": stat.st_mtime_ns,
                         "ctime_ns": stat.st_ctime_ns}
protected_after = {name: identity(name) for name in protected}
unchanged = after == before and after_stats == before_stats
protected_unchanged = protected_after == protected
canonical_physical_absent = all(
    not helpers.safe_path(root, name).exists() for name in helpers.build_paths(PHYSICAL))
assert diagnostic_path.read_bytes() == controlled_source
diagnostic_path.unlink()
record.update({
    "status": "ISOLATED_UNACCEPTED_PHYSICAL_DIAGNOSTIC",
    "returncode": 124 if timed_out else p.returncode,
    "timed_out": timed_out,
    "elapsed_seconds": elapsed,
    "compiler_invocations": 1,
    "original_files_after": after,
    "original_file_stats_after": after_stats,
    "original_files_unchanged": unchanged,
    "protected_checkout_files_unchanged": protected_unchanged,
    "canonical_physical_products_absent": canonical_physical_absent,
    "temporary_diagnostic_source_removed": True,
    "stdout": helpers.record(stdout),
    "stderr": helpers.record(stderr),
})
(out / "diagnostic.json").write_text(json.dumps(record, indent=2) + "\n")
print(json.dumps({key: value for key, value in record.items()
                  if not key.startswith("original_file")
                  and key != "arithmetic_input_products"}, sort_keys=True))
print("BEGIN_FULL_ISOLATED_LEAN_STDOUT")
print(stdout.decode("utf-8", errors="replace"))
print("END_FULL_ISOLATED_LEAN_STDOUT")
print("BEGIN_FULL_ISOLATED_LEAN_STDERR")
print(stderr.decode("utf-8", errors="replace"))
print("END_FULL_ISOLATED_LEAN_STDERR")
assert unchanged, "An original cached input changed during the isolated diagnostic"
assert protected_unchanged, "A protected checkout input changed during the isolated diagnostic"
assert canonical_physical_absent, "Diagnostic wrote an original Physical product"
assert all(module not in helpers.parse_json(
    helpers.regular_bytes(root, helpers.LEDGER), "Final unchanged ledger")
    for module in helpers.TARGET_MODULES)
sys.exit(0 if p.returncode == 0 and not timed_out else 1)
