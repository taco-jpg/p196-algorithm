"""Run the single Root-authorized fresh numeric fixture control invocation."""
import hashlib
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
import sys
import time

BASE = Path("/tmp/p196_new_numeric_fixture_controls_7aa4be6c_0001")
INPUTS = BASE / "inputs"
EVIDENCE = BASE / "evidence"
GATE_SHA = "f671c8eebb64aa640a3edaf41c8724f3777641f4ca8d6ebadac2b05d3f291d8f"
REVIEW_SHA = "3f796f0939850f42bc48ddf817156aa0f8dbbb8f43f664186763dc770d606054"

def digest(path):
    raw = path.read_bytes()
    return {"sha256": hashlib.sha256(raw).hexdigest(), "bytes": len(raw)}

def dump_new(path, value):
    with path.open("x", encoding="utf-8") as f:
        json.dump(value, f, indent=2, sort_keys=True)
        f.write("\n")

def snapshot(expected):
    names = sorted(str(p.relative_to(INPUTS)) for p in INPUTS.rglob("*") if p.is_file())
    if names != sorted(expected) or len(names) != 9:
        raise ValueError("Exact nine-input file boundary differs")
    result = {}
    for name, pin in expected.items():
        path = INPUTS / name
        if not path.is_file() or path.is_symlink():
            raise ValueError("Nonregular input")
        actual = digest(path)
        if actual != {"sha256": pin["sha256"], "bytes": pin["bytes"]}:
            raise ValueError("Original input changed")
        result[name] = actual
    return result

def limits():
    resource.setrlimit(resource.RLIMIT_AS, (2147483648, 2147483648))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

gate_path = BASE / "authorization/execution_gate.json"
review_path = BASE / "authorization/independent_source_review.json"
if digest(gate_path)["sha256"] != GATE_SHA or digest(review_path)["sha256"] != REVIEW_SHA:
    raise ValueError("Authorization/source review differs")
gate = json.loads(gate_path.read_bytes())
if (gate["status"] != "ROOT_AUTHORIZED_ONE_FRESH_FIXTURE_ONLY_CONTROL_INVOCATION" or
    gate["maximum_control_invocations"] != 1 or gate["maximum_wall_seconds"] != 180 or
    gate["address_space_limit_bytes"] != 2147483648):
    raise ValueError("Execution gate differs")
staging = json.loads((BASE / "staging_plan.json").read_bytes())
expected = {r["path"]: r for r in staging["files"]}
before = snapshot(expected)
if before["run_controls.py"]["sha256"] != gate["program_sha256"]:
    raise ValueError("Reviewed control program differs")
if any((EVIDENCE / p).exists() for p in ("execution_started.json", "receipt.json", "stdout.json", "stderr.log")):
    raise SystemExit("Original attempt already exists; no second invocation")
temp_root = BASE / "temporary_fixtures"
temp_root.mkdir()
command = [sys.executable, "-I", "-B", str(INPUTS / "run_controls.py"),
           "--subjects", str(INPUTS / "subjects"),
           "--table", str(INPUTS / "quotient_table.json")]
environment = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"),
               "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8", "TMPDIR": str(temp_root)}
started = {
    "schema": "p196-new-numeric-fixture-control-started-v1",
    "status": "ONE_ORIGINAL_ATTEMPT_STARTED",
    "source_commit": staging["source_commit"],
    "execution_gate_sha256": GATE_SHA, "source_review_sha256": REVIEW_SHA,
    "runner": digest(Path(__file__)), "command": command, "cwd": str(INPUTS),
    "maximum_wall_seconds": 180, "address_space_limit_bytes": 2147483648,
    "input_before": before, "control_invocation_limit": 1,
    "python_executable": sys.executable, "python_version": sys.version,
    "monotonic_started": time.monotonic()
}
dump_new(EVIDENCE / "execution_started.json", started)
count = 0
error = None
timed_out = False
returncode = None
begin = time.monotonic()
with (EVIDENCE / "stdout.json").open("xb") as out, (EVIDENCE / "stderr.log").open("xb") as err:
    try:
        process = subprocess.Popen(command, cwd=INPUTS, env=environment,
                                   stdin=subprocess.DEVNULL, stdout=out, stderr=err,
                                   preexec_fn=limits, start_new_session=True)
        count = 1
        dump_new(EVIDENCE / "process_started.json", {"pid": process.pid, "control_invocations": 1,
                 "command": command, "maximum_wall_seconds": 180,
                 "address_space_limit_bytes": 2147483648})
        try:
            returncode = process.wait(timeout=180)
        except subprocess.TimeoutExpired:
            timed_out = True
            os.killpg(process.pid, signal.SIGKILL)
            returncode = process.wait(timeout=10)
    except BaseException as exc:
        error = {"class": type(exc).__name__, "message": str(exc)}
elapsed = time.monotonic() - begin
after = None
try:
    after = snapshot(expected)
except BaseException as exc:
    error = {"class": type(exc).__name__, "message": str(exc)}
observed = None
validation = []
if returncode == 0 and error is None and not timed_out:
    try:
        observed = json.loads((EVIDENCE / "stdout.json").read_bytes())
        validation.append(observed["status"] == "PASS_NEW_COMPACT_ADAPTER_FIXTURE_CONTROLS_ONLY")
        validation.append(observed["control_source_sha256"] == gate["program_sha256"])
        validation.append(type(observed["case_count"]) is int and observed["case_count"] == len(observed["passed_cases"]))
        validation.append(len(set(observed["passed_cases"])) == observed["case_count"])
        expected_counts = gate["source_expected_counts"]
        validation.append(observed["case_count"] == expected_counts["case_count"])
        for actual, wanted in (("prepare", "prepare_calls"), ("producer", "producer_calls"),
                               ("frozen_append_refusal", "frozen_append_refusal_calls")):
            validation.append(type(observed["subject_calls"][actual]) is int and
                              observed["subject_calls"][actual] == expected_counts[wanted])
        validation.append(observed["independent_finite_fixtures"] == expected_counts["small_synchronous_fixtures"])
        validation.append(observed["selected_bit_flip_cases"] == expected_counts["selected_bit_flips"])
        for key in ("native_learner_imports", "native_census_calls", "solver_calls", "old_control_calls",
                    "compiler_calls", "proof_calls", "adapter_emissions"):
            validation.append(type(observed[key]) is int and observed[key] == 0)
        validation.append(observed["native_enablement"] is None and observed["Lean_acceptance"] is None and
                          observed["full_cnf_equivalence"] is False and observed["P196"] == "UNRESOLVED")
        validation.append(observed["existing_source_bytes_unchanged"] is True and
                          observed["temporary_exercised_module_file_locator_overrides_restored"] == 3)
    except BaseException as exc:
        error = {"class": type(exc).__name__, "message": str(exc)}
passed = count == 1 and returncode == 0 and not timed_out and error is None and after == before and validation and all(validation)
receipt = {
    "schema": "p196-new-numeric-fixture-control-original-invocation-v1",
    "status": "PASS_ONE_FRESH_FIXTURE_CONTROL_INVOCATION" if passed else "INCOMPLETE_OR_FAILED_ORIGINAL_FIXTURE_INVOCATION",
    "source_commit": staging["source_commit"], "execution_gate_sha256": GATE_SHA,
    "source_review_sha256": REVIEW_SHA, "program": before["run_controls.py"],
    "runner": digest(Path(__file__)), "command": command, "cwd": str(INPUTS),
    "maximum_wall_seconds": 180, "address_space_limit_bytes": 2147483648,
    "control_process_invocations": count, "returncode": returncode, "timed_out": timed_out,
    "wall_seconds": elapsed, "child_maxrss_platform_units": resource.getrusage(resource.RUSAGE_CHILDREN).ru_maxrss,
    "input_before": before, "input_after": after, "all_nine_inputs_unchanged": after == before,
    "stdout": digest(EVIDENCE / "stdout.json"), "stderr": digest(EVIDENCE / "stderr.log"),
    "actual_result_status": observed.get("status") if observed else None,
    "actual_case_count": observed.get("case_count") if observed else None,
    "actual_subject_calls": observed.get("subject_calls") if observed else None,
    "actual_receipt_field_checks": len(validation),
    "actual_receipt_fields_pass": all(validation) if validation else False,
    "error": error, "automatic_retries": 0,
    "old_local_sessions_accessed": 0, "runtime_restorations": 0,
    "compiler_calls": 0, "proof_calls": 0, "native_queries": 0,
    "native_enablement": None, "full_cnf_equivalence": False, "P196": "UNRESOLVED"
}
dump_new(EVIDENCE / "receipt.json", receipt)
print(json.dumps({"status": receipt["status"], "returncode": returncode, "wall_seconds": elapsed,
                  "control_process_invocations": count, "actual_case_count": receipt["actual_case_count"],
                  "actual_subject_calls": receipt["actual_subject_calls"], "receipt": str(EVIDENCE / "receipt.json")}))
raise SystemExit(0 if passed else 1)
