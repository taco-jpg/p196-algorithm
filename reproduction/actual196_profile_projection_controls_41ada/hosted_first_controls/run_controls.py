#!/usr/bin/env python3
"""Run only the reviewed first Z/Rc projection controls after actual proof binding."""
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import signal
import stat
import subprocess
import sys
import time
import traceback
import urllib.request

REPO = "taco-jpg/p196-algorithm"
PACKAGE = "reproduction/actual196_profile_projection_controls_41ada/hosted_first_controls"
BRANCH = "research/41ada-profile-projection-first-controls"
WORKFLOW = ".github/workflows/research-41ada-profile-projection-first-controls.yml"
HERE = Path(__file__).resolve().parent
PAYLOAD = HERE / "payload"
PROGRAM_SHA = "a946afd2854b5c1b1fc1d24b1fe0380209af4d45d0711b26a3718771d50648bf"
CONTROL_PLAN_SHA = "5a5e3173bf4f7a53cfb6b16e999875f6906a6429ff74f3038de0ce3ed70eba43"
SOURCE_REVIEW_SHA = "8f33c18bc3fcffeb78ebeb91b1155ed64edaba0742b6644381303ec19fe0fe2f"
Z_PRIMARY_SHA = "c5185247d4db3ba334813e467a10947579a0f808df497db7124ac64b87f17bd9"
UNIT_RECEIPT_SHA = "354d6be23fa7caf57339520e5176b98ae5686cb91de73668ac315d356c82f434"
SUCCESS = "PASS_FIRST_Z_AND_RC_PROJECTION_CONTROLS"
OPS_STATUS = "PASS_Z_AND_RC_FIRST_PROJECTION_CONTROLS_HOSTED_PACKET"
MAX_WALL_SECONDS = 600
MAX_INPUT_FILE = 4 * 1024**2
ALLOWED_AXIOMS = {"propext", "Quot.sound", "Classical.choice"}

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), allow_nan=False)

def strict_json(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, "Duplicate JSON field")
            result[key] = value
        return result
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))

def exact_fields(value, expected, label):
    need(type(value) is dict, label + " must be an object")
    for key, expected_value in expected.items():
        need(key in value and canonical(value[key]) == canonical(expected_value),
             label + " differs at " + key)

def relative(value):
    need(type(value) is str and value and "\\" not in value and
         not any(ord(c) < 32 for c in value), "Invalid relative path")
    path = PurePosixPath(value)
    need(not path.is_absolute() and path.as_posix() == value and
         all(part not in ("", ".", "..") for part in value.split("/")),
         "Noncanonical relative path")
    return Path(*path.parts)

def read_regular(path, limit=MAX_INPUT_FILE, empty=False):
    need(not path.is_symlink(), "Symlink input: " + str(path))
    info = path.stat()
    need(stat.S_ISREG(info.st_mode) and 0 <= info.st_size <= limit and
         (empty or info.st_size > 0), "Unbounded or nonregular input: " + str(path))
    raw = path.read_bytes()
    need(len(raw) == info.st_size, "Input changed during read")
    return raw

def rooted_read(base, name, limit=MAX_INPUT_FILE, empty=False):
    path = base / relative(name)
    current = base
    need(not base.is_symlink() and base.is_dir(), "Nonregular input root")
    for part in relative(name).parts[:-1]:
        current = current / part
        need(current.is_dir() and not current.is_symlink(), "Unsafe input ancestor")
    return read_regular(path, limit, empty)

def pin_raw(raw):
    return {"bytes": len(raw), "sha256": digest(raw)}

def verify_pin(raw, pin, label):
    need(type(pin) is dict and type(pin.get("bytes")) is int and
         pin["bytes"] >= 0 and type(pin.get("sha256")) is str and
         re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None and
         pin_raw(raw) == {"bytes": pin["bytes"], "sha256": pin["sha256"]},
         "Exact bytes differ: " + label)

def immutable(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())

def dump(path, value):
    immutable(path, (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode())

def api_get(path):
    need(re.fullmatch(r"/actions/runs/[0-9]+|/commits/[0-9a-f]{40}", path) is not None,
         "Provider read outside the two permitted endpoints")
    headers = {"Authorization": "Bearer " + os.environ["P196_CONTROL_TOKEN"],
               "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28",
               "User-Agent": "p196-first-projection-control-coordinator"}
    request = urllib.request.Request("https://api.github.com/repos/" + REPO + path,
                                     headers=headers, method="GET")
    class NoRedirect(urllib.request.HTTPRedirectHandler):
        def redirect_request(self, req, fp, code, msg, headers, newurl):
            return None
    with urllib.request.build_opener(NoRedirect()).open(request, timeout=60) as response:
        raw = response.read(4 * 1024**2 + 1)
    need(len(raw) <= 4 * 1024**2, "Provider metadata bound")
    return strict_json(raw)

def manifest_readback(plan):
    manifest_raw = rooted_read(HERE, "payload_manifest.json")
    verify_pin(manifest_raw, plan["payload_manifest"], "payload manifest")
    manifest = strict_json(manifest_raw)
    need(manifest["schema"] == "p196-first-projection-controls-hosted-payload-v1",
         "Wrong payload manifest schema")
    rows = manifest["files"]
    need(type(rows) is list and 40 <= len(rows) <= 128, "Payload count bound")
    seen, actual = set(), []
    for row in rows:
        name = row["path"]
        relative(name)
        need(name not in seen and (name.startswith("payload/") or
             name.startswith("accepted_controls/cutoff_init/")), "Unexpected payload path")
        seen.add(name)
        raw = rooted_read(HERE, name)
        verify_pin(raw, row, name)
        need(type(row.get("git_blob")) is str and
             re.fullmatch(r"[0-9a-f]{40}", row["git_blob"]) is not None and
             hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
             == row["git_blob"], "Payload Git identity differs: " + name)
        actual.append({"path": name, **pin_raw(raw)})
    actual_paths = set()
    for root in (PAYLOAD, HERE / "accepted_controls" / "cutoff_init"):
        need(root.is_dir() and not root.is_symlink(), "Payload root absent")
        for path in root.rglob("*"):
            need(not path.is_symlink(), "Payload contains a symlink")
            if path.is_file():
                actual_paths.add(path.relative_to(HERE).as_posix())
            else:
                need(path.is_dir(), "Payload contains a special file")
    need(actual_paths == seen, "Unexpected or missing immutable payload file")
    for name, expected in (
        ("payload/controls.py", PROGRAM_SHA),
        ("payload/control_plan.json", CONTROL_PLAN_SHA),
        ("payload/independent_review.json", SOURCE_REVIEW_SHA),
        ("payload/proofs/z_verification.json", Z_PRIMARY_SHA),
        ("accepted_controls/cutoff_init/receipt.json", UNIT_RECEIPT_SHA)):
        need(digest(rooted_read(HERE, name)) == expected, "Critical preserved source differs")
    return manifest_raw, actual

def accepted_proof_readback(binding_raw, binding_review_raw, plan):
    binding, review = strict_json(binding_raw), strict_json(binding_review_raw)
    exact_fields(binding, {
        "schema": "p196-two-projection-control-actual-proof-binding-v1",
        "status": "BOUND_ACTUAL_Z_AND_ROUTE_ACCEPTANCE"}, "Actual proof binding")
    exact_fields(review, {
        "status": "PASS_PROJECTION_CONTROL_ACTUAL_BINDING_REVIEW",
        "program_sha256": PROGRAM_SHA, "plan_sha256": CONTROL_PLAN_SHA,
        "binding_sha256": digest(binding_raw)}, "Actual binding review")
    required = strict_json(rooted_read(PAYLOAD, "proof_requirements.json"))
    need(set(binding["groups"]) == {"z", "rc"} == set(required["groups"]),
         "Exactly Z and Route are required")
    summaries = []
    for key in ("z", "rc"):
        bound, req = binding["groups"][key], required["groups"][key]
        need(bound["primary_path"] == req["primary_path"], "Primary path differs")
        raw = rooted_read(PAYLOAD, req["primary_path"])
        verify_pin(raw, {"bytes": bound["primary_bytes"], "sha256": bound["primary_sha256"]},
                   key + " primary")
        need(type(bound["primary_git_blob"]) is str and
             hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
             == bound["primary_git_blob"], "Actual primary Git identity differs")
        report = strict_json(raw)
        exact_fields(report, {
            "status": "PASS", "module_count": 1, "incomplete_modules": 0,
            "fresh_kernel_replays": 1, "fresh_endpoint_audits": len(req["endpoints"]),
            "accepted_dependency_modules": 79, "logical_module_count": 80,
            "accepted_dependency_compiles": 0, "accepted_dependency_replays": 0,
            "source_recompiles_during_official_gate": 0,
            "compiler_sha256": required["compiler_sha256"],
            "checker_sha256": required["checker_sha256"],
            "helper_sha256": required["helper_sha256"],
            "full_native_cnf_equivalence_claimed": False,
            "invariant_existence_asserted": False, "all_time_196_claim": False},
            key + " genuine first acceptance")
        need(type(report["modules"]) is list and len(report["modules"]) == 1,
             "Exact one-module proof group")
        row = report["modules"][0]
        exact_fields(row, {
            "name": req["name"], "module": req["module"], "source_sha256": req["source_sha256"],
            "endpoints": req["endpoints"], "closure_modules": 80,
            "first_official_replay": True, "source_recompiles_during_official_gate": 0,
            "old_import_replays": 0}, key + " accepted module")
        for field in ("source_sha256", "object_sha256", "compile_receipt_sha256",
                      "official_receipt_sha256", "invocation_receipt_sha256"):
            need(type(bound[field]) is str and re.fullmatch(r"[0-9a-f]{64}", bound[field])
                 and row[field] == bound[field], "Actual receipt identity differs: " + field)
        need(type(bound["object_bytes"]) is int and bound["object_bytes"] >= 64 and
             type(row["object_bytes"]) is int and row["object_bytes"] == bound["object_bytes"],
             "Genuine nonempty accepted object required")
        need(type(report["allowed_axioms"]) is list and
             len(report["allowed_axioms"]) == len(set(report["allowed_axioms"])) and
             set(report["allowed_axioms"]) == ALLOWED_AXIOMS and
             type(row["ordered_axiom_audit"]) is dict and
             set(row["ordered_axiom_audit"]) == set(req["endpoints"]),
             "Exact allowed axioms and audited endpoints")
        for name in req["endpoints"]:
            xs = row["ordered_axiom_audit"][name]
            need(type(xs) is list and len(xs) == len(set(xs)) and set(xs) <= ALLOWED_AXIOMS,
                 "Invalid original axiom record")
        summaries.append({
            "group": key, "primary_path": req["primary_path"], "primary_sha256": digest(raw),
            "primary_bytes": len(raw), "module": req["module"],
            "source_sha256": row["source_sha256"], "object_sha256": row["object_sha256"],
            "official_receipt_sha256": row["official_receipt_sha256"],
            "compile_receipt_sha256": row["compile_receipt_sha256"],
            "invocation_receipt_sha256": row["invocation_receipt_sha256"],
            "endpoints": len(req["endpoints"])})
    need(summaries[0]["primary_sha256"] == Z_PRIMARY_SHA, "Accepted Z primary changed")
    need(canonical(binding["groups"]) == canonical(plan["actual_binding"]["groups"]),
         "Plan and actual binding differ")
    return summaries

def execution_readback(plan, plan_raw, out):
    need(os.environ.get("GITHUB_REPOSITORY") == REPO and
         os.environ.get("GITHUB_EVENT_NAME") == "push" and
         os.environ.get("GITHUB_RUN_ATTEMPT") == "1" and
         os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH and
         os.environ.get("GITHUB_WORKFLOW_REF") == REPO + "/" + WORKFLOW + "@refs/heads/" + BRANCH,
         "Only the reviewed first push workflow is permitted")
    head = os.environ.get("GITHUB_SHA", "")
    run_id = os.environ.get("GITHUB_RUN_ID", "")
    need(re.fullmatch(r"[0-9a-f]{40}", head) and re.fullmatch(r"[1-9][0-9]*", run_id),
         "Exact provider run and source are required")
    need(platform.python_implementation() == "CPython" and sys.version_info[:2] == (3, 12),
         "Reviewed standard-library runtime is CPython 3.12")
    dispatch_raw = rooted_read(HERE, "dispatch.json")
    dispatch = strict_json(dispatch_raw)
    review_raw = rooted_read(HERE, "independent_operations_review.json")
    review = strict_json(review_raw)
    script_raw = read_regular(Path(__file__).resolve())
    publisher_raw = rooted_read(HERE, "publish_result.py")
    workflow_raw = rooted_read(Path(os.environ["GITHUB_WORKSPACE"]), WORKFLOW)
    verify_pin(script_raw, plan["runner"], "coordinator")
    verify_pin(publisher_raw, plan["publisher"], "retention publisher")
    verify_pin(workflow_raw, plan["workflow"], "active workflow")
    exact_fields(dispatch, {
        "schema": "p196-first-projection-control-dispatch-v1",
        "status": "AUTHORIZED_FIRST_NEW_Z_AND_RC_CONTROLS",
        "repository": REPO, "branch": BRANCH, "workflow": WORKFLOW,
        "plan_sha256": digest(plan_raw), "runner_sha256": digest(script_raw),
        "publisher_sha256": digest(publisher_raw), "workflow_sha256": digest(workflow_raw),
        "operations_review_sha256": digest(review_raw),
        "actual_binding_sha256": plan["actual_binding"]["sha256"],
        "actual_binding_review_sha256": plan["actual_binding_review"]["sha256"],
        "control_invocations": 1, "native_queries": 0, "Lean_calls": 0,
        "checker_calls": 0, "old_controls_repeated": 0}, "Execution dispatch")
    exact_fields(review, {
        "status": OPS_STATUS, "reviewed_commit": dispatch["prepared_commit"],
        "plan_sha256": digest(plan_raw), "runner_sha256": digest(script_raw),
        "publisher_sha256": digest(publisher_raw), "workflow_sha256": digest(workflow_raw),
        "payload_manifest_sha256": plan["payload_manifest"]["sha256"],
        "actual_binding_sha256": plan["actual_binding"]["sha256"],
        "actual_binding_review_sha256": plan["actual_binding_review"]["sha256"],
        "control_invocations": 1, "adapter_calls": 158, "positive_cases": 8,
        "preflight_refusals": 142, "intentional_emission_failures": 4,
        "failed_emission_retry_refusals": 4, "old_controls_repeated": 0,
        "native_queries": 0, "Lean_calls": 0, "checker_calls": 0},
        "Independent operations review")
    need(type(dispatch["prepared_commit"]) is str and
         re.fullmatch(r"[0-9a-f]{40}", dispatch["prepared_commit"]),
         "Immutable reviewed parent required")
    run = api_get("/actions/runs/" + run_id)
    commit = api_get("/commits/" + head)
    exact_fields(run, {"id": int(run_id), "head_sha": head, "event": "push", "run_attempt": 1,
                      "head_branch": BRANCH, "path": WORKFLOW}, "Actual workflow run")
    need(run["repository"]["full_name"] == REPO and commit["sha"] == head and
         [x["sha"] for x in commit["parents"]] == [dispatch["prepared_commit"]],
         "One child of the independently reviewed prepared commit is required")
    dump(out / "provider.json", {"run": run, "commit": commit})
    immutable(out / "operations_review.json", review_raw)
    immutable(out / "dispatch.json", dispatch_raw)
    immutable(out / "active_workflow.yml", workflow_raw)
    immutable(out / "run_controls.py", script_raw)
    immutable(out / "publish_result.py", publisher_raw)
    executable = Path(sys.executable).resolve()
    with executable.open("rb") as stream:
        executable_sha = hashlib.file_digest(stream, "sha256").hexdigest()
    return {"run_id": int(run_id), "attempt": 1, "head": head,
            "prepared_commit": dispatch["prepared_commit"], "python": sys.version,
            "python_executable": str(executable), "python_executable_sha256": executable_sha,
            "platform": platform.platform(), "command_uses_shell": False}

def validate_actual_controls(raw, plan, proof_summaries, binding_sha, binding_review_sha):
    result = strict_json(raw)
    exact_fields(result, {
        "schema": "p196-first-z-and-rc-projection-controls-v1", "status": SUCCESS,
        "program_sha256": PROGRAM_SHA, "exit_code": 0, "active_call": None,
        "adapter_calls": {"z": 79, "rc": 79}, "forbidden_calls": {},
        "proof_binding_sha256": binding_sha, "proof_binding_review_sha256": binding_review_sha,
        "proof_gates": proof_summaries, "solver_calls": 0, "native_queries": 0,
        "Lean_calls": 0, "proof_replays": 0, "old_controls_repeated": 0,
        "old_clause_emitters_called": 0, "native_row_census_calls": 0,
        "SAT_variable_allocator_calls": 0, "full_numeric_CNF_equivalence_claimed": False,
        "joint_witness_acceptance_claimed": False, "synthetic_fixture_is_a_candidate": False,
        "P196": "UNRESOLVED"}, "Original control result")
    original_plan = strict_json(rooted_read(PAYLOAD, "control_plan.json"))
    positives = result["positive_cases"]
    need(type(positives) is list and
         [[r["kind"], r["states"], r["allocation_order"]] for r in positives]
         == original_plan["positive_cases"], "Exact eight positive cases")
    for row in positives:
        n, kind = row["states"], row["kind"]
        count = (248 if kind == "z" else 26) * n * n
        literals = 248*n*n*(n+1) if kind == "z" else 62*n*n*n+26*n*n
        width = n+1 if kind == "z" else 1+10*n
        exact_fields(row, {"clauses": count, "literal_occurrences": literals,
                           "maximum_clause_length": width, "new_variables": 0,
                           "streamed_symbolic_rows": count, "old_prefix_unchanged": True},
                     "Positive streaming result")
    expected_refusals = [("z", "already_applied"), ("rc", "already_applied")]
    expected_refusals += [(kind, label) for kind in ("z", "rc")
                         for label in original_plan["negative_case_names"][kind]]
    need([(r["kind"], r["case"]) for r in result["refusals"]] == expected_refusals and
         len(expected_refusals) == 142 and
         all(r["mutation"] is False for r in result["refusals"]), "Exact refusal sequence")
    expected_failures = [(kind, mode) for kind in ("z", "rc")
                         for mode in ("after_first_append", "postcondition")]
    need([(r["kind"], r["mode"]) for r in result["emission_failures"]] == expected_failures,
         "Exact intentional failure sequence")
    for row in result["emission_failures"]:
        exact_fields(row, {"started": True, "applied": False, "retry_mutation": False,
                           "rollback_claimed": False}, "Partial-emission preservation")
    input_manifest = strict_json(rooted_read(PAYLOAD, "input_manifest.json"))
    expected_inputs = [{"path": r["path"], "bytes": r["bytes"], "sha256": r["sha256"]}
                       for r in input_manifest["files"]]
    need(canonical(result["inputs_before"]) == canonical(expected_inputs) ==
         canonical(result["inputs_after"]), "Control inputs changed")
    return result

def main():
    temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    out = temp / "p196_first_z_rc_projection_controls"
    need(temp.is_dir() and not out.exists() and not out.is_symlink(),
         "A fresh first-attempt output directory is required")
    out.mkdir()
    started = time.monotonic()
    child = None
    code = 1
    report = {"schema": "p196-first-projection-controls-hosted-execution-v1",
              "status": "STARTED", "control_invocations": 0, "native_queries": 0,
              "Lean_calls": 0, "checker_calls": 0, "proof_replays": 0,
              "old_controls_repeated": 0, "child_dispatch_attempted": False}
    dump(out / "coordinator_started.json", report)
    try:
        plan_raw = rooted_read(HERE, "hosted_plan.json")
        plan = strict_json(plan_raw)
        exact_fields(plan, {"schema": "p196-first-projection-controls-hosted-plan-v1",
                            "status": "BOUND_READY_FOR_INDEPENDENT_OPERATIONS_REVIEW",
                            "execution_enabled": True, "source_control_commit":
                            "659ab48e916288e556d044d11275610ee32e28cb",
                            "repository": REPO, "package": PACKAGE, "branch": BRANCH,
                            "workflow_path": WORKFLOW, "control_invocations": 1,
                            "child_address_space_bytes": 2*1024**3,
                            "child_cpu_limit_seconds": 300,
                            "child_wall_timeout_seconds": MAX_WALL_SECONDS,
                            "old_controls_repeated": 0, "native_queries": 0,
                            "Lean_calls": 0, "checker_calls": 0}, "Bound hosted plan")
        manifest_raw, before = manifest_readback(plan)
        report["provider"] = execution_readback(plan, plan_raw, out)
        binding_raw = rooted_read(PAYLOAD, "actual_proof_binding.json")
        binding_review_raw = rooted_read(PAYLOAD, "actual_proof_binding_review.json")
        verify_pin(binding_raw, plan["actual_binding"], "Actual proof binding")
        verify_pin(binding_review_raw, plan["actual_binding_review"], "Actual binding review")
        proofs = accepted_proof_readback(binding_raw, binding_review_raw, plan)
        immutable(out / "hosted_plan.json", plan_raw)
        immutable(out / "payload_manifest.json", manifest_raw)
        for row in strict_json(manifest_raw)["files"]:
            immutable(out / "inputs" / relative(row["path"]), rooted_read(HERE, row["path"]))
        dump(out / "preflight_pass.json", {"status": "PASS_FIRST_PROJECTION_CONTROL_PREFLIGHT",
             "input_files": before, "proofs": proofs, "old_unit_controls": "RETAINED_NOT_EXECUTED"})
        command = [sys.executable, "-B", "-E", str(PAYLOAD / "controls.py"),
                   "--output", str(out / "controls"),
                   "--binding", str(PAYLOAD / "actual_proof_binding.json")]
        child_env = {k: os.environ[k] for k in
                     ("PATH", "LANG", "LC_ALL", "TZ", "TMPDIR", "HOME", "LD_LIBRARY_PATH")
                     if k in os.environ}
        report["child_dispatch_attempted"] = True
        dump(out / "child_dispatch.json", {
            "status": "DISPATCHING_FIRST_CONTROL_PROCESS", "command": command,
            "wall_timeout_seconds": MAX_WALL_SECONDS, "token_passed_to_child": False,
            "old_control_program_passed": False, "shell": False})
        with (out / "control_stdout.log").open("xb") as stdout, \
             (out / "control_stderr.log").open("xb") as stderr:
            child_start = time.monotonic()
            child = subprocess.Popen(command, cwd=PAYLOAD, env=child_env,
                                     stdout=stdout, stderr=stderr,
                                     shell=False, start_new_session=True)
            report["control_invocations"] = 1
            dump(out / "child_started.json", {"pid": child.pid, "command": command})
            timed_out = False
            try:
                returncode = child.wait(timeout=MAX_WALL_SECONDS)
            except subprocess.TimeoutExpired:
                timed_out = True
                os.killpg(child.pid, signal.SIGKILL)
                returncode = child.wait()
            child_receipt = {"schema": "p196-first-projection-control-invocation-v1",
                             "returncode": returncode, "timed_out": timed_out,
                             "wall_seconds": time.monotonic()-child_start, "command": command,
                             "control_invocations": 1, "native_queries": 0, "Lean_calls": 0,
                             "checker_calls": 0, "old_controls_repeated": 0}
            dump(out / "control_invocation.json", child_receipt)
        report["invocation"] = child_receipt
        _, after = manifest_readback(plan)
        need(canonical(before) == canonical(after), "Full immutable payload changed")
        report["protected_inputs_before"] = before
        report["protected_inputs_after"] = after
        need(not timed_out and returncode == 0, "First control process did not finish successfully")
        result_raw = read_regular(out / "controls" / "receipt.json")
        result = validate_actual_controls(result_raw, plan, proofs,
                                          digest(binding_raw), digest(binding_review_raw))
        report["original_control_receipt"] = pin_raw(result_raw)
        report["sizes"] = result["sizes"]
        report["status"] = "PASS_FIRST_Z_AND_RC_PROJECTION_CONTROLS_HOSTED"
        report["binding_sha256"] = digest(binding_raw)
        report["binding_review_sha256"] = digest(binding_review_raw)
        code = 0
    except BaseException as error:
        report["status"] = "FAIL_FIRST_Z_AND_RC_PROJECTION_CONTROLS_HOSTED"
        report["error"] = {"type": type(error).__name__, "message": str(error),
                           "traceback": traceback.format_exc()}
        if child is not None and child.poll() is None:
            os.killpg(child.pid, signal.SIGKILL)
            report["interrupted_child_returncode"] = child.wait()
    finally:
        report["wall_seconds"] = time.monotonic()-started
        report["exit_code"] = code
        dump(out / "hosted_execution_report.json", report)
    print(json.dumps({"status": report["status"], "exit_code": code,
                      "control_invocations": report["control_invocations"],
                      "output_directory": str(out)}, sort_keys=True))
    return code

if __name__ == "__main__":
    raise SystemExit(main())
