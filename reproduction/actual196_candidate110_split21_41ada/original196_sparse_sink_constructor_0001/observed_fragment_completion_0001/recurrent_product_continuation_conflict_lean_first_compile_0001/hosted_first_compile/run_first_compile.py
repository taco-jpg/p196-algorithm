#!/usr/bin/env python3
"""Compile the reviewed concrete conflict once, then check the same object and fresh axioms."""
import hashlib, importlib.util, json, os, pathlib, re, shutil, stat, subprocess, sys
sys.dont_write_bytecode = True
WORKSPACE = pathlib.Path("/home/runner/work/p196-algorithm/p196-algorithm")
PACKAGE = WORKSPACE / "reproduction/actual196_candidate110_split21_41ada/original196_sparse_sink_constructor_0001/observed_fragment_completion_0001/recurrent_product_continuation_conflict_lean_first_compile_0001/hosted_first_compile"
ROOT = pathlib.Path("/tmp/p196_original196_recurrent_product_continuation_conflict_0001_first_compile")
OUT = pathlib.Path("/home/runner/work/_temp/p196-original196-recurrent-product-continuation-conflict-0001-first-compile-output")
PROJECT = pathlib.Path("/tmp/p196_original196_recurrent_product_continuation_conflict_0001_first_compile/project/lean")
STAGING = pathlib.Path("/tmp/p196_original196_recurrent_product_continuation_conflict_0001_first_compile_staging")
PLAN_SHA = "8d14a03286d335595605543264f4f485c498494c5154d77095dab7be7c53b649"
SCOPE = "original196-recurrent-product-continuation-conflict-0001-first-compile"
MODULE = "P196.FoldedDFAMonitor.Original196RecurrentProductContinuationConflict0001"
BRANCH = "research/41ada-original196-recurrent-product-continuation-conflict-0001-first-compile"
GATE_HELPER_SHA = "bdabae5371d6a48e90e11c63a13695c72becde5d20b34e6d8a972afbb58067cf"
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")

def need(ok, message):
    if not ok: raise RuntimeError(message)

def typed_equal(actual, expected):
    if type(actual) is not type(expected): return False
    if type(expected) is dict:
        return actual.keys() == expected.keys() and all(typed_equal(actual[k], expected[k]) for k in expected)
    if type(expected) is list:
        return len(actual) == len(expected) and all(typed_equal(a, b) for a, b in zip(actual, expected))
    return actual == expected

def fields(value, expected, label):
    for key, wanted in expected.items():
        need(key in value and typed_equal(value[key], wanted), label + ": " + key)

def sha(path):
    with path.open("rb") as stream: return hashlib.file_digest(stream, "sha256").hexdigest()

def pin(path):
    return {"bytes": path.stat().st_size, "sha256": sha(path)}

def checked(path, expected):
    need(path.is_file() and not path.is_symlink(), "Regular pinned file")
    fields(pin(path), {"bytes": expected["bytes"], "sha256": expected["sha256"]}, "Exact file")
    return path

def read(path, expected_sha=None):
    need(path.is_file() and not path.is_symlink(), "Regular JSON control")
    need(expected_sha is None or sha(path) == expected_sha, "Frozen JSON digest")
    return json.loads(path.read_bytes())

def write(path, value, exclusive=False):
    path.parent.mkdir(parents=True, exist_ok=True)
    if exclusive:
        with path.open("x") as stream:
            json.dump(value, stream, indent=2); stream.write("\n")
            stream.flush(); os.fsync(stream.fileno())
    else:
        tmp = path.with_name(path.name + ".tmp")
        with tmp.open("w") as stream:
            json.dump(value, stream, indent=2); stream.write("\n")
            stream.flush(); os.fsync(stream.fileno())
        os.replace(tmp, path)

def readonly_tree(root):
    need(root.is_dir() and not root.is_symlink(), "Owned regular directory")
    for p in sorted(root.rglob("*"), key=lambda p: len(p.parts), reverse=True):
        need(not p.is_symlink() and (p.is_file() or p.is_dir()), "No special directory entry")
        p.chmod(stat.S_IMODE(p.stat().st_mode) & ~0o222)
    root.chmod(stat.S_IMODE(root.stat().st_mode) & ~0o222)

def actual_environment():
    actual = {"candidate_sha": os.environ.get("GITHUB_SHA"), "run_id": os.environ.get("GITHUB_RUN_ID"),
              "attempt": os.environ.get("GITHUB_RUN_ATTEMPT"), "event": os.environ.get("GITHUB_EVENT_NAME"),
              "branch": os.environ.get("GITHUB_REF_NAME"), "repository": os.environ.get("GITHUB_REPOSITORY"),
              "logical_job": os.environ.get("GITHUB_JOB")}
    need(os.environ.get("GITHUB_ACTIONS") == "true" and
         pathlib.Path(os.environ.get("GITHUB_WORKSPACE", "")) == WORKSPACE and
         pathlib.Path(os.environ.get("RUNNER_TEMP", "")) == OUT.parent,
         "Exact hosted environment")
    fields(actual, {"repository": "taco-jpg/p196-algorithm", "branch": BRANCH,
                   "attempt": "1", "event": "push", "logical_job": "compile-original196-recurrent-product-continuation-conflict"}, "Actual tuple")
    need(type(actual["candidate_sha"]) is str and HEX40.fullmatch(actual["candidate_sha"]) and
         type(actual["run_id"]) is str and actual["run_id"].isdigit() and
         not actual["run_id"].startswith("0"), "Concrete actual candidate and run")
    return actual

def main():
    need(__debug__ and sys.flags.optimize == 0, "Assertions enabled")
    plan = read(PACKAGE / "plan.json", PLAN_SHA)
    gp = PACKAGE / "require_dependency_FULL.py"
    need(gp.is_file() and not gp.is_symlink() and sha(gp) == GATE_HELPER_SHA, "Frozen dependency helper")
    spec = importlib.util.spec_from_file_location("sparse_gate_coordinator", gp)
    gate = importlib.util.module_from_spec(spec); spec.loader.exec_module(gate)
    # The genuine current-context FULL is frozen; review and Root reservation gates still apply.
    admission = gate.verify(PACKAGE, "before_restoration")
    need(plan["execution_ready"] is True and plan["pending_full_dependency_modules"] == [] and
         plan["accepted_imports_at_preparation"] == 24,
         "A newly reviewed immutable final freeze is mandatory")
    actual = actual_environment()
    auth_path = PACKAGE / "Root_compile_reservation.json"
    auth_sha = os.environ.get("P196_ORIGINAL196_RECURRENT_PRODUCT_CONTINUATION_CONFLICT_COMPILE_AUTHORIZATION_SHA256", "")
    need(HEX64.fullmatch(auth_sha) is not None, "Externally anchored current authorization")
    auth = read(auth_path, auth_sha)
    dispatch_path = PACKAGE / "dispatch.json"
    dispatch = read(dispatch_path)
    fields(auth, {"authorized": True, "status": "ROOT_RESERVED_ORIGINAL196_RECURRENT_PRODUCT_CONTINUATION_CONFLICT_FIRST_COMPILE",
                  "scope": SCOPE, "plan_sha256": PLAN_SHA, "module": MODULE,
                  "branch": BRANCH, "dispatch_sha256": sha(dispatch_path),
                  "source_sha256": plan["source"]["sha256"], "source_bytes": 17534,
                  "current_Sink_FULL_sha256": admission["Sink_FULL_sha256"],
                  "new_source_compile_limit": 1, "same_object_kernel_limit": 1,
                  "fresh_axiom_audit_limit": 1, "old_import_compile_limit": 0,
                  "old_import_kernel_replay_limit": 0, "old_scope_reentry": False}, "Root reservation")
    need(HEX40.fullmatch(auth["Root_reservation_commit"]) and
         HEX40.fullmatch(auth["candidate_controls_parent"]), "Real reservation and controls parent")
    fields(dispatch, {"schema": "p196.original196_recurrent_product_continuation_conflict0001.first_compile0001.dispatch.v1",
                      "plan_sha256": PLAN_SHA, "coordinator_sha256": sha(pathlib.Path(__file__)),
                      "source_sha256": plan["source"]["sha256"],
                      "operations_commit": auth["candidate_controls_parent"]}, "Frozen dispatch")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=WORKSPACE, text=True).strip()
    parent = subprocess.check_output(["git", "show", "-s", "--format=%P", "HEAD"], cwd=WORKSPACE, text=True).strip()
    need(head == actual["candidate_sha"] and parent == auth["candidate_controls_parent"],
         "Exact checked-out candidate and sole operations parent")
    controls = dict(plan["frozen_controls"])
    for relative, expected in controls.items(): checked(PACKAGE / relative, expected)
    review_files = {
      "independent_operations": "independent_operations_review.json",
      "independent_decoder": "independent_decoder_source_review.json",
      "Root_operations": "Root_operations_adoption.json"
    }
    for kind, relative in review_files.items():
        rp = PACKAGE / relative
        checked(rp, dispatch["review_records"][kind])
        review = read(rp)
        fields(review, plan["review_contracts"][kind], kind)
        fields(review, plan["review_contracts"]["required_shared_values"], kind)
        need(review["reviewed_commit"] == auth["candidate_controls_parent"], "Exact top-level reviewed_commit")
        need(review["current_Sink_FULL_sha256"] == admission["Sink_FULL_sha256"] and
             review["current_Sink_FULL_commit"] == admission["Sink_FULL_commit"],
             "Reviewed genuine FULL binding")
        controls[relative] = dispatch["review_records"][kind]
    for relative in ("plan.json", "run_first_compile.py", "dispatch.json", "Root_compile_reservation.json",
                     "Root_transport_reservation.json", "transport/transport_plan.json", "source_manifest.json"):
        p = PACKAGE / relative
        need(p.is_file() and not p.is_symlink(), "Exact final candidate control")
        controls[relative] = pin(p)
    fields(dispatch["controls_sha256"], {k: v["sha256"] for k, v in plan["frozen_controls"].items()},
           "All frozen input control hashes")
    need(dispatch["transport_plan_sha256"] == sha(PACKAGE / "transport/transport_plan.json") and
         dispatch["source_manifest_sha256"] == sha(PACKAGE / "source_manifest.json"),
         "Concrete transport and manifest bindings")
    need(not ROOT.exists() and not ROOT.is_symlink() and not OUT.exists() and not OUT.is_symlink() and
         not STAGING.exists() and not STAGING.is_symlink(), "Fresh distinct first-compile runtime")
    ROOT.mkdir(); OUT.mkdir()
    write(OUT / "actual_context.json", actual, exclusive=True)
    write(OUT / "runtime_controls.json",
          {"schema": "p196.original196_recurrent_product_continuation_conflict0001.first_compile0001.runtime_controls.v1",
           "controls": controls, "operations_commit": auth["candidate_controls_parent"],
           "Sink_FULL_commit": admission["Sink_FULL_commit"]}, exclusive=True)
    write(OUT / "operation_claim.json",
          {"schema": "p196.original196_recurrent_product_continuation_conflict0001.first_compile0001.operation_claim.v1",
           "status": "ENTERED_ONCE_NO_RETRY", "actual": actual, "scope": SCOPE,
           "plan_sha256": PLAN_SHA, "authorization_sha256": auth_sha,
           "planned_source_compile": 1, "planned_same_object_kernel": 1, "planned_fresh_axiom_audit": 1,
           "old_import_compiles": 0, "old_import_kernel_replays": 0}, exclusive=True)
    for p in [PACKAGE / relative for relative in controls]:
        p.chmod(stat.S_IMODE(p.stat().st_mode) & ~0o222)
    for relative in ("actual_context.json", "runtime_controls.json", "operation_claim.json"):
        (OUT / relative).chmod(0o444)
    safe_environment_keys = {"PATH", "HOME", "LANG", "LC_ALL", "TMPDIR", "TMP", "TEMP",
                             "GITHUB_ACTIONS", "GITHUB_REPOSITORY", "GITHUB_WORKSPACE",
                             "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
                             "GITHUB_EVENT_NAME", "GITHUB_REF_NAME", "GITHUB_JOB", "RUNNER_TEMP"}
    env = {key: value for key, value in os.environ.items() if key in safe_environment_keys}
    env.update(PYTHONDONTWRITEBYTECODE="1", LEAN_SYSROOT="/tmp/p196_original196_recurrent_product_continuation_conflict_0001_first_compile/toolchain/lean-4.19.0-linux", LEAN_PATH=str(PROJECT), LEAN_NUM_THREADS="1")
    restoration_env = dict(env)
    if os.environ.get("GH_TOKEN"):
        restoration_env["GH_TOKEN"] = os.environ["GH_TOKEN"]
    entered = {"restoration": 0, "source_installation": 0, "source_compile": 0, "official_helper": 0}
    phase = "RESTORATION"; completed = False
    def invoke(relative, arguments, log_name, timeout):
        checked(PACKAGE / relative, plan["frozen_controls"][relative])
        with (OUT / log_name).open("wb") as stream:
            return subprocess.run([sys.executable, str(PACKAGE / relative)] + arguments,
                                  cwd=WORKSPACE, env=(restoration_env if relative == "restore_inputs.py" else env),
                                  stdout=stream, stderr=subprocess.STDOUT,
                                  timeout=timeout).returncode
    def preserve_compile_stage():
        stage = STAGING / "Original196RecurrentProductContinuationConflict0001/attempt_0001"
        if not stage.is_dir(): return
        dest = OUT / "compiler_stage"; dest.mkdir(exist_ok=True)
        for name in ("source.lean.snapshot", "started.json", "compiler.log", "receipt.json", "mirrors.json", "module.olean"):
            src = stage / name
            if not src.exists(): continue
            need(src.is_file() and not src.is_symlink(), "Regular actual compile export")
            if src.stat().st_size > 16 * 1024 * 1024:
                write(OUT / "compiler_object_artifact_only.json",
                      {"schema": "p196.original196_recurrent_product_continuation_conflict0001.first_compile0001.oversize_export.v1",
                       "status": "RETAINED_IN_ALWAYS_UPLOADED_STAGING_ARTIFACT_ONLY_SIZE_BOUND",
                       "path": str(src), **pin(src), "not_copied_to_directory_transport": True})
                continue
            shutil.copyfile(src, dest / name)
            need(pin(src) == pin(dest / name), "Whole actual compiler output copy")
    try:
        (OUT / "restoration").mkdir()
        entered["restoration"] = 1
        need(invoke("restore_inputs.py", ["--package", str(PACKAGE)], "restoration_dispatch.log", 1800) == 0,
             "Restoration helper success")
        phase = "SOURCE_INSTALLATION"
        gate.verify(PACKAGE, "before_source_installation")
        entered["source_installation"] = 1
        need(invoke("install_new_source.py", ["--package", str(PACKAGE)], "source_installation_dispatch.log", 60) == 0,
             "Exact new source installation")
        installation = read(OUT / "source_installation.json")
        need(installation["status"] == "EXACT_NEW_SOURCE_INSTALLED_NO_COMPILER_CALL" and
             installation["source"] == plan["source"] and installation["protected_inputs_unchanged"] is True,
             "Actual installation receipt binding")
        phase = "NEW_SOURCE_COMPILE"
        gate.verify(PACKAGE, "before_compile")
        entered["source_compile"] = 1
        write(OUT / "compiler_invocation.json",
              {"schema": "p196.original196_recurrent_product_continuation_conflict0001.first_compile0001.compiler_invocation.v1",
               "status": "ENTERED_ONCE_NO_RETRY", "actual": actual,
               "module": MODULE, "source": plan["source"], "seconds": 120,
               "old_import_builds": 0, "calls": 1}, exclusive=True)
        compile_rc = invoke("compile_new_module.py", [MODULE, "--group", "Original196RecurrentProductContinuationConflict0001",
                            "--seconds", "120", "--stack-kib", "262144", "--package", str(PACKAGE)],
                            "compile_dispatch.log", 150)
        preserve_compile_stage()
        need(compile_rc == 0, "Compiler helper returned success")
        receipt = read(STAGING / "Original196RecurrentProductContinuationConflict0001/attempt_0001/receipt.json")
        need(receipt["status"] == "COMPILER_SUCCESS" and receipt["returncode"] == 0 and
             receipt["source_sha256"] == plan["source"]["sha256"] and
             receipt["protected_inputs_unchanged"] is True, "Genuine successful current compile")
        phase = "SAME_OBJECT_KERNEL_AND_FRESH_AXIOM_AUDIT"
        entered["official_helper"] = 1
        need(invoke("official/run_same_object.py", ["--package", str(PACKAGE), "--plan-sha256", PLAN_SHA],
                    "official_wrapper_dispatch.log", 240) == 0, "Official wrapper success")
        report = read(OUT / "official_report.json")
        need(report["status"] == "ACTUAL_STAGES_SUCCESS_INDEPENDENT_REVIEW_PENDING" and
             report["actual"] == actual and report["Root_FULL"] is False and
             report["kernel_calls"] == report["fresh_axiom_audit_calls"] == 1,
             "Current actual official evidence remains pending independent review")
        gate.verify(PACKAGE, "after_stages")
        completed = True
        write(OUT / "coordinator_receipt.json",
              {"schema": "p196.original196_recurrent_product_continuation_conflict0001.first_compile0001.coordinator_receipt.v1",
               "status": "ACTUAL_STAGES_SUCCESS_INDEPENDENT_REVIEW_PENDING",
               "actual": actual, "phase": phase, "entered": entered,
               "source": plan["source"], "official_report": pin(OUT / "official_report.json"),
               "Sink_FULL_commit": admission["Sink_FULL_commit"],
               "Root_FULL": False, "successful_sparse_certificate_claimed": False, "P196": "UNRESOLVED"},
              exclusive=True)
    except BaseException as error:
        preserve_compile_stage()
        write(OUT / "coordinator_failure.json",
              {"schema": "p196.original196_recurrent_product_continuation_conflict0001.first_compile0001.coordinator_failure.v1",
               "status": "CURRENT_SCOPE_FAILED_OR_INCOMPLETE", "actual": actual,
               "phase": phase, "entered": entered, "error_class": type(error).__name__,
               "error": str(error)[:4096], "old_import_compiles": 0,
               "old_import_kernel_replays": 0, "source_local_failure_inferred": False,
               "Root_FULL": False, "P196": "UNRESOLVED"}, exclusive=True)
    finally:
        if OUT.is_dir(): readonly_tree(OUT)
    if not completed: raise SystemExit(1)

if __name__ == "__main__":
    main()
