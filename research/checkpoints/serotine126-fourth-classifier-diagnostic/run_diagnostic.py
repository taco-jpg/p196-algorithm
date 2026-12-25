#!/usr/bin/env python3
"""Bounded diagnostic only: zero accepted old builds/replays and no proof acceptance."""
from pathlib import Path, PurePosixPath
import hashlib, importlib.util, json, os, platform, re, resource
import signal, subprocess, sys, time, traceback

sys.dont_write_bytecode = True

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
TEMP = Path(os.environ["RUNNER_TEMP"]).resolve()
ORIGINAL = ROOT / ".diagnostic-original"
ORIGINAL_HEAD = "1e22eaca642e3922b4e740a4547b5f1cb73355d1"
ORIGINAL_PREFIX = "research/checkpoints/serotine95-fourth-producers4-gate"
ORIGINAL_CONTROLLER_SHA = "a3079af2d3d8c944ba6ea222b85419d54ea4b3a89411f517d7a6063bc2ba70f1"
ORIGINAL_SCOPE_SHA = "dad666cb4dc2b260802d73a6b0c761d088ef1c420b0f9f1b9a8e68eb8c4b0056"
BRANCH = "research/serotine95-fourth-classifier-diagnostic-20261224"
WORKFLOW = ".github/workflows/research-serotine95-fourth-classifier-diagnostic.yml"
EVIDENCE = TEMP / "r95-fourth-classifier-diagnostic-evidence"
WORK = TEMP / "r95-fourth-classifier-diagnostic-work"
REQUEST = HERE / "REQUEST.json"
PROGRESS = "r95-fourth-classifier-progress.jsonl"
MODULE = "P196.Actual196NongrowthAdjacency.OuterElevenNineFourthColumnClassifier"
CAP = 8 * 1024**3
CALIBRATION_SECONDS = 15
DIAGNOSTIC_SECONDS = 300
LOG_CAP = 32 * 1024**2
FLAGS = ["-j1", "-DautoImplicit=false", "-DElab.async=false", "-DwarningAsError=true",
         "-DstderrAsMessages=false", "-Dprofiler=true", "-Dprofiler.threshold=10"]

def sha(data):
    return hashlib.sha256(data).hexdigest()

def file_pin(path):
    data = Path(path).read_bytes()
    return {"bytes": len(data), "sha256": sha(data)}

def checked(path, digest, size=None):
    path = Path(path)
    assert path.is_file() and not path.is_symlink(), str(path)
    data = path.read_bytes()
    assert sha(data) == digest, str(path)
    if size is not None:
        assert len(data) == size, str(path)
    return data

def relative(value):
    assert isinstance(value, str) and value
    p = PurePosixPath(value)
    assert not p.is_absolute() and ".." not in p.parts and "\\" not in value
    return Path(*p.parts)

def git(root, *args):
    return subprocess.check_output(["git", "-C", str(root), *args])

def put(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert not path.is_symlink() and path.read_bytes() == data, str(path)
    else:
        with path.open("xb") as out:
            out.write(data)
            out.flush()
            os.fsync(out.fileno())

def record(name, data):
    put(EVIDENCE / relative(name), (json.dumps(data, indent=2, sort_keys=True) + "\n").encode())

def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec and spec.loader
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def request():
    r = json.loads(REQUEST.read_text())
    assert r["status"] == "FROZEN", "diagnostic proposal remains inactive"
    assert r["mode"] == "DIAGNOSTIC_ONLY_NOT_ACCEPTANCE"
    assert r["activation_branch"] == BRANCH
    assert r["classifier_seconds"] == DIAGNOSTIC_SECONDS
    assert r["calibration_seconds"] == CALIBRATION_SECONDS
    assert r["old_native_calls"] == 0 and r["new_replays"] == 0
    assert r["new_audits"] == 0 and r["accepted_modules"] == []
    assert r["original_head"] == ORIGINAL_HEAD
    for name in ("activation_base", "source_snapshot"):
        assert re.fullmatch("[0-9a-f]{40}", r[name] or ""), name
    assert isinstance(r["root_control_review"], dict), "genuine root review required"
    return r

def preflight():
    r = request()
    assert platform.system() == "Linux"
    assert os.environ.get("GITHUB_ACTIONS") == "true"
    assert os.environ.get("GITHUB_REPOSITORY") == "taco-jpg/p196-algorithm"
    assert os.environ.get("GITHUB_EVENT_NAME") == "push"
    assert os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
    assert os.environ.get("GITHUB_RUN_ATTEMPT") == "1"
    assert os.environ.get("GITHUB_SHA") == git(ROOT, "rev-parse", "HEAD").decode().strip()
    assert git(ROOT, "merge-base", "--is-ancestor", r["activation_base"], "HEAD") == b""
    assert git(ROOT, "diff", "--exit-code", r["activation_base"], "--", "lean", "tools") == b""
    changed = set(git(ROOT, "diff", "--name-only", r["activation_base"], "HEAD").decode().splitlines())
    assert changed == {str(REQUEST.relative_to(ROOT)), WORKFLOW}
    assert (ROOT / WORKFLOW).read_bytes() == (HERE / "research-serotine95-fourth-classifier-diagnostic.yml.txt").read_bytes()
    for path, pin in r["files"].items():
        data = checked(HERE / relative(path), pin["sha256"], pin["bytes"])
        origin = r["source_snapshot"] + ":" + str((HERE / relative(path)).relative_to(ROOT))
        assert git(ROOT, "show", origin) == data
    review = r["root_control_review"]
    data = checked(HERE / relative(review["local_file"]), review["sha256"], review["bytes"])
    assert re.fullmatch("[0-9a-f]{40}", review["commit"])
    assert git(ROOT, "show", review["commit"] + ":" + str(relative(review["path"]))) == data
    review_data = json.loads(data)
    assert review_data["status"] == "PASS"
    assert review_data["checks_failed"] == 0 and review_data["blockers"] == []
    assert git(ORIGINAL, "rev-parse", "HEAD").decode().strip() == ORIGINAL_HEAD
    assert git(ORIGINAL, "status", "--porcelain", "--untracked-files=no") == b""
    controller = ORIGINAL / ORIGINAL_PREFIX / "prepare_fourth_producers4_gate.py"
    checked(controller, ORIGINAL_CONTROLLER_SHA, 76284)
    checked(ORIGINAL / ORIGINAL_PREFIX / "scope.json", ORIGINAL_SCOPE_SHA, 15038)
    instrumenter = load_module("r95_diagnostic_instrumentation", HERE / "verify_instrumentation.py")
    validation = instrumenter.verify()
    baseline = load_module("r95_original_restoration_only", controller)
    # These are historical-file checks, not a spoofed invocation of its old preflight.
    for p in baseline.CONTROL_FILES:
        actual = baseline.HERE / relative(p)
        assert actual.read_bytes() == git(ORIGINAL, "show", ORIGINAL_HEAD + ":" + str(actual.relative_to(ORIGINAL)))
    for p in baseline.CONTROL_PATHS:
        assert (ORIGINAL / p).read_bytes() == git(ORIGINAL, "show", ORIGINAL_HEAD + ":" + p)
    baseline.check(baseline.CLOSURE, baseline.CLOSURE_SHA, 4268)
    baseline.check(baseline.HERE / "original_provider.py", baseline.PROVIDER_SHA, 21943)
    baseline.check(ORIGINAL / "tools/verify.py", baseline.VERIFIER_SHA)
    scope = baseline.load_scope()
    assert scope["targets"][0]["source_sha256"] == instrumenter.ORIGINAL_SHA
    assert scope["targets"][0]["module"] == MODULE
    assert checked(ORIGINAL / scope["targets"][0]["source_path"], instrumenter.ORIGINAL_SHA, 111080) == (
        HERE / "original/OuterElevenNineFourthColumnClassifier.lean.txt").read_bytes()
    assert baseline.FLAGS == FLAGS[:4] and baseline.BUDGET == 1200 and baseline.CAP == CAP
    assert len(baseline.EXPECTED_OLD_MODULES) == 7
    record("static-validation.json", validation)
    record("request.actual.json", r)
    record("original-case-binding.json", {
        "original_head": ORIGINAL_HEAD, "original_run_id": 51781628547,
        "original_job_id": 160082207489, "original_scope": file_pin(baseline.SCOPE),
        "original_controller": file_pin(controller),
        "original_case_native_invoked": False, "baseline_preflight_invoked": False,
        "accepted_modules": [], "new_control_review": review})
    return r, baseline, scope

def prepare():
    r, b, scope = preflight()
    b.WORK.mkdir(exist_ok=False)
    b.CONTEXT.mkdir()
    closure = json.loads(b.CLOSURE.read_text())
    intake = json.loads(b.INTAKE.read_text())
    old = b.restore_original_imports(closure, intake)
    assert set(old) == {b.FOUNDATION, b.PREFIX}
    old[b.ALIGNMENT] = b.restore_accepted_alignment(scope, closure, old)
    for spec in b.additional_specs(scope):
        old[spec["expected"]["module"]] = b.restore_additional_module(spec, closure, old)
    assert list(old) == b.EXPECTED_OLD_MODULES
    provider = b.provider_module()
    config = {"archives": closure["providers"], "runtime": closure["runtime"]}
    assert set(config["archives"]) == {"runtime"}
    token = os.environ.get("GITHUB_TOKEN", "")
    assert token, "original read-only runtime provider token required"
    inputs = provider.Inputs(config, b.ROOT, b.WORK / "inputs", token)
    complete = False
    try:
        runtime = provider.restore_runtime(inputs, b.WORK)
        toolchain = {}
        for role, item in closure["toolchain"].items():
            path = runtime / relative(closure["runtime"][role + "_path"])
            b.check(path, item["sha256"])
            toolchain[role] = {"path": str(path), **file_pin(path)}
        standard = []
        for item in closure["standard_imports"]:
            path = runtime / "runtime/toolchain/lib/lean" / b.module_path(item["module"], ".olean")
            b.check(path, item["sha256"])
            standard.append({"module": item["module"], "path": str(path), **file_pin(path)})
        dependencies = {}
        for name, item in old.items():
            source = b.CONTEXT / b.module_path(name, ".lean")
            obj = b.CONTEXT / b.module_path(name, ".olean")
            assert file_pin(source)["sha256"] == item["source_sha256"]
            assert file_pin(obj)["sha256"] == item["object_sha256"]
            dependencies[name] = {"source": {"path": str(source), **file_pin(source)},
                                  "object": {"path": str(obj), **file_pin(obj)}}
        assert len(dependencies) == 7
        expected = {Path(v[role]["path"]).resolve()
                    for v in dependencies.values() for role in ("source", "object")}
        actual = {p.resolve() for p in b.CONTEXT.rglob("*") if p.is_file()}
        assert actual == expected and len(actual) == 14
        assert not list(b.CONTEXT.rglob("*.trace"))
        assert not list(b.CONTEXT.rglob("kernel-replay-ok.json"))
        record("restored-context.json", {
            "status": "ORIGINAL_ACCEPTED_INPUTS_RESTORED_DIAGNOSTIC_ONLY",
            "head": git(ROOT, "rev-parse", "HEAD").decode().strip(),
            "request_sha256": file_pin(REQUEST)["sha256"],
            "original_head": ORIGINAL_HEAD, "context": str(b.CONTEXT),
            "dependencies": dependencies, "toolchain": toolchain, "standard_imports": standard,
            "minimal_project_closure": [b.FOUNDATION, b.SIX_SUPPORT],
            "direct_project_imports": [b.SIX_SUPPORT],
            "unused_but_unchanged_context": [m for m in b.EXPECTED_OLD_MODULES if m not in (b.FOUNDATION, b.SIX_SUPPORT)],
            "old_source_object_files": 14, "old_native_calls": 0,
            "old_builds": 0, "old_replays": 0, "new_tool_builds": 0,
            "accepted_modules": [], "original_restorer_functions_unchanged": True})
        # Preserve restoration metadata only. No old binary payload is repacked.
        for path in sorted(b.EVIDENCE.rglob("*.json")):
            if path.stat().st_size <= 8 * 1024**2:
                put(EVIDENCE / "restoration-metadata" / path.relative_to(b.EVIDENCE), path.read_bytes())
        complete = True
    finally:
        record("runtime-provider.actual.json", {
            "complete": complete, "records": inputs.records,
            "provider_sha256": b.PROVIDER_SHA, "native_invocations": 0})

def restored():
    bound = json.loads((EVIDENCE / "restored-context.json").read_text())
    assert bound["status"] == "ORIGINAL_ACCEPTED_INPUTS_RESTORED_DIAGNOSTIC_ONLY"
    assert bound["head"] == git(ROOT, "rev-parse", "HEAD").decode().strip()
    assert bound["request_sha256"] == file_pin(REQUEST)["sha256"]
    assert bound["original_head"] == ORIGINAL_HEAD
    assert len(bound["dependencies"]) == 7 and bound["old_source_object_files"] == 14
    for item in bound["dependencies"].values():
        for role in ("source", "object"):
            pin = item[role]
            checked(pin["path"], pin["sha256"], pin["bytes"])
    for pin in list(bound["toolchain"].values()) + bound["standard_imports"]:
        checked(pin["path"], pin["sha256"], pin["bytes"])
    context = Path(bound["context"])
    assert context.resolve().is_relative_to(TEMP)
    expected_files = {Path(v[role]["path"]).resolve() for v in bound["dependencies"].values() for role in ("source", "object")}
    assert {p.resolve() for p in context.rglob("*") if p.is_file()} == expected_files
    assert not list(context.rglob("*.trace"))
    assert not list(context.rglob("kernel-replay-ok.json"))
    return bound

def observations(path):
    mapping = json.loads((HERE / "DECLARATION_MAP_AND_INSERTIONS.json").read_text())
    by_id = {d["id"]: {k: d[k] for k in ("id", "kind", "name", "line")} for d in mapping["decls"]}
    result = {"status": "NO_BOUNDARY_OBSERVED", "raw_lines": 0,
              "last_started_declaration": None, "last_completed_declaration_boundary": None,
              "open_declaration_at_termination": None, "completed_boundary_intervals": [],
              "file_complete_marker": False, "malformed_lines": [],
              "not_a_proof_acceptance": True}
    if not path.is_file():
        return result
    lines = path.read_text().splitlines()
    active = None
    active_since = None
    previous_time = None
    next_id = 0
    for line in lines:
        result["raw_lines"] += 1
        parts = line.split("|")
        if len(parts) != 5 or parts[0] != "R95_DAG_BOUNDARY" or not parts[1].isdigit():
            result["malformed_lines"].append(line)
            continue
        now, completed, started, phase = int(parts[1]), parts[2], parts[3], parts[4]
        assert previous_time is None or now >= previous_time, "nonmonotone marker clock"
        previous_time = now
        if phase == "IMPORTS_COMPLETE":
            assert completed == started == "-" and active is None and next_id == 0
            result["status"] = "IMPORTS_COMPLETE_OBSERVED"
            continue
        assert phase in ("DECLARATION_BOUNDARY", "FILE_COMPLETE")
        if completed != "-":
            assert completed == active and completed in by_id
            entry = {**by_id[completed], "elapsed_seconds": (now - active_since) / 1e9,
                     "meaning": "boundary-to-boundary interval including instrumentation overhead"}
            result["completed_boundary_intervals"].append(entry)
            result["last_completed_declaration_boundary"] = by_id[completed]
            active = None
            active_since = None
        else:
            assert active is None
        if started != "-":
            assert started == str(next_id).zfill(3) and started in by_id
            next_id += 1
            active = started
            active_since = now
            result["last_started_declaration"] = by_id[started]
        if phase == "FILE_COMPLETE":
            assert started == "-" and next_id == 335
            result["file_complete_marker"] = True
        result["status"] = "BOUNDARIES_OBSERVED"
    result["open_declaration_at_termination"] = by_id.get(active)
    result["longest_completed_boundary_intervals"] = sorted(
        result["completed_boundary_intervals"], key=lambda x: x["elapsed_seconds"], reverse=True)[:20]
    result["caution"] = ("A returned boundary does not establish kernel acceptance after recovered errors. "
                         "An absent ending boundary identifies an unfinished source region, not its internal cause.")
    return result

def limits(seconds):
    resource.setrlimit(resource.RLIMIT_AS, (CAP, CAP))
    resource.setrlimit(resource.RLIMIT_CPU, (seconds + 1, seconds + 1))
    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

def run_one(label, command, cwd, env, seconds):
    log = EVIDENCE / (label + ".log")
    progress = cwd / PROGRESS
    record(label + ".started.json", {
        "mode": "DIAGNOSTIC_ONLY_NOT_ACCEPTANCE", "command": command, "cwd": str(cwd),
        "environment": env, "wall_ceiling_seconds": seconds,
        "cpu_affinity": sorted(os.sched_getaffinity(0)), "address_space_limit_bytes": CAP,
        "started_at_epoch": time.time(), "old_native_calls": 0, "accepted_modules": []})
    proc = None
    started = time.monotonic()
    reason = None
    interrupted = False
    shown = 0
    handlers = {}
    def kill():
        if proc is not None and proc.poll() is None:
            try:
                os.killpg(proc.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
    def interrupt(signum, _frame):
        nonlocal interrupted, reason
        interrupted = True
        reason = "outer_signal_" + str(signum)
        kill()
        raise InterruptedError("diagnostic interrupted")
    try:
        with log.open("xb") as output:
            proc = subprocess.Popen(command, cwd=cwd, env=env, stdout=output,
                stderr=subprocess.STDOUT, start_new_session=True,
                preexec_fn=lambda: limits(seconds))
            handlers = {sig: signal.getsignal(sig) for sig in (signal.SIGTERM, signal.SIGINT)}
            for sig in handlers:
                signal.signal(sig, interrupt)
            while proc.poll() is None:
                if time.monotonic() - started >= seconds:
                    reason = "diagnostic_wall_ceiling"
                    kill()
                    break
                if log.stat().st_size > LOG_CAP or (progress.exists() and progress.stat().st_size > 1024**2):
                    reason = "diagnostic_output_ceiling"
                    kill()
                    break
                if progress.is_file():
                    complete_lines = progress.read_text().splitlines(keepends=True)
                    while shown < len(complete_lines) and complete_lines[shown].endswith("\n"):
                        print(complete_lines[shown].rstrip("\n"), flush=True)
                        shown += 1
                time.sleep(0.2)
            proc.wait()
            output.flush()
            os.fsync(output.fileno())
    except BaseException as error:
        reason = reason or ("controller_" + type(error).__name__)
        kill()
        if proc is not None:
            proc.wait()
    finally:
        kill()
        if proc is not None:
            proc.wait()
        for sig, handler in handlers.items():
            signal.signal(sig, handler)
    if progress.is_file():
        put(EVIDENCE / (label + ".progress.jsonl"), progress.read_bytes())
    receipt = {
        "status": "DIAGNOSTIC_PROCESS_OBSERVED", "mode": "DIAGNOSTIC_ONLY_NOT_ACCEPTANCE",
        "command": command, "returncode": None if proc is None else proc.returncode,
        "termination_reason": reason, "interrupted": interrupted,
        "elapsed_seconds": time.monotonic() - started,
        "wall_ceiling_seconds": seconds, "log": file_pin(log) if log.is_file() else None,
        "progress": file_pin(progress) if progress.is_file() else None,
        "old_native_calls": 0, "official_replays": 0, "imported_type_audits": 0,
        "accepted_modules": [], "native_object_acceptance": False}
    record(label + ".result.json", receipt)
    return receipt

def execute():
    _r, _b, _scope = preflight()
    assert len(os.sched_getaffinity(0)) == 1
    assert os.environ.get("LEAN_NUM_THREADS") == "1"
    assert 0 < resource.getrlimit(resource.RLIMIT_AS)[0] <= CAP
    assert 0 < resource.getrlimit(resource.RLIMIT_CPU)[0] <= 360
    bound = restored()
    lean = Path(bound["toolchain"]["lean"]["path"])
    env = {"LEAN_PATH": bound["context"], "LEAN_SYSROOT": str(lean.parent.parent),
           "PATH": str(lean.parent) + os.pathsep + os.defpath, "LC_ALL": "C",
           "LEAN_NUM_THREADS": "1", "KERNEL_REPLAY_JOBS": "1", "KERNEL_REPLAY_BATCH_SIZE": "1",
           "TMPDIR": str(TEMP)}
    if os.environ.get("RUNNER_TRACKING_ID"):
        env["RUNNER_TRACKING_ID"] = os.environ["RUNNER_TRACKING_ID"]
    WORK.mkdir(exist_ok=False)
    calibration = WORK / "calibration"
    calibration.mkdir()
    smoke = HERE / "sources/MarkerCalibration.lean.txt"
    put(calibration / "MarkerCalibration.lean", smoke.read_bytes())
    first = run_one("marker-calibration", [str(lean), *FLAGS, "MarkerCalibration.lean"],
                    calibration, env, CALIBRATION_SECONDS)
    assert first["returncode"] == 0 and first["termination_reason"] is None, "marker calibration failed"
    raw_markers = (calibration / PROGRESS).read_text().splitlines()
    assert len(raw_markers) == 2
    assert raw_markers[0].endswith("|-|-|SMOKE_BEGIN")
    assert raw_markers[1].endswith("|-|-|SMOKE_COMPLETE")
    assert all(re.fullmatch(r"R95_DAG_BOUNDARY\|[0-9]+\|-\|-\|SMOKE_(BEGIN|COMPLETE)", x) for x in raw_markers)
    assert not list(calibration.rglob("*.olean"))
    restored()
    overlay = WORK / "classifier"
    overlay.mkdir()
    relative_source = Path(*MODULE.split(".")).with_suffix(".lean")
    source = HERE / "sources/OuterElevenNineFourthColumnClassifier.diagnostic.lean.txt"
    put(overlay / relative_source, source.read_bytes())
    put(EVIDENCE / "instrumented-input.lean.txt", source.read_bytes())
    second = run_one("classifier-diagnostic", [str(lean), *FLAGS, str(relative_source)],
                     overlay, env, DIAGNOSTIC_SECONDS)
    observed = observations(overlay / PROGRESS)
    record("declaration-observations.json", observed)
    assert observed["malformed_lines"] == [], "malformed diagnostic markers retained"
    assert not list(overlay.rglob("*.olean")), "unexpected diagnostic object retained, never accepted"
    restored()
    result = {"status": "BOUNDED_DIAGNOSTIC_RECORDED_NOT_ACCEPTANCE",
              "classifier_process": second, "calibration_process": first,
              "observations": observed, "old_inputs_unchanged": True,
              "calibration_invocations": 1, "classifier_invocations": 1,
              "old_native_calls": 0, "new_replays": 0, "new_audits": 0,
              "accepted_modules": [], "measured_cause": None,
              "caution": "Last-started and last-returned boundaries are observations, not an inferred internal cause."}
    record("diagnostic-result.json", result)
    print("R95_DAG_DIAGNOSTIC_RESULT " + json.dumps({
        "status": result["status"], "returncode": second["returncode"],
        "termination_reason": second["termination_reason"],
        "last_started_declaration": observed["last_started_declaration"],
        "last_completed_declaration_boundary": observed["last_completed_declaration_boundary"],
        "open_declaration_at_termination": observed["open_declaration_at_termination"],
        "accepted_modules": []}), flush=True)

def collect():
    EVIDENCE.mkdir(parents=True, exist_ok=True)
    entries = {}
    for path in sorted(EVIDENCE.rglob("*")):
        if path.is_file() and not path.is_symlink() and path.name != "FILES.json":
            entries[str(path.relative_to(EVIDENCE))] = file_pin(path)
    record("FILES.json", {"status": "DIAGNOSTIC_EVIDENCE_ONLY",
           "files": entries, "accepted_modules": [], "original_artifacts_repacked": False})
    print("R95_DAG_DIAGNOSTIC_EVIDENCE " + str(EVIDENCE), flush=True)

def main():
    assert len(sys.argv) == 2 and sys.argv[1] in {"preflight", "prepare", "execute", "collect"}
    action = sys.argv[1]
    EVIDENCE.mkdir(parents=True, exist_ok=True)
    try:
        {"preflight": preflight, "prepare": prepare, "execute": execute, "collect": collect}[action]()
    except BaseException as error:
        frames = [{"file": t.filename, "line": t.lineno, "function": t.name}
                  for t in traceback.extract_tb(error.__traceback__)]
        record(action + ".failure.json", {"status": "DIAGNOSTIC_CONTROLLER_FAILURE",
               "error_class": type(error).__name__, "frames": frames,
               "exception_values_omitted": True, "accepted_modules": []})
        print("R95_DAG_DIAGNOSTIC_FAILURE " + type(error).__name__, flush=True)
        return 1
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
