import time
ENTRY_MONOTONIC_NS = time.monotonic_ns()
ENTRY_UNIX_NS = time.time_ns()
from pathlib import Path
from decimal import Decimal
import hashlib, json, os, resource, signal, stat, subprocess, sys

ROOT = Path(__file__).resolve().parent
CONFIG = ROOT / "CONTROL_INPUTS.json"
AUTHORITY = ROOT / "ROOT_DIAGNOSTIC_AUTHORITY.json"
PUBLICATION = ROOT / "PRELAUNCH_PUBLICATION.json"
LEDGER = ROOT / "PRIOR_BUDGET_LEDGER.json"
ATTEMPT = ROOT / "attempt_one"
TASK_ID = "p196-f86-original17-same-witness-six-high100-attachment"
PRIOR = Decimal("1177.128410577997596")
RESIDUAL = Decimal("22.871589422002404")
RESERVATION = Decimal("20")
CEILING = Decimal("1200")
SECOND = 1000000000

class BudgetInterrupted(Exception):
    pass

def clock():
    return {"monotonic_ns": time.monotonic_ns(), "unix_ns": time.time_ns()}

def require_time(deadline_ns):
    if time.monotonic_ns() >= deadline_ns:
        raise BudgetInterrupted("Absolute diagnostic deadline reached")

def fingerprint(path, deadline_ns=None):
    p = Path(path)
    before = p.stat()
    assert stat.S_ISREG(before.st_mode), str(p)
    n = before.st_size
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(n).encode() + b"\0")
    with p.open("rb") as f:
        while True:
            if deadline_ns is not None:
                require_time(deadline_ns)
            b = f.read(1048576)
            if not b:
                break
            sha.update(b)
            git.update(b)
    after = p.stat()
    assert (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) == (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns), str(p)
    return {"bytes": n, "sha256": sha.hexdigest(), "git_blob_sha1": git.hexdigest(), "mode": "100644"}

def exact(path, binding, deadline_ns=None, permissions=None):
    assert fingerprint(path, deadline_ns) == binding, str(path)
    if permissions is not None:
        assert Path(path).stat().st_mode & 0o777 == permissions, str(path)

def read_json(path):
    return json.loads(Path(path).read_text())

def durable_json(path, value, exclusive=False):
    p = Path(path)
    tmp = p.with_name(p.name + ".tmp")
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
    raw = (json.dumps(value, indent=2) + "\n").encode()
    if exclusive:
        fd = os.open(str(p), flags, 0o600)
    else:
        fd = os.open(str(tmp), flags, 0o600)
    try:
        with os.fdopen(fd, "wb", closefd=False) as f:
            f.write(raw)
            f.flush()
            os.fsync(fd)
    finally:
        os.close(fd)
    if not exclusive:
        os.replace(tmp, p)
        dfd = os.open(str(p.parent), os.O_DIRECTORY)
        try:
            os.fsync(dfd)
        finally:
            os.close(dfd)

def verify_control(deadline_ns):
    config = read_json(CONFIG)
    authority = read_json(AUTHORITY)
    publication = read_json(PUBLICATION)
    ledger = read_json(LEDGER)
    task = authority["task"]
    assert authority["diagnostic_enabled"] is True
    assert authority["root_current_review_complete"] is True
    assert authority["manager365_coordination_complete"] is True
    assert authority["root_external_completion_receipt_required"] is True
    assert authority["external_twenty_second_deadline_required"] is True
    assert authority["agent"] == 468 and authority["fence"] == 3
    assert task["taskId"] == TASK_ID and task["agentNumber"] == 468
    assert task["owner"] == "bowen" and task["fence"] == 3 and task["status"] == "active"
    assert task["expiresAt"] > time.time_ns() // 1000000
    assert authority["new_lean_processes_allowed"] == 1
    assert authority["source_compile_allowed"] is False and authority["official_replay_allowed"] is False
    assert authority["canonical_admission_allowed"] is False
    assert authority["wrapper_reservation_seconds"] == "20"
    assert authority["child_max_wall_cpu_seconds"] == "8"
    assert authority["prior_consumed_seconds"] == str(PRIOR)
    assert authority["remaining_before_seconds"] == str(RESIDUAL)
    assert Decimal(ledger["prior_consumed_seconds"]) == PRIOR
    assert Decimal(ledger["remaining_seconds"]) == RESIDUAL
    assert PRIOR + RESIDUAL == CEILING and PRIOR + RESERVATION < CEILING
    assert ledger["cost_reset"] is False
    assert publication["status"] == "PASS_COMPLETE_ENABLED_PRELAUNCH_READBACK"
    assert publication["commit"]
    for field, name in [("controller", "DIAGNOSTIC_CONTROLLER.py"), ("inputs", "CONTROL_INPUTS.json"),
                        ("authority", "ROOT_DIAGNOSTIC_AUTHORITY.json"), ("ledger", "PRIOR_BUDGET_LEDGER.json"),
                        ("accounting", "ACCOUNTING_DEFINITION.json")]:
        exact(ROOT / name, publication[field], deadline_ns)
    for field in ["controller", "inputs", "ledger", "accounting"]:
        assert authority[field] == publication[field]
    assert config["diagnostic"]["binding"]["sha256"] == "3e7a1a70ea647aab1d0cbad394c6efcdf2c35c438eea53c22f564a22f1b65f43"
    assert config["input_map"]["binding"]["sha256"] == "ddd968320f56892bb3d273b3c72521f3b49d924627890ad50f4d93782aae0ab3"
    assert config["counts"] == {"accepted_objects": 235, "preexisting_target_objects": 1, "standard_objects": 1471, "runtime_files": 5, "markers": 81}
    assert config["resources"] == {"cpu": 1, "cpus": 1, "memory_bytes": 8589934592, "stack_bytes": 67108864, "log_bytes": 67108864, "cpu_seconds": 8}
    assert 1 in os.sched_getaffinity(0)
    return config, authority, publication, ledger

def load_and_check_inputs(config, deadline_ns):
    exact(config["input_map"]["path"], config["input_map"]["binding"], deadline_ns)
    inputs = read_json(config["input_map"]["path"])
    assert len(inputs["objects"]) == 235 and len(inputs["preexisting_objects"]) == 1
    assert len(inputs["runtime_and_standard"]) == 1476
    assert sum(x["kind"] == "standard" for x in inputs["runtime_and_standard"]) == 1471
    assert sum(x["kind"] == "runtime" for x in inputs["runtime_and_standard"]) == 5
    assert inputs["search_path"] == config["search_path"]
    assert inputs["selected_audit"]["binding"] == config["factored_audit"]["binding"]
    return inputs

def full_snapshot(config, inputs, deadline_ns):
    start = clock()
    count = 0
    for x in inputs["objects"]:
        exact(x["path"], x["binding"], deadline_ns, x["permissions"])
        count += 1
    for x in inputs["preexisting_objects"].values():
        exact(x["path"], x["binding"], deadline_ns, x["permissions"])
        count += 1
    for x in inputs["runtime_and_standard"]:
        exact(x["path"], {k: x[k] for k in ["bytes", "sha256", "git_blob_sha1", "mode"]}, deadline_ns, x["permissions"])
    for x in inputs["sources"].values():
        exact(x["path"], x["binding"], deadline_ns)
    exact(inputs["selected_audit"]["path"], inputs["selected_audit"]["binding"], deadline_ns)
    for x in config["frozen_references"]:
        exact(x["path"], x["binding"], deadline_ns)
    return {"begin": start, "end": clock(), "accepted_objects": 235, "preexisting_target_objects": 1,
            "actual_object_paths": count, "standard_objects": 1471, "runtime_files": 5,
            "all_declared_source_audit_history_and_marker_bytes_exact": True, "complete": True}

def resource_limits():
    os.sched_setaffinity(0, {1})
    resource.setrlimit(resource.RLIMIT_AS, (8589934592, 8589934592))
    resource.setrlimit(resource.RLIMIT_STACK, (67108864, 67108864))
    resource.setrlimit(resource.RLIMIT_FSIZE, (67108864, 67108864))
    resource.setrlimit(resource.RLIMIT_CPU, (8, 8))
    assert stat.S_ISREG(os.fstat(1).st_mode)
    return {"affinity": sorted(os.sched_getaffinity(0)),
            "memory": list(resource.getrlimit(resource.RLIMIT_AS)),
            "stack": list(resource.getrlimit(resource.RLIMIT_STACK)),
            "file_bytes": list(resource.getrlimit(resource.RLIMIT_FSIZE)),
            "cpu": list(resource.getrlimit(resource.RLIMIT_CPU))}

def worker(start_ns, token):
    internal = read_json(ATTEMPT / "INTERNAL_TOKEN.json")
    assert internal["token"] == token and internal["start_monotonic_ns"] == start_ns
    assert internal["parent_pid"] == os.getppid()
    assert not (ATTEMPT / "WORKER_RESULT.json").exists()
    os.sched_setaffinity(0, {1})
    work_deadline = start_ns + 18 * SECOND
    precheck_deadline = start_ns + 10 * SECOND
    config = None
    inputs = None
    process = None
    result = {"schema": 1, "status": "DIAGNOSTIC_INCOMPLETE", "entry": clock(), "start_monotonic_ns": start_ns,
              "source_compile_repeats": 0, "official_replay_repeats": 0, "new_lean_launch_attempts": 0,
              "new_lean_processes_started": 0, "native_acceptance": False, "canonical_admission": False,
              "precheck_complete": False, "postcheck_complete": False, "timeout_cause": "UNESTABLISHED",
              "target_object_accepted": False, "P196": "UNDECIDED"}
    before = resource.getrusage(resource.RUSAGE_CHILDREN)
    try:
        config, authority, publication, ledger = verify_control(precheck_deadline)
        inputs = load_and_check_inputs(config, precheck_deadline)
        result["precheck"] = full_snapshot(config, inputs, precheck_deadline)
        result["precheck_complete"] = True
        now = time.monotonic_ns()
        window_ns = min(8 * SECOND, start_ns + 12 * SECOND - now)
        result["proposed_child_window_ns"] = window_ns
        if window_ns < 2 * SECOND:
            raise BudgetInterrupted("Fewer than two seconds remain after reserving eight seconds for cleanup, postchecks and closure")
        assert authority["task"]["expiresAt"] > time.time_ns() // 1000000
        markers = Path(config["markers_directory"])
        assert not markers.exists(), "Existing marker directory is never cleared or reused"
        markers.mkdir()
        result["marker_directory_created"] = True
        child_deadline = now + window_ns
        result["child_launch_begin"] = clock()
        result["child_deadline_monotonic_ns"] = child_deadline
        result["new_lean_launch_attempts"] = 1
        durable_json(ATTEMPT / "WORKER_PROGRESS.json", result)
        logfd = os.open(str(ATTEMPT / "DIAGNOSTIC.log"), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        try:
            def setup_child():
                # The inherited absolute timer covers fork/exec setup as well as Lean.
                signal.signal(signal.SIGALRM, signal.SIG_DFL)
                remaining_ns = child_deadline - time.monotonic_ns()
                if remaining_ns <= 0:
                    os._exit(124)
                signal.setitimer(signal.ITIMER_REAL, remaining_ns / SECOND)
                resources = resource_limits()
                durable_json(ATTEMPT / "CHILD_RESOURCES.json", resources, exclusive=True)
                if time.monotonic_ns() >= child_deadline:
                    os._exit(124)
            assert config["command"][-1] == config["diagnostic"]["path"] and "-o" not in config["command"]
            env = dict(os.environ)
            env.update(config["search_path"])
            require_time(precheck_deadline)
            launch_now_ns = time.monotonic_ns()
            remaining_ns = child_deadline - launch_now_ns
            if remaining_ns < 2 * SECOND:
                raise BudgetInterrupted("Setup exhausted the reserved minimum child window; no Lean spawn")
            assert authority["task"]["expiresAt"] > time.time_ns() // 1000000
            result["immediate_pre_spawn_monotonic_ns"] = launch_now_ns
            result["effective_child_window_ns"] = remaining_ns
            require_time(child_deadline)
            process = subprocess.Popen(config["command"], cwd=config["cwd"], env=env,
                                       stdout=logfd, stderr=subprocess.STDOUT, close_fds=True,
                                       preexec_fn=setup_child)
            result["new_lean_processes_started"] = 1
            result["child_pid"] = process.pid
            result["child_launch_end"] = clock()
            require_time(child_deadline)
            try:
                code = process.wait(timeout=max(0.001, (child_deadline - time.monotonic_ns()) / SECOND))
                result["child_timed_out"] = False
            except subprocess.TimeoutExpired:
                result["child_timed_out"] = True
                result["cancellation_begin"] = clock()
                process.kill()
                code = process.wait(timeout=max(0.001, min(1, (work_deadline - time.monotonic_ns()) / SECOND)))
                result["cancellation_end"] = clock()
            result["child_returncode"] = code
            result["child_wait_end"] = clock()
            result["child_reaped"] = process.returncode is not None
        finally:
            os.close(logfd)
    except BaseException as exc:
        result["error"] = {"type": type(exc).__name__, "message": str(exc)}
    finally:
        if process is not None and process.poll() is None:
            result["cleanup_begin"] = clock()
            process.kill()
            try:
                process.wait(timeout=max(0.001, min(1, (work_deadline - time.monotonic_ns()) / SECOND)))
                result["child_reaped"] = True
            except subprocess.TimeoutExpired:
                result["child_reaped"] = False
            result["cleanup_end"] = clock()
        if config is not None and inputs is not None:
            try:
                result["postcheck"] = full_snapshot(config, inputs, work_deadline)
                result["postcheck_complete"] = True
            except BaseException as exc:
                result["postcheck_error"] = {"type": type(exc).__name__, "message": str(exc)}
        after = resource.getrusage(resource.RUSAGE_CHILDREN)
        result["child_cpu_delta"] = {"user_seconds": after.ru_utime - before.ru_utime, "system_seconds": after.ru_stime - before.ru_stime}
        result["worker_closure_begin"] = clock()
        if result.get("child_returncode") == 0 and result.get("child_reaped") is True and not result.get("child_timed_out") and result["precheck_complete"] and result["postcheck_complete"] and "error" not in result and time.monotonic_ns() < work_deadline:
            result["status"] = "DIAGNOSTIC_CHILD_COMPLETED_NOT_ACCEPTED"
        durable_json(ATTEMPT / "WORKER_RESULT.json", result)
        durable_json(ATTEMPT / "WORKER_RECEIPT_WRITE_FINISHED.json", {"finished": clock(), "deadline_monotonic_ns": work_deadline,
                     "timestamp_scope": "After WORKER_RESULT fsync; before this tail record write. Worker exit0 and supervisor wait cover the tail write.",
                     "native_acceptance": False}, exclusive=True)
    return 0 if result["status"] == "DIAGNOSTIC_CHILD_COMPLETED_NOT_ACCEPTED" else 3

def worker_completion_valid(report, start_ns, cancellation_ns):
    result = report.get("worker_result", {})
    tail = report.get("worker_tail_receipt", {})
    try:
        entry = result["entry"]["monotonic_ns"]
        post = result["postcheck"]["end"]["monotonic_ns"]
        closure = result["worker_closure_begin"]["monotonic_ns"]
        tail_stamp = tail["finished"]["monotonic_ns"]
        waited = report["worker_wait_end"]["monotonic_ns"]
        launched = report["worker_launch_begin"]["monotonic_ns"]
    except (KeyError, TypeError):
        return False
    if not all(type(x) is int for x in [entry, post, closure, tail_stamp, waited, launched]):
        return False
    return (
        report.get("worker_returncode") == 0 and report.get("worker_reaped") is True
        and result.get("status") == "DIAGNOSTIC_CHILD_COMPLETED_NOT_ACCEPTED"
        and result.get("start_monotonic_ns") == start_ns
        and result.get("child_returncode") == 0 and result.get("child_reaped") is True
        and result.get("precheck_complete") is True and result.get("postcheck_complete") is True
        and result.get("postcheck", {}).get("complete") is True
        and "error" not in result and tail.get("native_acceptance") is False
        and tail.get("deadline_monotonic_ns") == cancellation_ns
        and start_ns <= launched <= entry <= post <= closure <= tail_stamp <= waited <= cancellation_ns
    )

def supervise():
    start_ns = ENTRY_MONOTONIC_NS
    deadline_ns = start_ns + 20 * SECOND
    cancellation_ns = start_ns + 18 * SECOND
    worker_process = None
    attempt_owned = False
    report = {"schema": 1, "status": "DIAGNOSTIC_INCOMPLETE", "entry": {"monotonic_ns": start_ns, "unix_ns": ENTRY_UNIX_NS},
              "deadline_monotonic_ns": deadline_ns, "worker_cancel_deadline_monotonic_ns": cancellation_ns,
              "wrapper_reservation_seconds": "20", "prior_consumed_seconds": str(PRIOR),
              "reserved_total_seconds": str(PRIOR + RESERVATION), "unallocated_original_residual_seconds": str(RESIDUAL - RESERVATION),
              "cost_reset": False, "native_acceptance": False, "canonical_admission": False,
              "reservation_covers_all_process_phases_including_final_receipt": True,
              "actual_complete_envelope_confirmed": False,
              "root_external_process_completion_receipt_required": True,
              "unmeasured_interpreter_startup_or_final_return_not_asserted_zero": True, "P196": "UNDECIDED"}
    def deadline_handler(signum, frame):
        raise BudgetInterrupted("Complete-wrapper deadline interrupted execution; no acceptance")
    signal.signal(signal.SIGALRM, deadline_handler)
    signal.setitimer(signal.ITIMER_REAL, max(0.001, (deadline_ns - time.monotonic_ns()) / SECOND))
    try:
        config, authority, publication, ledger = verify_control(cancellation_ns)
        assert not ATTEMPT.exists(), "The diagnostic is one-shot and never overwrites prior evidence"
        ATTEMPT.mkdir()
        attempt_owned = True
        os.sched_setaffinity(0, {1})
        token = str(start_ns) + ":" + str(os.getpid())
        durable_json(ATTEMPT / "INTERNAL_TOKEN.json", {"token": token, "start_monotonic_ns": start_ns, "parent_pid": os.getpid()}, exclusive=True)
        durable_json(ATTEMPT / "ACTIVATION_CONSUMED.json", {"authority": fingerprint(AUTHORITY), "prelaunch_commit": publication["commit"], "reservation_seconds": "20", "entry": report["entry"]}, exclusive=True)
        durable_json(ATTEMPT / "DIAGNOSTIC_STATUS.json", report)
        logfd = os.open(str(ATTEMPT / "CONTROLLER.log"), os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        try:
            require_time(cancellation_ns)
            assert authority["task"]["expiresAt"] > time.time_ns() // 1000000
            report["worker_launch_begin"] = clock()
            worker_process = subprocess.Popen([sys.executable, str(Path(__file__).resolve()), "--worker", str(start_ns), token],
                                              stdout=logfd, stderr=subprocess.STDOUT, start_new_session=True, close_fds=True)
            report["worker_pid"] = worker_process.pid
            report["worker_launch_end"] = clock()
            try:
                report["worker_returncode"] = worker_process.wait(timeout=max(0.001, (cancellation_ns - time.monotonic_ns()) / SECOND))
            except subprocess.TimeoutExpired:
                report["worker_deadline_interrupted"] = True
                raise BudgetInterrupted("Reserved cancellation boundary reached")
            report["worker_wait_end"] = clock()
        finally:
            os.close(logfd)
    except BaseException as exc:
        report["error"] = {"type": type(exc).__name__, "message": str(exc)}
    finally:
        if worker_process is not None:
            report["group_cleanup_begin"] = clock()
            try:
                os.killpg(worker_process.pid, signal.SIGKILL)
            except ProcessLookupError:
                pass
            try:
                worker_process.wait(timeout=max(0.001, min(0.5, (deadline_ns - time.monotonic_ns()) / SECOND)))
                report["worker_reaped"] = True
            except subprocess.TimeoutExpired:
                report["worker_reaped"] = False
            report["group_cleanup_end"] = clock()
        if attempt_owned:
            wr = ATTEMPT / "WORKER_RESULT.json"
            if wr.exists():
                report["worker_result"] = read_json(wr)
            wt = ATTEMPT / "WORKER_RECEIPT_WRITE_FINISHED.json"
            if wt.exists():
                report["worker_tail_receipt"] = read_json(wt)
                report["worker_tail_binding"] = fingerprint(wt, deadline_ns)
            report["worker_completion_valid"] = worker_completion_valid(report, start_ns, cancellation_ns)
            config = read_json(CONFIG)
            markers = []
            for x in config["markers"]:
                require_time(deadline_ns)
                p = Path(x["path"])
                if p.exists():
                    data = p.read_bytes()
                    markers.append({"ordinal": x["ordinal"], "label": x["label"], "binding": fingerprint(p),
                                    "exact_expected_text": data == (str(x["ordinal"]).zfill(3) + "_" + x["label"] + "\n").encode()})
            report["observed_markers"] = markers
            report["ordered_marker_prefix"] = [x["ordinal"] for x in markers] == list(range(len(markers)))
            report["all_marker_text_exact"] = all(x["exact_expected_text"] for x in markers)
            report["complete_81_markers"] = len(markers) == 81
            result = report.get("worker_result", {})
            if report["worker_completion_valid"] and report["complete_81_markers"] and report["ordered_marker_prefix"] and report["all_marker_text_exact"] and "error" not in report:
                report["status"] = "DIAGNOSTIC_COMPLETED_NOT_ACCEPTED"
            report["closure_begin"] = clock()
            report["observed_wrapper_lower_bound_seconds"] = str(Decimal(report["closure_begin"]["monotonic_ns"] - start_ns) / Decimal(SECOND))
            report["within_twenty_seconds_at_closure_begin"] = time.monotonic_ns() <= deadline_ns
            if not report["within_twenty_seconds_at_closure_begin"]:
                report["status"] = "DIAGNOSTIC_DEADLINE_INTERRUPTED_INCOMPLETE"
            durable_json(ATTEMPT / "DIAGNOSTIC_STATUS.json", report)
            write_finished = clock()
            durable_json(ATTEMPT / "RECEIPT_WRITE_FINISHED.json", {"finished": write_finished, "deadline_monotonic_ns": deadline_ns,
                         "within_deadline_before_tail_write": write_finished["monotonic_ns"] <= deadline_ns,
                         "reserved_seconds": "20", "external_completion_check_still_required": True,
                         "native_acceptance": False, "any_overrun_must_be_charged_not_hidden": True}, exclusive=True)
        signal.setitimer(signal.ITIMER_REAL, 0)
    return 0 if report["status"] == "DIAGNOSTIC_COMPLETED_NOT_ACCEPTED" else 3

if __name__ == "__main__":
    if len(sys.argv) == 1:
        raise SystemExit(supervise())
    if len(sys.argv) == 4 and sys.argv[1] == "--worker":
        raise SystemExit(worker(int(sys.argv[2]), sys.argv[3]))
    raise SystemExit("Unexpected invocation; no diagnostic launched")
