#!/usr/bin/env python3
"""Run one admitted evidence packager through the unchanged phase runner."""
from pathlib import Path
import argparse, ctypes, datetime, hashlib, os, select, shutil, signal, stat, subprocess, sys, time, types

TRANSPORT_SOURCE_SHA256 = "9b770e6950ae8d62b85f08f423ad4fc63a03d772779a3c3343f91da7dc6ee891"
SIGNAL = None


def stop(signum, frame):
    global SIGNAL
    if SIGNAL is None:
        SIGNAL = signum


def stable_stat(value):
    return (value.st_dev, value.st_ino, value.st_mode, value.st_uid, value.st_gid,
            value.st_nlink, value.st_size, value.st_mtime_ns, value.st_ctime_ns)


def safe_environment():
    keep = ("PATH", "HOME", "LANG", "LC_ALL", "TMPDIR", "TZ",
            "GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
            "GITHUB_WORKFLOW", "GITHUB_JOB", "GITHUB_EVENT_NAME")
    result = {key: os.environ[key] for key in keep if key in os.environ}
    result.update(PYTHONDONTWRITEBYTECODE="1", PYTHONNOUSERSITE="1",
                  GIT_OPTIONAL_LOCKS="0", GIT_TERMINAL_PROMPT="0",
                  GIT_NO_LAZY_FETCH="1", GIT_CONFIG_NOSYSTEM="1",
                  GIT_CONFIG_GLOBAL="/dev/null", GIT_PROTOCOL_FROM_USER="0")
    return result


OWNED = {}
OWNERSHIP_EVENTS = []
SELF_IDENTITY = None
DIRECT_PROCESS = None
MAX_OBSERVED_DESCENDANTS = 4096
MAX_OWNED_TASK_ENTRIES = 16384


def process_identity(pid):
    path = Path("/proc") / str(pid)
    try:
        owner = path.stat().st_uid
        with os.fdopen(os.open(path / "stat", os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
            raw = stream.read(8193)
        if len(raw) > 8192 or b") " not in raw:
            raise ValueError("Invalid bounded process identity")
        fields = raw[raw.rfind(b") ") + 2:].split()
        if len(fields) < 20:
            raise ValueError("Incomplete process identity")
        return {"pid": pid, "uid": owner, "state": fields[0].decode("ascii"),
                "ppid": int(fields[1]), "pgrp": int(fields[2]),
                "session": int(fields[3]), "starttime": int(fields[19])}
    except (FileNotFoundError, ProcessLookupError):
        return None


def enable_owned_boundary():
    global SELF_IDENTITY
    if sys.platform != "linux" or not hasattr(os, "pidfd_open") or not hasattr(signal, "pidfd_send_signal") or not hasattr(os, "P_PIDFD"):
        raise ValueError("Linux subreaper and pidfd support are required before the child")
    libc = ctypes.CDLL(None, use_errno=True)
    libc.prctl.restype = ctypes.c_int
    if libc.prctl(36, 1, 0, 0, 0) != 0:
        raise OSError(ctypes.get_errno(), "Cannot establish child-subreaper boundary")
    observed = ctypes.c_int()
    if libc.prctl(37, ctypes.byref(observed), 0, 0, 0) != 0 or observed.value != 1:
        raise ValueError("Child-subreaper boundary did not take effect")
    SELF_IDENTITY = process_identity(os.getpid())
    if SELF_IDENTITY is None or SELF_IDENTITY["uid"] != os.getuid():
        raise ValueError("Actual caller process identity is unavailable")
    fd = os.pidfd_open(os.getpid(), 0)
    try:
        signal.pidfd_send_signal(fd, 0, None, 0)
        if pidfd_target({"pidfd": fd}) != os.getpid():
            raise ValueError("Kernel pidfd metadata does not bind the current process")
        try:
            os.waitid(os.P_PIDFD, fd, os.WEXITED | os.WNOHANG)
        except ChildProcessError:
            pass
        else:
            raise ValueError("Unexpected self-wait result")
    finally:
        os.close(fd)
    if direct_children(time.monotonic() + 2):
        raise ValueError("Caller inherited children before its sole invocation")
    return {"child_subreaper": True, "pidfd_signal_supported": True,
            "caller": SELF_IDENTITY, "owned_task_entry_bound": MAX_OWNED_TASK_ENTRIES,
            "observed_descendant_bound": MAX_OBSERVED_DESCENDANTS}


def handle_exited(entry):
    fd = entry.get("pidfd")
    if fd is None:
        return True
    observer = select.poll()
    observer.register(fd, select.POLLIN)
    events = observer.poll(0)
    if any(flags & select.POLLNVAL for _, flags in events):
        raise ValueError("An owned pidfd unexpectedly became invalid")
    return bool(events)


def pidfd_target(entry):
    fd = entry.get("pidfd")
    if fd is None:
        return -1
    with os.fdopen(os.open(Path("/proc/self/fdinfo") / str(fd),
                           os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        raw = stream.read(4097)
    if len(raw) > 4096:
        raise ValueError("Owned pidfd metadata exceeds the bound")
    fields = [line.split(b":", 1)[1].strip() for line in raw.splitlines()
              if line.startswith(b"Pid:")]
    if len(fields) != 1:
        raise ValueError("Kernel pidfd process identity is unavailable")
    return int(fields[0])


def parent_is_owned(parent):
    if parent == os.getpid():
        current = process_identity(parent)
        return current is not None and current["starttime"] == SELF_IDENTITY["starttime"]
    current = process_identity(parent)
    if current is None:
        return False
    return any(entry["identity"]["pid"] == parent
               and entry["identity"]["starttime"] == current["starttime"]
               and pidfd_target(entry) == parent and not handle_exited(entry)
               for entry in OWNED.values())


def observe_process(pid):
    initial = process_identity(pid)
    if initial is None or not parent_is_owned(initial["ppid"]):
        return False
    if any(entry["identity"]["pid"] == pid and pidfd_target(entry) == pid
           for entry in OWNED.values()):
        return True
    key = (pid, initial["starttime"], len(OWNED))
    if initial["uid"] != os.getuid():
        raise ValueError("A descendant has a different owner")
    if len(OWNED) >= MAX_OBSERVED_DESCENDANTS:
        raise ValueError("Owned descendant bound exceeded")
    try:
        fd = os.pidfd_open(pid, 0)
    except ProcessLookupError:
        return False
    os.set_inheritable(fd, False)
    checked = process_identity(pid)
    if (checked is None or checked["starttime"] != initial["starttime"]
            or checked["uid"] != os.getuid() or not parent_is_owned(checked["ppid"])):
        os.close(fd)
        return False
    OWNED[key] = {"identity": checked, "pidfd": fd,
                  "direct_timeout_child": DIRECT_PROCESS is not None
                    and DIRECT_PROCESS.returncode is None and pid == DIRECT_PROCESS.pid,
                  "term_sent": False, "kill_sent": False,
                  "reaped_by_caller": False, "wait_returncode": None,
                  "observed_exited": False}
    OWNERSHIP_EVENTS.append({"event": "DESCENDANT_IDENTITY_BOUND",
                             "pid": pid, "starttime": checked["starttime"],
                             "ppid": checked["ppid"], "session": checked["session"]})
    return True


def children_of(pid, starttime, deadline, counter):
    current = process_identity(pid)
    if current is None or current["starttime"] != starttime:
        return []
    if pid != os.getpid() and not any(entry["identity"]["pid"] == pid
                                     and pidfd_target(entry) == pid for entry in OWNED.values()):
        return []
    result = set()
    try:
        with os.scandir(Path("/proc") / str(pid) / "task") as tasks:
            for task in tasks:
                if not task.name.isdecimal():
                    continue
                counter[0] += 1
                if counter[0] > MAX_OWNED_TASK_ENTRIES or time.monotonic() >= deadline:
                    raise ValueError("Bounded owned-task discovery limit reached")
                path = Path("/proc") / str(pid) / "task" / task.name / "children"
                try:
                    with os.fdopen(os.open(path, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
                        raw = stream.read(65537)
                except (FileNotFoundError, ProcessLookupError):
                    continue
                if len(raw) > 65536:
                    raise ValueError("Owned child list exceeds the bound")
                result.update(int(value) for value in raw.split())
    except (FileNotFoundError, ProcessLookupError):
        return []
    current = process_identity(pid)
    if current is None or current["starttime"] != starttime:
        return []
    return sorted(result)


def direct_children(deadline):
    return children_of(os.getpid(), SELF_IDENTITY["starttime"], deadline, [0])


def discover_owned(deadline):
    queue = [(("self",), os.getpid(), SELF_IDENTITY["starttime"])]
    queue.extend((key, entry["identity"]["pid"], entry["identity"]["starttime"])
                 for key, entry in OWNED.items() if pidfd_target(entry) != -1)
    seen, pending, children_seen, counter = set(), set(), set(), [0]
    while queue:
        if time.monotonic() >= deadline:
            raise ValueError("Owned family discovery deadline reached")
        key, pid, starttime = queue.pop(0)
        if key in seen:
            continue
        seen.add(key)
        for child in children_of(pid, starttime, deadline, counter):
            children_seen.add(child)
            if observe_process(child):
                for child_key, entry in OWNED.items():
                    if entry["identity"]["pid"] == child and pidfd_target(entry) == child:
                        queue.append((child_key, child, entry["identity"]["starttime"]))
                        break
            elif process_identity(child) is not None:
                pending.add(child)
    return {"owned_tasks_examined": counter[0],
            "snapshot_children_considered": len(children_seen),
            "unbound_snapshot_children": sorted(pending)}


def reap_adopted(direct_process):
    for entry in list(OWNED.values()):
        fd = entry.get("pidfd")
        if fd is None:
            continue
        if not entry["direct_timeout_child"]:
            try:
                observed = os.waitid(os.P_PIDFD, fd, os.WEXITED | os.WNOHANG)
            except ChildProcessError:
                observed = None
            if observed is not None:
                entry["reaped_by_caller"] = True
                entry["wait_returncode"] = (observed.si_status if observed.si_code == os.CLD_EXITED
                                           else -observed.si_status)
                OWNERSHIP_EVENTS.append({"event": "ADOPTED_DESCENDANT_REAPED",
                    "pid": entry["identity"]["pid"], "starttime": entry["identity"]["starttime"],
                    "actual_returncode": entry["wait_returncode"]})
        if handle_exited(entry):
            entry["observed_exited"] = True
            if pidfd_target(entry) == -1:
                os.close(fd); entry["pidfd"] = None


def signal_owned(signum):
    flag = "term_sent" if signum == signal.SIGTERM else "kill_sent"
    failures = []
    for (pid, starttime, serial), entry in list(OWNED.items()):
        try:
            if entry[flag] or handle_exited(entry):
                continue
            signal.pidfd_send_signal(entry["pidfd"], signum, None, 0)
            entry[flag] = True
            OWNERSHIP_EVENTS.append({"event": "OWNED_SIGNAL_SENT",
                "pid": pid, "starttime": starttime, "signal": signum})
        except ProcessLookupError:
            entry["observed_exited"] = True
        except BaseException as error:
            failures.append({"pid": pid, "type": type(error).__name__})
    if failures:
        raise ValueError("Owned signal failures: " + str(failures))


def live_owned():
    return [{"pid": pid, "starttime": starttime}
            for (pid, starttime, serial), entry in OWNED.items() if not handle_exited(entry)]


def ownership_receipt(complete, direct_reaped, boundary, last_observation, errors):
    entries = [{key: value for key, value in entry.items() if key != "pidfd"}
               for entry in OWNED.values()]
    return {"schema": "p196.native-evidence-hosted.owned-process-custody.v1",
            "scope": "Actual descendants of this one subreaper invocation only",
            "boundary": boundary, "complete": complete,
            "direct_child_reaped": direct_reaped, "observed_descendants": entries,
            "last_observation": last_observation, "events": OWNERSHIP_EVENTS,
            "errors": errors, "all_spawned_short_lived_processes_enumerated": False,
            "foreign_process_signals": 0}


def note_error(state, where, exception):
    item = {"where": where, "type": type(exception).__name__, "message": str(exception)}
    if item not in state["errors"] and len(state["errors"]) < 64:
        state["errors"].append(item)


def request_cleanup(state, reason):
    if state["term_started"] is None:
        state["term_started"] = time.monotonic()
    if state["cause"] is None or reason == "SIGNAL":
        state["cause"] = reason


def drive_owned_family(process, state, force_reason=None):
    if force_reason is not None:
        request_cleanup(state, force_reason)
    empty_observations = 0
    while True:
        now = time.monotonic()
        if SIGNAL is not None:
            request_cleanup(state, "SIGNAL")
        if process is not None:
            try:
                process.poll()
            except BaseException as exception:
                note_error(state, "direct_child_poll", exception)
                request_cleanup(state, "DIRECT_CHILD_OBSERVATION_ERROR")
        direct_finished = process is None or process.returncode is not None
        if not direct_finished and now - state["started"] >= 1860:
            request_cleanup(state, "TIMEOUT")
        deadline = (state["term_started"] + 70 if state["term_started"] is not None
                    else state["started"] + 1930)
        try:
            state["last_observation"] = discover_owned(min(deadline, time.monotonic() + 2))
            for pid in direct_children(min(deadline, time.monotonic() + 2)):
                observe_process(pid)
            reap_adopted(process)
            live = live_owned()
            children = direct_children(min(deadline, time.monotonic() + 2))
            state["last_observation"].update(live_owned=live, actual_direct_children=children)
        except BaseException as exception:
            note_error(state, "ownership_observation", exception)
            request_cleanup(state, "OWNERSHIP_OBSERVATION_ERROR")
            live, children = None, None
        if direct_finished and live:
            request_cleanup(state, "LEFTOVER_DESCENDANTS")
        if state["term_started"] is not None:
            for signum in ([signal.SIGTERM, signal.SIGKILL]
                           if time.monotonic() - state["term_started"] >= 60
                           else [signal.SIGTERM]):
                try:
                    signal_owned(signum)
                except BaseException as exception:
                    note_error(state, "owned_signal", exception)
        if direct_finished and live == [] and children == []:
            empty_observations += 1
            if empty_observations >= 2:
                state["complete"] = True
                break
        else:
            empty_observations = 0
        if state["term_started"] is not None and time.monotonic() >= state["term_started"] + 70:
            state["complete"] = False
            state["cleanup_deadline_reached"] = True
            break
        time.sleep(0.2)
    if process is not None:
        try:
            process.poll()
        except BaseException as exception:
            note_error(state, "final_direct_child_poll", exception)
            state["complete"] = False
    return state["complete"]

def main():
    global DIRECT_PROCESS
    os.umask(0o077)
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", required=True)
    parser.add_argument("--request-sha256", required=True)
    args = parser.parse_args()
    source = Path(__file__).absolute().parent
    helper = source / "preserve_outputs.py"
    if helper.resolve() != helper or helper.is_symlink():
        raise ValueError("Redirected custody helper")
    before = helper.lstat()
    with os.fdopen(os.open(helper, os.O_RDONLY | os.O_NOFOLLOW), "rb") as stream:
        raw = stream.read(1024 * 1024 + 1)
        opened = os.fstat(stream.fileno())
    if (not stat.S_ISREG(before.st_mode) or before.st_uid != os.getuid()
            or stable_stat(before) != stable_stat(opened)
            or stable_stat(helper.lstat()) != stable_stat(before)
            or hashlib.sha256(raw).hexdigest() != TRANSPORT_SOURCE_SHA256):
        raise ValueError("Custody helper identity differs")
    T = types.ModuleType("p196_native_output_custody")
    T.__file__ = str(helper)
    exec(compile(raw, str(helper), "exec"), T.__dict__)
    request_raw = T.read(args.request)
    T.need(hashlib.sha256(request_raw).hexdigest() == args.request_sha256,
           "Actual request SHA256 differs")
    request = T.parse(request_raw)
    source = T.real(source, directory=True)
    T.need(T.real(__file__) == source / "run_native_evidence.py", "Unexpected caller source")
    binding = T.validate_sources(request, source, "run_native_evidence.py")
    expires = datetime.datetime.fromisoformat(binding["expires_at"].replace("Z", "+00:00"))
    T.need(expires.tzinfo is not None and expires > datetime.datetime.now(datetime.timezone.utc),
           "Actual current Root authority expired before invocation")
    repository = T.real(binding["paths"]["repository"], directory=True)
    outer = Path(binding["paths"]["outer"]).absolute()
    native_descriptor = binding["native_request"]
    native_raw = T.bound(native_descriptor)
    native_request = T.parse(native_raw)
    T.need(native_request["binding"]["candidate_commit"] == binding["candidate"]["commit"]
           and native_request["binding"]["candidate_tree"] == binding["candidate"]["tree"]
           and native_request["binding"]["repository"] == str(repository)
           and native_request["binding"]["output"] == binding["paths"]["output"]
           and native_request["binding"]["private_runtime_root"] == binding["paths"]["private_runtime_root"]
           and native_request["binding"]["authority"]["executor"] == binding["owner"]
           and native_request["binding"]["authority"]["fence"] == binding["fence"]
           and native_request["binding"]["authority"]["expires_at"] == binding["expires_at"],
           "Native request and admitted hosted scope differ")
    T.real(outer.parent, directory=True)
    T.need(not outer.exists() and not outer.is_symlink()
           and not outer.is_relative_to(repository) and not repository.is_relative_to(outer)
           and not outer.is_relative_to(source), "Fresh external outer observation required")
    T.need(sys.dont_write_bytecode and sys.flags.isolated and not sys.flags.optimize,
           "Actual caller requires isolated, unoptimized Python with -B")
    outer.mkdir(mode=0o700)
    T.DESTINATION = T.real(outer, directory=True)
    timeout_program = shutil.which("timeout")
    T.need(timeout_program is not None, "The reviewed outer timeout executable is absent")
    command = [str(Path(timeout_program).resolve()), "--signal=TERM", "--kill-after=10s", "1830s",
               sys.executable, "-I", "-B", str(source / "run_phase.py"),
               "--evidence-dir", str(outer / "phases"), "--timeout", "1800",
               "native-evidence-package", "--", sys.executable, "-I", "-B",
               str(source / "package_native_evidence.py"), "--request",
               str(T.real(native_descriptor["path"])), "--request-sha256", native_descriptor["sha256"]]
    environment = safe_environment()
    environment.update(P196_CANDIDATE_COMMIT=binding["candidate"]["commit"],
                       P196_CANDIDATE_TREE=binding["candidate"]["tree"], PYTHONOPTIMIZE="0")
    T.write("command.json", {"argv": command, "cwd": str(repository),
        "request_sha256": args.request_sha256, "native_request": T.triple(native_descriptor),
        "phase_seconds": 1800, "outer_timeout_seconds": 1830, "outer_kill_after_seconds": 10,
        "watchdog_seconds": 1860, "term_grace_seconds": 60, "kill_reap_seconds": 10,
        "environment_keys_only": sorted(environment), "native_execution": False})
    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    started = time.monotonic()
    process, actual_code, boundary, error = None, None, None, None
    child_creation_attempted = False
    state = {"started": started, "term_started": None, "cause": None,
             "complete": False, "cleanup_deadline_reached": False,
             "last_observation": None, "errors": []}
    try:
        boundary = enable_owned_boundary()
        with (outer / "stdout").open("xb") as out, (outer / "stderr").open("xb") as err:
            child_creation_attempted = True
            process = subprocess.Popen(command, cwd=repository, env=environment,
                stdin=subprocess.DEVNULL, stdout=out, stderr=err, start_new_session=True,
                shell=False)
            DIRECT_PROCESS = process
            observe_process(process.pid)
            drive_owned_family(process, state)
            actual_code = process.returncode
            out.flush(); err.flush(); os.fsync(out.fileno()); os.fsync(err.fileno())
    except BaseException as exception:
        error = {"type": type(exception).__name__, "message": str(exception)}
        note_error(state, "controller", exception)
    finally:
        if boundary is not None and not state["complete"] and not state["cleanup_deadline_reached"]:
            try:
                drive_owned_family(process, state, "CONTROLLER_ERROR" if error is not None else None)
            except BaseException as cleanup_error:
                note_error(state, "final_owned_cleanup", cleanup_error)
                state["complete"] = False
        if process is not None:
            try:
                process.poll()
                actual_code = process.returncode
            except BaseException as poll_error:
                note_error(state, "actual_direct_status", poll_error)
                state["complete"] = False
        controller_code = (1 if actual_code is None else
                           actual_code if actual_code >= 0 else 128 - actual_code)
        if SIGNAL is not None:
            state["cause"] = "SIGNAL"
            controller_code = 128 + SIGNAL
        elif state["cause"] == "TIMEOUT":
            controller_code = 124
        if (error is not None or state["errors"] or not state["complete"]
                or state["cause"] == "LEFTOVER_DESCENDANTS") and controller_code == 0:
            controller_code = 1
        direct_reaped = process is not None and process.returncode is not None
        cleanup = ownership_receipt(state["complete"], direct_reaped, boundary,
                                    state["last_observation"], state["errors"])
        cleanup["term_started_after_seconds"] = (None if state["term_started"] is None
                                                else state["term_started"] - started)
        cleanup["term_budget_seconds"] = 60
        cleanup["kill_reap_budget_seconds"] = 10
        cleanup["cleanup_deadline_reached"] = state["cleanup_deadline_reached"]
        cleanup_pin = T.write("owned-process-custody.json", cleanup)
        T.write("outcome.json", {"schema": "p196.native-evidence-hosted.actual-outer-outcome.v1",
            "status": "ACTUAL_CHILD_EXIT_OBSERVED_NOT_ACCEPTANCE",
            "argv": command, "cwd": str(repository), "request_sha256": args.request_sha256,
            "native_request": T.triple(native_descriptor),
            "returncode": controller_code, "actual_child_returncode": actual_code,
            "elapsed_seconds": time.monotonic() - started,
            "pid": process.pid if process is not None else None,
            "child_creation_attempted": child_creation_attempted,
            "process_handle_created": process is not None,
            "process_started": (True if process is not None or OWNED
                                else None if child_creation_attempted else False),
            "direct_child_reaped": direct_reaped,
            "owned_descendant_cleanup_complete": state["complete"],
            "owned_process_custody": cleanup_pin,
            "interruption": state["cause"], "signal": SIGNAL, "error": error,
            "native_runs": 0, "old_runtime_acceptance_recreated": False})
        for entry in OWNED.values():
            if entry["pidfd"] is not None:
                os.close(entry["pidfd"]); entry["pidfd"] = None
    return controller_code


if __name__ == "__main__":
    raise SystemExit(main())
