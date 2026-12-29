#!/usr/bin/env python3
"""One exact process attempt; imported only by the reviewed cohort coordinator."""
import ctypes
import os
from pathlib import Path
import resource
import signal
import time
from cohort_common import need, save, file_pin

KINDS = ("compiler", "same_object_kernel", "fresh_imported_axiom_audit")
TIMEOUTS = {"compiler": 600, "same_object_kernel": 600, "fresh_imported_axiom_audit": 60}
MEMORY = 8589934592
ROOT = Path("/workspace/scratch/41adaf5a294f")
BASE = ROOT / "anchored_successor_normalization/native/lean"
TOOLCHAIN = ROOT / "anchored_successor_normalization/toolchain/lean-4.19.0-linux"
LEAN = TOOLCHAIN / "bin/lean"
CHECKER = ROOT / "anchored_successor_normalization/toolchain/p196-checker-4265/bin/lean4checker"
WORK = Path("/tmp/p196_original196_finite_data_resource_options_compile0003")

def command(kind, module, source, obj, query):
    need(kind in KINDS, "PROCESS_KIND")
    if kind == "compiler":
        return [str(LEAN), "-j1", "-s262144", "-DwarningAsError=true",
                "-o", str(obj), str(source)]
    if kind == "same_object_kernel":
        return [str(CHECKER), "--verbose", module]
    return [str(LEAN), "-j1", "-s262144", "-DwarningAsError=true", str(query)]

def environment(verification_root):
    loader = WORK / "loader_empty"
    need(loader.is_dir() and not loader.is_symlink() and not any(loader.iterdir()),
         "EXACT_EMPTY_SCOPE_LOADER_DIRECTORY")
    return {"PATH": str(TOOLCHAIN / "bin") + ":/usr/bin:/bin",
            "LANG": "C.UTF-8", "LC_ALL": "C.UTF-8",
            "HOME": str(WORK / "empty_home"), "TMPDIR": str(WORK / "tmp"),
            "LEAN_SYSROOT": str(TOOLCHAIN), "LEAN_NUM_THREADS": "1",
            "LD_LIBRARY_PATH": str(loader) + ":" + str(TOOLCHAIN / "lib") + ":" +
                               str(TOOLCHAIN / "lib/lean"),
            "LEAN_PATH": str(verification_root) + ":" +
                         str(TOOLCHAIN / "lib/lean")}

def run_once(stage_root, verification_root, stage, kind, source, obj, query,
             call_ledger, absolute_deadline_monotonic):
    need(kind in KINDS and call_ledger[kind] == 0, "PROCESS_ALLOWANCE_CLOSED")
    seconds = min(TIMEOUTS[kind], absolute_deadline_monotonic - time.monotonic())
    need(seconds > 0, "NO_REMAINING_PROCESS_BUDGET")
    argv = command(kind, stage["module"], source, obj, query)
    env = environment(verification_root)
    need("GITHUB_TOKEN" not in env and "GH_TOKEN" not in env, "CHILD_CREDENTIAL_BOUNDARY")
    directory = stage_root / "processes" / kind
    directory.mkdir(parents=True, exist_ok=False)
    call_ledger[kind] = 1
    intent = {"schema": "p196.original196_finite_data_resource_options_compile0003.process_intent.v1",
              "stage": stage["ordinal"], "module": stage["module"], "kind": kind,
              "command": argv, "cwd": str(verification_root), "environment": env,
              "timeout_seconds": seconds, "declared_timeout_seconds": TIMEOUTS[kind],
              "address_space_bytes": MEMORY, "threads": 1, "stack_kib": 262144,
              "warnings_fatal": True, "unix_ns": time.time_ns(),
              "call_number": 1, "allowance": "CLOSED_BEFORE_FORK_NO_RETRY",
              "candidate": os.environ["GITHUB_SHA"],
              "run_id": int(os.environ["GITHUB_RUN_ID"]), "attempt": 1}
    save(directory / "intent.json", intent)
    started = time.monotonic()
    parent = os.getpid()
    pid = None
    status = None
    usage = None
    timed_out = False
    error_class = None
    output = directory / "output.log"
    with output.open("xb", buffering=0) as stream:
        try:
            pid = os.fork()
            if pid == 0:
                try:
                    os.setsid()
                    resource.setrlimit(resource.RLIMIT_AS, (MEMORY, MEMORY))
                    resource.setrlimit(resource.RLIMIT_CORE, (0, 0))
                    libc = ctypes.CDLL(None, use_errno=True)
                    if libc.prctl(1, signal.SIGKILL, 0, 0, 0) != 0 or os.getppid() != parent:
                        os._exit(125)
                    os.chdir(verification_root)
                    os.dup2(stream.fileno(), 1)
                    os.dup2(stream.fileno(), 2)
                    os.execve(argv[0], argv, env)
                except BaseException:
                    os._exit(126)
            while True:
                found, value, resource_usage = os.wait4(pid, os.WNOHANG)
                if found == pid:
                    status, usage = value, resource_usage
                    break
                if time.monotonic() - started >= seconds:
                    timed_out = True
                    try:
                        os.killpg(pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    _, status, usage = os.wait4(pid, 0)
                    break
                time.sleep(0.05)
        except BaseException as error:
            error_class = type(error).__name__
        finally:
            if pid is not None and pid > 0 and status is None:
                try:
                    os.killpg(pid, signal.SIGKILL)
                except ProcessLookupError:
                    pass
                try:
                    _, status, usage = os.wait4(pid, 0)
                except (ChildProcessError, OSError):
                    pass
            os.fsync(stream.fileno())
    receipt = {"schema": "p196.original196_finite_data_resource_options_compile0003.process_receipt.v1",
               "status": "CAPTURED_BEFORE_SEMANTIC_INTERPRETATION",
               "stage": stage["ordinal"], "module": stage["module"], "kind": kind,
               "intent": file_pin(directory / "intent.json"), "command": argv,
               "raw_output": file_pin(output),
               "returncode": None if status is None else os.waitstatus_to_exitcode(status),
               "timed_out": timed_out, "wall_seconds": time.monotonic() - started,
               "timeout_seconds": seconds, "declared_timeout_seconds": TIMEOUTS[kind],
               "maximum_resident_kib": None if usage is None else usage.ru_maxrss,
               "user_seconds": None if usage is None else usage.ru_utime,
               "system_seconds": None if usage is None else usage.ru_stime,
               "address_space_bytes": MEMORY, "calls": 1, "retry_budget": 0,
               "error_class": error_class,
               "outcome_closed": True, "unknown": error_class is not None or status is None,
               "candidate": os.environ["GITHUB_SHA"],
               "run_id": int(os.environ["GITHUB_RUN_ID"]), "attempt": 1}
    save(directory / "receipt.json", receipt)
    return receipt
