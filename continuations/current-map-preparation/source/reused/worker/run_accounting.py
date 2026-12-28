#!/usr/bin/env python3
"""Run the exact reviewed accounting worker and retain its actual outer status."""
from pathlib import Path
import argparse, hashlib, os, signal, stat, subprocess, sys, time, types

TRANSPORT_SOURCE_SHA256 = "87f20c34697dbdbaeaf473e52ed4deeec4bd2c70bda048057f5585e16a47a68f"
SIGNAL = None


def stop(signum, frame):
    global SIGNAL
    if SIGNAL is None:
        SIGNAL = signum


def stable_stat(value):
    return (value.st_dev, value.st_ino, value.st_mode, value.st_uid, value.st_gid,
            value.st_nlink, value.st_size, value.st_mtime_ns, value.st_ctime_ns)


def safe_environment():
    keep = ("PATH", "HOME", "LANG", "LC_ALL", "TMPDIR", "TZ")
    result = {key: os.environ[key] for key in keep if key in os.environ}
    result.update(PYTHONDONTWRITEBYTECODE="1", PYTHONNOUSERSITE="1",
                  GIT_OPTIONAL_LOCKS="0", GIT_TERMINAL_PROMPT="0",
                  GIT_NO_LAZY_FETCH="1", GIT_CONFIG_NOSYSTEM="1",
                  GIT_CONFIG_GLOBAL="/dev/null", GIT_PROTOCOL_FROM_USER="0")
    return result


def main():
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
    T = types.ModuleType("p196_union_output_custody")
    T.__file__ = str(helper)
    exec(compile(raw, str(helper), "exec"), T.__dict__)
    request_raw = T.read(args.request)
    T.need(hashlib.sha256(request_raw).hexdigest() == args.request_sha256,
           "Actual request SHA256 differs")
    request = T.parse(request_raw)
    source = T.real(source, directory=True)
    T.need(T.real(__file__) == source / "run_accounting.py", "Unexpected caller source")
    T.validate_sources(request, source, "run_accounting.py")
    repository = T.real(request["repository"], directory=True)
    outer = Path(request["output_transport"]["outer_observation_directory"]).absolute()
    T.real(outer.parent, directory=True)
    T.need(not outer.exists() and not outer.is_symlink()
           and not outer.is_relative_to(repository) and not repository.is_relative_to(outer)
           and not outer.is_relative_to(source), "Fresh external outer observation required")
    T.need(sys.dont_write_bytecode, "Actual caller requires -B")
    outer.mkdir(mode=0o700)
    T.DESTINATION = T.real(outer, directory=True)
    command = [sys.executable, "-B", str(source / "account_union.py"),
               "--request", str(T.real(args.request)), "--request-sha256", args.request_sha256]
    T.write("command.json", {"argv": command, "cwd": str(repository),
        "request_sha256": args.request_sha256, "timeout_seconds": 7380,
        "term_grace_seconds": 70, "kill_reap_seconds": 10,
        "environment_keys_only": sorted(safe_environment()), "native_execution": False})
    signal.signal(signal.SIGTERM, stop)
    signal.signal(signal.SIGINT, stop)
    started = time.monotonic()
    process, cause, term_at, actual_code = None, None, None, None
    error = None
    try:
        with (outer / "stdout").open("xb") as out, (outer / "stderr").open("xb") as err:
            process = subprocess.Popen(command, cwd=repository, env=safe_environment(),
                stdin=subprocess.DEVNULL, stdout=out, stderr=err, start_new_session=True,
                shell=False)
            while process.poll() is None:
                now = time.monotonic()
                if term_at is None and (SIGNAL is not None or now - started >= 7380):
                    cause = "SIGNAL" if SIGNAL is not None else "TIMEOUT"
                    try:
                        os.killpg(process.pid, signal.SIGTERM)
                    except ProcessLookupError:
                        pass
                    term_at = now
                if term_at is not None and now - term_at >= 70:
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    process.wait(timeout=10)
                    break
                try:
                    process.wait(timeout=0.5)
                except subprocess.TimeoutExpired:
                    pass
            actual_code = process.returncode
            out.flush(); err.flush(); os.fsync(out.fileno()); os.fsync(err.fileno())
    except BaseException as exception:
        error = {"type": type(exception).__name__, "message": str(exception)}
    finally:
        if process is not None and process.poll() is None:
            try:
                os.killpg(process.pid, signal.SIGKILL)
                process.wait(timeout=10)
            except BaseException as reap_error:
                error = {"type": type(reap_error).__name__, "message": str(reap_error),
                         "earlier_error": error}
        if process is not None:
            actual_code = process.returncode
        controller_code = (1 if actual_code is None else
                           actual_code if actual_code >= 0 else 128 - actual_code)
        if cause == "TIMEOUT":
            controller_code = 124
        elif cause == "SIGNAL":
            controller_code = 128 + SIGNAL
        if error is not None and controller_code == 0:
            controller_code = 1
        T.write("outcome.json", {"schema": "p196.union-accounting.actual-outer-outcome.v1",
            "status": "ACTUAL_CHILD_EXIT_OBSERVED_NOT_ACCEPTANCE",
            "argv": command, "cwd": str(repository), "request_sha256": args.request_sha256,
            "returncode": controller_code, "actual_child_returncode": actual_code,
            "elapsed_seconds": time.monotonic() - started,
            "pid": process.pid if process is not None else None,
            "process_started": process is not None,
            "direct_child_reaped": process is not None and process.poll() is not None,
            "interruption": cause, "signal": SIGNAL, "error": error,
            "native_runs": 0, "old_runtime_acceptance_recreated": False})
    return controller_code


if __name__ == "__main__":
    raise SystemExit(main())
