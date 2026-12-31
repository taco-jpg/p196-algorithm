#!/usr/bin/env python3
"""Run one CI command with durable raw evidence; this is not proof acceptance."""
from __future__ import annotations

import argparse
import datetime as dt
import hashlib
import json
import os
from pathlib import Path
import re
import selectors
import signal
import stat
import subprocess
import sys
import tempfile
import time


RUN_KEYS = (
    "GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
    "GITHUB_WORKFLOW", "GITHUB_JOB", "GITHUB_EVENT_NAME",
    "P196_CANDIDATE_COMMIT", "P196_CANDIDATE_TREE",
    "P196_CONTROL_COMMIT", "P196_CONTROL_TREE",
    "P196_MAIN_BEFORE_COMMIT", "P196_MAIN_BEFORE_TREE",
)
SECRET_FLAG = re.compile(r"^--?(?:token|password|passwd|secret|api[-_]key|access[-_]token|authorization|credential)(?:=|$)", re.I)
SECRET_URL = re.compile(r"https?://[^/\s]+:[^/\s]+@|[?&](?:token|access_token|sig|signature|x-amz-credential|x-amz-signature)=", re.I)
SECRET_HEADER = re.compile(r"\b(?:authorization|proxy-authorization)\s*:", re.I)


def now():
    return dt.datetime.now(dt.timezone.utc).isoformat()


def atomic_json(path: Path, value, *, initial=False):
    """Exclusive initial creation, then atomic replacements of our own receipt."""
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()
    fd, temporary = tempfile.mkstemp(prefix="." + path.name + ".", dir=path.parent)
    try:
        with os.fdopen(fd, "wb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        if initial:
            os.link(temporary, path)  # Fails rather than overwriting prior evidence.
        else:
            if path.is_symlink():
                raise ValueError("Refusing to replace a symlink receipt")
            os.replace(temporary, path)
    finally:
        try:
            os.unlink(temporary)
        except FileNotFoundError:
            pass


def safe_argv(argv, environ):
    """Commands actually executed always have an exact, non-secret argv receipt."""
    secret_values = [v for k, v in environ.items()
                     if re.search(r"(?:TOKEN|PASSWORD|PASSWD|SECRET|PRIVATE_KEY|API_KEY)$", k, re.I)
                     and isinstance(v, str) and len(v) >= 8]
    result, rejected, hide_next = [], False, False
    for arg in argv:
        sensitive = (hide_next or bool(SECRET_FLAG.search(arg)) or bool(SECRET_URL.search(arg))
                     or bool(SECRET_HEADER.search(arg))
                     or any(value in arg for value in secret_values))
        hide_next = bool(SECRET_FLAG.search(arg)) and "=" not in arg
        result.append("[REDACTED: command rejected before execution]" if sensitive else arg)
        rejected |= sensitive
    return result, rejected


def source_identity(cwd, deadline):
    result = {"status": "unavailable"}
    env = dict(os.environ, GIT_OPTIONAL_LOCKS="0")
    for field, tail in (("commit", ["rev-parse", "--verify", "HEAD^{commit}"]),
                        ("tree", ["rev-parse", "--verify", "HEAD^{tree}"])):
        remaining = 5.0 if deadline is None else max(0.001, min(5.0, deadline - time.monotonic()))
        try:
            process = subprocess.run(["git", "-C", cwd, *tail], env=env,
                                     stdout=subprocess.PIPE, stderr=subprocess.DEVNULL,
                                     timeout=remaining, check=False)
        except (OSError, subprocess.TimeoutExpired):
            return result
        identity = process.stdout.decode("ascii", errors="replace").strip()
        if process.returncode or not re.fullmatch(r"[0-9a-f]{40}", identity):
            return result
        result[field] = identity
    result["status"] = "git-head-identity"
    result["scope"] = "Git HEAD identity; not an assertion that every working file equals HEAD."
    return result


def signal_session(session_id, signum):
    """Include timeout-created process groups that remain in this child session."""
    affected = []
    for directory in Path("/proc").iterdir():
        if not directory.name.isdigit():
            continue
        try:
            fields = (directory / "stat").read_text().rsplit(") ", 1)[1].split()
            if int(fields[3]) == session_id and fields[0] != "Z":
                affected.append(int(directory.name))
                os.kill(int(directory.name), signum)
        except (OSError, ValueError, IndexError):
            pass
    return affected


def shell_exit(returncode):
    return returncode if returncode >= 0 else 128 - returncode


def open_stdout_forwarder():
    """Use an independent nonblocking pipe/terminal descriptor, never stdio buffers.

    dup()+set_blocking() would change the inherited open-file description too.
    Reopening a regular file could overwrite data or disturb a shared offset, so
    unsupported sinks are skipped and any omitted bytes are recorded as such.
    """
    try:
        fd = sys.stdout.fileno()
        mode = os.fstat(fd).st_mode
        if not (stat.S_ISFIFO(mode) or stat.S_ISCHR(mode)):
            return None
        return os.open("/proc/self/fd/%d" % fd,
                       os.O_WRONLY | os.O_NONBLOCK | os.O_CLOEXEC)
    except (OSError, ValueError, AttributeError):
        return None


def finalize_log(log, path, stream_bytes, stream_sha256):
    """Retain a final failure receipt even when raw-log finalization fails."""
    errors = []
    for operation, action in (("flush", log.flush),
                              ("fsync", lambda: os.fsync(log.fileno())),
                              ("close", log.close)):
        try:
            action()
        except Exception as error:
            errors.append({"operation": operation, "type": type(error).__name__,
                           "errno": getattr(error, "errno", None)})
    observed = {"path": path.name, "bytes": None, "sha256": None}
    try:
        digest, byte_count = hashlib.sha256(), 0
        with path.open("rb") as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b""):
                digest.update(chunk)
                byte_count += len(chunk)
        observed.update(bytes=byte_count, sha256=digest.hexdigest())
        if byte_count != stream_bytes or digest.hexdigest() != stream_sha256:
            errors.append({"operation": "readback", "type": "LogStreamMismatch", "errno": None})
    except Exception as error:
        errors.append({"operation": "readback", "type": type(error).__name__,
                       "errno": getattr(error, "errno", None)})
    observed.update(file_fsync_succeeded=not any(e["operation"] in ("flush", "fsync") for e in errors),
                    finalization="failed" if errors else "completed",
                    stream_bytes=stream_bytes, stream_sha256=stream_sha256)
    return observed, errors


def execute(evidence_dir: Path, phase: str, argv: list[str], timeout=None):
    if not re.fullmatch(r"[A-Za-z0-9][A-Za-z0-9_.-]{0,127}", phase):
        raise ValueError("Phase must be a simple filename component")
    if not argv:
        raise ValueError("A command is required")
    if timeout is not None and (not 0 < timeout < float("inf")):
        raise ValueError("Timeout must be finite and positive")
    evidence_dir.mkdir(parents=True, exist_ok=True)
    evidence_dir = evidence_dir.resolve()
    receipt_path, log_path = evidence_dir / (phase + ".json"), evidence_dir / (phase + ".log")
    logged_argv, rejected = safe_argv(argv, os.environ)
    start = time.monotonic()
    deadline = None if timeout is None else start + timeout
    receipt = {
        "schema_version": 1, "phase": phase, "status": "running", "started_at": now(),
        "argv": logged_argv, "argv_exact": not rejected, "cwd": os.getcwd(),
        "run": {k: os.environ[k] for k in RUN_KEYS if k in os.environ},
        "source": {"status": "pending"}, "timeout_seconds": timeout,
        "returncode": None, "native_acceptance": "not-assessed",
        "scope": "Command execution evidence only; a running or interrupted receipt is never a pass.",
    }
    atomic_json(receipt_path, receipt, initial=True)
    if rejected:
        receipt.update(status="rejected-secret-argv", finished_at=now(), runner_exit_code=64)
        atomic_json(receipt_path, receipt)
        return 64
    process = None
    previous_handlers = {}
    interrupted = {"signal": None}
    result_code = 70
    digest, byte_count = hashlib.sha256(), 0
    forward = True
    forwarded_bytes = 0
    forward_fd = None
    selector = selectors.DefaultSelector()
    log = None

    def interrupted_handler(signum, _frame):
        interrupted["signal"] = signum
        if process is not None:
            signal_session(process.pid, signal.SIGTERM)

    try:
        log = log_path.open("xb")
        forward_fd = open_stdout_forwarder()
        for signum in (signal.SIGTERM, signal.SIGINT, signal.SIGHUP):
            previous_handlers[signum] = signal.signal(signum, interrupted_handler)
        receipt["source"] = source_identity(os.getcwd(), deadline)
        atomic_json(receipt_path, receipt)
        if interrupted["signal"] is not None:
            receipt["status"] = "interrupted"
            result_code = 128 + interrupted["signal"]
        elif deadline is not None and time.monotonic() >= deadline:
            receipt["status"] = "timed-out-before-start"
            result_code = 124
        else:
            process = subprocess.Popen(argv, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                       start_new_session=True)
            receipt["pid"] = process.pid
            atomic_json(receipt_path, receipt)
            os.set_blocking(process.stdout.fileno(), False)
            selector.register(process.stdout, selectors.EVENT_READ)
            timed_out = False
            terminated_descendants = False
            interrupt_started = None
            exit_seen = None
            while selector.get_map() or process.poll() is None:
                moment = time.monotonic()
                if interrupted["signal"] is not None:
                    interrupt_started = interrupt_started or moment
                    if moment - interrupt_started >= 1.0:
                        signal_session(process.pid, signal.SIGKILL)
                if deadline is not None and moment >= deadline and process.poll() is None:
                    timed_out = True
                    signal_session(process.pid, signal.SIGKILL)
                if process.poll() is not None:
                    exit_seen = exit_seen or moment
                    if selector.get_map() and moment - exit_seen >= 1.0:
                        terminated_descendants |= bool(signal_session(process.pid, signal.SIGKILL))
                    if selector.get_map() and moment - exit_seen >= 3.0:
                        raise RuntimeError("Descendant retained the output stream after command exit")
                for key, _mask in selector.select(0.05):
                    data = os.read(key.fd, 65536)
                    if not data:
                        selector.unregister(key.fileobj)
                        continue
                    log.write(data)
                    log.flush()
                    digest.update(data)
                    byte_count += len(data)
                    if forward:
                        if forward_fd is None:
                            forward = False
                        else:
                            try:
                                written = os.write(forward_fd, data)
                                forwarded_bytes += written
                                forward = written == len(data)
                            except OSError:
                                forward = False
            returncode = process.wait()
            receipt["returncode"] = returncode
            if interrupted["signal"] is not None:
                receipt["status"] = "interrupted"
                result_code = 128 + interrupted["signal"]
            elif timed_out:
                receipt["status"] = "timed-out"
                result_code = 124
            else:
                receipt["status"] = "passed" if returncode == 0 else "failed"
                result_code = shell_exit(returncode)
                if terminated_descendants:
                    receipt["terminated_remaining_descendants"] = True
                    if returncode == 0:
                        receipt["status"] = "incomplete-descendants"
                        result_code = 70
    except OSError as error:
        receipt.update(status="failed-to-start" if process is None else "runner-failed",
                       error={"type": type(error).__name__, "errno": error.errno})
        result_code = 127 if process is None else 74
    except Exception as error:
        receipt.update(status="runner-failed", error={"type": type(error).__name__})
        result_code = 70
    finally:
        if process is not None:
            remaining = signal_session(process.pid, signal.SIGKILL)
            if remaining and receipt["status"] == "passed":
                receipt.update(status="incomplete-descendants", terminated_remaining_descendants=True)
                result_code = 70
            if process.poll() is None:
                process.wait()
            receipt["returncode"] = process.returncode
            if process.stdout is not None:
                process.stdout.close()
        selector.close()
        if forward_fd is not None:
            try:
                os.close(forward_fd)
            except OSError:
                pass
        for signum, previous in previous_handlers.items():
            signal.signal(signum, previous)
        # A signal may arrive after terminal status selection, during cleanup.
        # Handlers are restored above, so this captured value is now stable.
        if interrupted["signal"] is not None:
            receipt["status"] = "interrupted"
            result_code = 128 + interrupted["signal"]
        if log is not None:
            log_record, log_errors = finalize_log(log, log_path, byte_count, digest.hexdigest())
            log_record.update(stdout_forwarded_completely=forward and forwarded_bytes == log_record["bytes"],
                              stdout_forwarded_bytes=forwarded_bytes)
            if log_errors:
                receipt.update(command_status_before_evidence_failure=receipt["status"],
                               command_runner_exit_code_before_evidence_failure=result_code,
                               status="runner-failed", evidence_finalization_errors=log_errors)
                result_code = 74
        else:
            log_record = {"path": log_path.name, "status": "not-created"}
        receipt.update(finished_at=now(), elapsed_seconds=round(time.monotonic() - start, 6),
                       runner_exit_code=result_code, interruption_signal=interrupted["signal"],
                       log=log_record)
        atomic_json(receipt_path, receipt)
    return result_code


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--evidence-dir", type=Path, required=True)
    parser.add_argument("--timeout", type=float, help="Optional whole-phase wall bound; omit for the full native gate")
    parser.add_argument("phase")
    parser.add_argument("command", nargs=argparse.REMAINDER)
    args = parser.parse_args()
    command = args.command[1:] if args.command[:1] == ["--"] else args.command
    try:
        return execute(args.evidence_dir, args.phase, command, args.timeout)
    except (ValueError, FileExistsError) as error:
        print("Phase was not executed: " + type(error).__name__, file=sys.stderr)
        return 64


if __name__ == "__main__":
    raise SystemExit(main())
