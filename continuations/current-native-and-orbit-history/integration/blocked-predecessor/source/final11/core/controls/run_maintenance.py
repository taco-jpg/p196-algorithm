#!/usr/bin/env python3
"""Exact reproduction help and maintenance suite, within the existing shared gate."""
from pathlib import Path
import argparse, hashlib, json, os, selectors, signal, stat, subprocess, sys, time

LIMIT = 32 * 1024 * 1024
BLOCK = 65536
ACTIVE = None
INTERRUPTED = None

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def stop(signum, frame):
    global INTERRUPTED
    INTERRUPTED = signum
    raise RuntimeError("Maintenance helper interrupted")

def identity(path):
    before = path.lstat()
    need(stat.S_ISREG(before.st_mode) and before.st_uid == os.getuid()
         and before.st_nlink == 1, "Owned regular output required")
    sha = hashlib.sha256()
    git = hashlib.sha1(b"blob " + str(before.st_size).encode() + b"\0")
    with path.open("rb") as stream:
        while True:
            data = stream.read(BLOCK)
            if not data:
                break
            sha.update(data)
            git.update(data)
    after = path.lstat()
    fields = ("st_dev", "st_ino", "st_size", "st_mtime_ns", "st_ctime_ns")
    need(all(getattr(before, k) == getattr(after, k) for k in fields), "Retained output changed")
    return {"path": str(path), "bytes": before.st_size,
            "sha256": sha.hexdigest(), "git_blob": git.hexdigest()}

def write_json(path, value):
    raw = (json.dumps(value, indent=2, sort_keys=True, allow_nan=False) + "\n").encode()
    with os.fdopen(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())

def command(name, argv, cwd, out, deadline):
    global ACTIVE
    result = {"name": name, "argv": argv, "cwd": str(cwd), "status": "STARTED",
              "returncode": None, "direct_child_reaped": False,
              "stdout_eof": False, "stderr_eof": False, "error": None}
    paths = {key: out / (name + "." + key) for key in ("stdout", "stderr")}
    streams = {}
    selector = selectors.DefaultSelector()
    total = 0
    try:
        for key, path in paths.items():
            streams[key] = os.fdopen(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), "wb")
        need(time.monotonic() < deadline, "Shared maintenance deadline expired")
        ACTIVE = subprocess.Popen(argv, cwd=cwd, stdin=subprocess.DEVNULL,
                                  stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                                  start_new_session=False)
        for key in paths:
            pipe = getattr(ACTIVE, key)
            os.set_blocking(pipe.fileno(), False)
            selector.register(pipe, selectors.EVENT_READ, key)
        while selector.get_map():
            need(INTERRUPTED is None and time.monotonic() < deadline,
                 "Shared maintenance deadline or cancellation")
            for event, _ in selector.select(min(0.2, max(0, deadline-time.monotonic()))):
                try:
                    data = os.read(event.fileobj.fileno(), BLOCK)
                except BlockingIOError:
                    continue
                key = event.data
                if not data:
                    result[key + "_eof"] = True
                    selector.unregister(event.fileobj)
                    event.fileobj.close()
                    continue
                streams[key].write(data)
                total += len(data)
                need(total <= LIMIT, "Aggregate command stream bound exceeded; last complete block retained")
        ACTIVE.wait(timeout=max(0.001, deadline-time.monotonic()))
        result["returncode"] = ACTIVE.returncode
        result["direct_child_reaped"] = True
        need(result["returncode"] == 0, "Maintenance command failed")
        result["status"] = "PASSED"
    except BaseException as error:
        result["status"] = "FAILED"
        result["error"] = {"type": type(error).__name__, "message": str(error)}
    finally:
        if ACTIVE is not None:
            if ACTIVE.poll() is None:
                ACTIVE.kill()
            try:
                ACTIVE.wait(timeout=1)
                result["direct_child_reaped"] = True
                result["returncode"] = ACTIVE.returncode
            except subprocess.TimeoutExpired:
                result["direct_child_reaped"] = False
            ACTIVE = None
        for key in list(selector.get_map().values()):
            key.fileobj.close()
        selector.close()
        for stream in streams.values():
            stream.flush()
            os.fsync(stream.fileno())
            stream.close()
        for key, path in paths.items():
            if path.exists():
                result[key] = identity(path)
        result["retained_bytes"] = total
        result["retained_streams_complete"] = result["stdout_eof"] and result["stderr_eof"]
        if not result["retained_streams_complete"] or not result["direct_child_reaped"]:
            result["status"] = "FAILED"
    return result

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    root = Path(args.root).resolve(strict=True)
    out = Path(args.output)
    need(root.is_dir() and root.stat().st_uid == os.getuid(), "Owned candidate required")
    need(out.is_absolute() and not out.exists() and not out.is_symlink()
         and out.parent.resolve(strict=True) == out.parent
         and not out.is_relative_to(root), "Fresh external output directory required")
    out.mkdir(mode=0o700)
    for sig in (signal.SIGTERM, signal.SIGINT):
        signal.signal(sig, stop)
    deadline = time.monotonic() + 600
    python = str(Path(sys.executable).resolve(strict=True))
    receipt = {"schema": "p196.final11.maintenance-and-reproduction.v1",
               "status": "FAILED", "shared_timeout_seconds": 600, "commands": [],
               "new_session_created": False,
               "descendant_cleanup_owner": "unchanged enclosing canonical phase runner",
               "native_execution": False}
    try:
        for name, argv in (
            ("r30-help", [python, "-B", "tools/parametric_verify_r30.py", "--help"]),
            ("maintenance-tests", [python, "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"]),
        ):
            result = command(name, argv, root, out, deadline)
            receipt["commands"].append(result)
            need(result["status"] == "PASSED", "Required maintenance command did not pass")
        receipt["status"] = "PASSED"
    except BaseException as error:
        receipt["status"] = "FAILED"
        receipt["error"] = {"type": type(error).__name__, "message": str(error)}
    finally:
        receipt["interruption"] = INTERRUPTED
        if INTERRUPTED is not None:
            receipt["status"] = "FAILED"
        write_json(out / "receipt.json", receipt)
    print(json.dumps({"status": receipt["status"], "receipt": str(out / "receipt.json")}, sort_keys=True), flush=True)
    return 0 if receipt["status"] == "PASSED" else 1

if __name__ == "__main__":
    raise SystemExit(main())
