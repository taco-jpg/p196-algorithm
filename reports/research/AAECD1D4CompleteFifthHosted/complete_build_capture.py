"""Observe one completed canonical Lake build without changing its result."""
import atexit
import hashlib
import json
import os
from pathlib import Path
import stat
import subprocess
import sys

MAX_STREAM_BYTES = 64 * 1024 * 1024
MAX_TOTAL_BYTES = 128 * 1024 * 1024
_state = {"installed": False, "started": 0, "captured": False, "error": False}
_config = None
_target_frame = None

def _identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}

def _write(name, raw):
    if name not in ("INSTALL.json", "BUILD_START.json", "CAPTURE_RECEIPT.json",
                    "CAPTURE_ERROR.json", "build.stdout.log", "build.stderr.log"):
        raise RuntimeError("Unknown capture output")
    path = Path(_config["output_directory"]) / name
    flags = os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW
    fd = os.open(path, flags, 0o600)
    with os.fdopen(fd, "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())

def _json(name, value):
    _write(name, (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8"))

def _failure(message):
    if _state["error"]:
        return
    _state["error"] = True
    try:
        _json("CAPTURE_ERROR.json", {"status": "INCOMPLETE", "error": message,
            "native_result_not_modified": True})
    except BaseException:
        sys.stderr.write("AAEC diagnostic capture could not retain its error receipt\n")

def _stop_trace():
    global _target_frame
    sys.settrace(None)
    if _target_frame is not None:
        _target_frame.f_trace = None
    _target_frame = None

def _capture(result):
    if type(result) is not subprocess.CompletedProcess:
        raise RuntimeError("Unexpected completed-process type")
    if result.args != _config["build_argv"] or type(result.returncode) is not int:
        raise RuntimeError("Completed build identity mismatch")
    if not isinstance(result.stdout, str) or not isinstance(result.stderr, str):
        raise RuntimeError("Expected the canonical text capture mode")
    if len(result.stdout) > MAX_STREAM_BYTES or len(result.stderr) > MAX_STREAM_BYTES:
        raise RuntimeError("Complete returned stream exceeds capture bound")
    stdout = result.stdout.encode("utf-8")
    stderr = result.stderr.encode("utf-8")
    if (len(stdout) > MAX_STREAM_BYTES or len(stderr) > MAX_STREAM_BYTES
            or len(stdout) + len(stderr) > MAX_TOTAL_BYTES):
        raise RuntimeError("Complete UTF-8 streams exceed capture bound")
    _write("build.stdout.log", stdout)
    _write("build.stderr.log", stderr)
    _json("CAPTURE_RECEIPT.json", {"status": "COMPLETE",
        "input_commit": _config["input_commit"],
        "verifier_sha256": _config["verifier_sha256"],
        "observer_sha256": _config["observer_sha256"],
        "config_sha256": os.environ["AAEC_FULL_BUILD_CAPTURE_CONFIG_SHA256"],
        "build_argv": result.args, "cwd": _config["lean_directory"],
        "returncode": result.returncode, "stdout": _identity(stdout),
        "stderr": _identity(stderr), "subprocess_count": _state["started"],
        "stream_semantics": "Complete text strings returned to the unchanged verifier, encoded as UTF-8; no claim of pre-decoding syscall bytes.",
        "native_result_not_modified": True, "complete": True})
    _state["captured"] = True

def _trace(frame, event, argument):
    if frame is not _target_frame:
        return None
    if event == "line" and frame.f_lineno == _config["capture_line"]:
        result = frame.f_locals.get("r")
        _stop_trace()
        try:
            _capture(result)
        except BaseException as exc:
            _failure(type(exc).__name__ + ": " + str(exc))
        return None
    if event in ("exception", "return"):
        _stop_trace()
        _failure("Verifier left the build call without the expected completed result")
        return None
    return _trace

def _audit(event, arguments):
    global _target_frame
    if event != "subprocess.Popen":
        return
    executable, argv, cwd, environment = arguments
    if argv != _config["build_argv"]:
        return
    _state["started"] += 1
    if _state["started"] != 1:
        _failure("More than one matching canonical build")
        return
    try:
        if Path(cwd).resolve() != Path(_config["lean_directory"]):
            raise RuntimeError("Canonical build directory mismatch")
        frame = sys._getframe()
        while frame is not None and Path(frame.f_code.co_filename).resolve() != Path(_config["verifier"]):
            frame = frame.f_back
        if frame is None or frame.f_lineno != _config["build_line"]:
            raise RuntimeError("Canonical build caller mismatch")
        if sys.gettrace() is not None:
            raise RuntimeError("Existing trace hook is outside this capture contract")
        _json("BUILD_START.json", {"argv": argv, "cwd": str(Path(cwd).resolve()),
            "verifier_line": frame.f_lineno, "native_command_not_modified": True})
        _target_frame = frame
        frame.f_trace = _trace
        frame.f_trace_lines = True
        sys.settrace(_trace)
    except BaseException as exc:
        _failure(type(exc).__name__ + ": " + str(exc))

def _finish():
    if not _state["captured"] and not _state["error"]:
        _failure("No complete selected build result was returned before normal interpreter exit")

# Additive raw-prefix retention. It never replaces completed-return capture.
PARTIAL_CONTRACT = {
    "schema": "aaec-partial-build-progress-v1",
    "maximum_stream_bytes": 67108864,
    "maximum_total_bytes": 134217728,
    "minimum_free_bytes": 188743680,
    "method": "copy_exact_original_os_read_result_for_selected_Popen_communicate",
    "completed_return_gate_required": True,
    "partial_prefix_is_acceptance": False,
}
_partial = {"calls": 0, "error": None, "streams": {}, "fds": {}, "started": False}
_partial_directory = None
_partial_process = None
_original_communicate = subprocess.Popen.communicate
_original_os_read = os.read
_communicate_code = getattr(subprocess.Popen._communicate, "__code__", None)

def _partial_json(name, value):
    if name not in ("INSTALL.json", "START.json", "END.json", "ERROR.json"):
        raise RuntimeError("Unknown partial capture record")
    raw = (json.dumps(value, indent=2, sort_keys=True) + "\n").encode("utf-8")
    if len(raw) > 65536:
        raise RuntimeError("Partial capture record bound")
    fd = os.open(_partial_directory / name,
                 os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
    with os.fdopen(fd, "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())

def _partial_fail(exc):
    if _partial["error"] is not None:
        return
    _partial["error"] = type(exc).__name__ + ": " + str(exc)
    try:
        _partial_json("ERROR.json", {"status": "FAILED_OR_INCOMPLETE",
            "error": _partial["error"], "native_result_not_modified": True,
            "partial_prefix_is_acceptance": False})
    except Exception:
        pass

def _partial_begin(process, args, kwargs):
    global _partial_process
    _partial["calls"] += 1
    if (_partial["calls"] != 1 or _state["started"] != 1 or _state["error"]
            or _target_frame is None):
        raise RuntimeError("Partial capture requires the one audited build")
    if args not in ((), (None,)) or set(kwargs) - {"timeout"} or kwargs.get("timeout") is not None:
        raise RuntimeError("Unexpected original communicate arguments")
    if process.stdin is not None or process.stdout is None or process.stderr is None or not process.text_mode:
        raise RuntimeError("Expected both original text PIPE streams and no stdin pipe")
    _partial_process = process
    _partial["started"] = True
    for name, pipe in (("stdout", process.stdout), ("stderr", process.stderr)):
        pipe_fd = pipe.fileno()
        if pipe_fd in _partial["fds"] or not stat.S_ISFIFO(os.fstat(pipe_fd).st_mode):
            raise RuntimeError("Expected distinct original PIPE descriptors")
        fd = os.open(_partial_directory / (name + ".raw"),
                     os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        _partial["streams"][name] = {"fd": fd, "bytes": 0, "sha": hashlib.sha256(),
            "reads": 0, "eof": False, "encoding": pipe.encoding, "errors": pipe.errors}
        _partial["fds"][pipe_fd] = name
    _partial_json("START.json", {"schema": PARTIAL_CONTRACT["schema"],
        "input_commit": _config["input_commit"],
        "config_sha256": os.environ["AAEC_FULL_BUILD_CAPTURE_CONFIG_SHA256"],
        "observer_sha256": _config["observer_sha256"],
        "verifier_sha256": _config["verifier_sha256"],
        "argv": process.args, "cwd": _config["lean_directory"],
        "writer_pid": os.getpid(), "build_pid": process.pid,
        "stdout_pipe_fd": process.stdout.fileno(), "stderr_pipe_fd": process.stderr.fileno(),
        "contract": PARTIAL_CONTRACT, "native_command_not_modified": True,
        "stream_semantics": "Raw prefixes copied after original os.read returns. A killed build has no completeness claim."})
    if os.read is not _original_os_read:
        raise RuntimeError("Existing os.read replacement")
    os.read = _partial_read

def _partial_read(fd, count):
    raw = _original_os_read(fd, count)
    name = _partial["fds"].get(fd)
    if name is None:
        return raw
    try:
        caller = sys._getframe(1)
        if caller.f_code is not _communicate_code or caller.f_locals.get("self") is not _partial_process:
            raise RuntimeError("Selected PIPE read came from an unexpected caller")
        if _partial["error"] is not None:
            return raw
        row = _partial["streams"][name]
        if not raw:
            row["reads"] += 1
            row["eof"] = True
            _partial["fds"].pop(fd, None)
            os.fsync(row["fd"])
            return raw
        total = sum(x["bytes"] for x in _partial["streams"].values())
        if (row["bytes"] + len(raw) > MAX_STREAM_BYTES
                or total + len(raw) > MAX_TOTAL_BYTES):
            raise RuntimeError("Partial stream bound exceeded")
        fs = os.statvfs(_partial_directory)
        if fs.f_bavail * fs.f_frsize < PARTIAL_CONTRACT["minimum_free_bytes"] + len(raw):
            raise RuntimeError("Partial capture free-space floor")
        view = memoryview(raw)
        written = 0
        while written < len(raw):
            amount = os.write(row["fd"], view[written:])
            if amount <= 0:
                raise RuntimeError("Partial capture short write made no progress")
            written += amount
        row["sha"].update(raw)
        row["bytes"] += len(raw)
        row["reads"] += 1
    except Exception as exc:
        _partial_fail(exc)
    return raw

def _partial_end(process, returned, result):
    _partial["fds"].clear()
    if os.read is _partial_read:
        os.read = _original_os_read
    elif os.read is not _original_os_read:
        _partial_fail(RuntimeError("os.read changed during original communicate"))
    rows = {}
    buffers = getattr(process, "_fileobj2output", None)
    for name, pipe in (("stdout", process.stdout), ("stderr", process.stderr)):
        row = _partial["streams"].get(name)
        if row is None:
            continue
        try:
            os.fsync(row["fd"])
            os.close(row["fd"])
            row["fd"] = None
        except Exception as exc:
            _partial_fail(exc)
        original_hash = hashlib.sha256()
        original_bytes = 0
        chunks = buffers.get(pipe) if isinstance(buffers, dict) else None
        original_match = isinstance(chunks, list)
        if original_match:
            for chunk in chunks:
                if type(chunk) is not bytes or original_bytes + len(chunk) > MAX_STREAM_BYTES:
                    original_match = False
                    break
                original_hash.update(chunk)
                original_bytes += len(chunk)
        original_match = (original_match and original_bytes == row["bytes"]
            and original_hash.hexdigest() == row["sha"].hexdigest()
            and len(chunks) == row["reads"])
        rows[name] = {"bytes": row["bytes"], "sha256": row["sha"].hexdigest(),
            "reads": row["reads"], "eof": row["eof"],
            "encoding": row["encoding"], "errors": row["errors"],
            "matches_original_communicate_raw_buffer": original_match}
    complete = (returned and type(result) is tuple and len(result) == 2
        and all(isinstance(x, str) for x in result)
        and type(process.returncode) is int and _partial["error"] is None
        and set(rows) == {"stdout", "stderr"}
        and all(x["eof"] and x["matches_original_communicate_raw_buffer"] for x in rows.values()))
    _partial_json("END.json", {"schema": PARTIAL_CONTRACT["schema"],
        "status": "COMPLETE_RAW_COPY" if complete else "FAILED_OR_INCOMPLETE",
        "complete_live_copy": complete, "input_commit": _config["input_commit"],
        "config_sha256": os.environ["AAEC_FULL_BUILD_CAPTURE_CONFIG_SHA256"],
        "argv": process.args, "cwd": _config["lean_directory"],
        "communicate_returned": returned, "returncode": process.returncode,
        "streams": rows, "error": _partial["error"],
        "returned_text_utf8": {"stdout": _identity(result[0].encode("utf-8")),
                              "stderr": _identity(result[1].encode("utf-8"))} if complete else None,
        "completed_return_capture_still_required": True,
        "native_result_not_modified": True, "partial_prefix_is_acceptance": False})

def _partial_communicate(process, *args, **kwargs):
    if process.args != _config["build_argv"]:
        return _original_communicate(process, *args, **kwargs)
    returned = False
    result = None
    try:
        try:
            _partial_begin(process, args, kwargs)
        except Exception as exc:
            _partial_fail(exc)
        result = _original_communicate(process, *args, **kwargs)
        returned = True
        return result
    finally:
        try:
            _partial_end(process, returned, result)
        except BaseException as exc:
            _partial_fail(exc)
        finally:
            _partial["fds"].clear()
            if os.read is _partial_read:
                os.read = _original_os_read
            if subprocess.Popen.communicate is _partial_communicate:
                subprocess.Popen.communicate = _original_communicate

def _partial_install():
    global _partial_directory
    if _config.get("partial_progress_capture") != PARTIAL_CONTRACT:
        raise RuntimeError("Partial progress contract mismatch")
    _partial_directory = Path(_config["partial_output_directory"])
    if (_partial_directory != _partial_directory.resolve()
            or _partial_directory != Path(_config["output_directory"]).parent / "partial_build"
            or not _partial_directory.is_dir() or _partial_directory.is_symlink()
            or any(_partial_directory.iterdir())):
        raise RuntimeError("Expected empty owned partial-build directory")
    if (sys.implementation.name != "cpython" or os.name != "posix"
            or _communicate_code is None
            or not {"os", "read", "_fileobj2output"}.issubset(set(_communicate_code.co_names))
            or subprocess.Popen.communicate is not _original_communicate
            or os.read is not _original_os_read
            or type(_original_os_read).__name__ != "builtin_function_or_method"
            or getattr(_original_os_read, "__module__", None) != "posix"):
        raise RuntimeError("Unsupported partial-copy communication implementation")
    source_path = Path(subprocess.__file__)
    info = source_path.lstat()
    if not stat.S_ISREG(info.st_mode) or info.st_size > 262144:
        raise RuntimeError("Expected bounded regular subprocess source")
    fd = os.open(source_path, os.O_RDONLY | os.O_NOFOLLOW)
    with os.fdopen(fd, "rb") as stream:
        opened = os.fstat(stream.fileno())
        if (opened.st_dev, opened.st_ino, opened.st_size) != (info.st_dev, info.st_ino, info.st_size):
            raise RuntimeError("Subprocess source replaced before recording")
        source = stream.read(262145)
        after = os.fstat(stream.fileno())
    if (len(source) != info.st_size or len(source) > 262144
            or (after.st_size, after.st_mtime_ns) != (opened.st_size, opened.st_mtime_ns)):
        raise RuntimeError("Subprocess source changed while recording")
    _partial_json("INSTALL.json", {"status": "INSTALLED",
        "input_commit": _config["input_commit"], "python_version": sys.version,
        "subprocess_source": _identity(source), "observer_sha256": _config["observer_sha256"],
        "config_sha256": os.environ["AAEC_FULL_BUILD_CAPTURE_CONFIG_SHA256"],
        "contract": PARTIAL_CONTRACT, "method_replacement": "communicate forwarding wrapper",
        "command_arguments_changed": False, "read_return_bytes_changed": False})
    subprocess.Popen.communicate = _partial_communicate

def _install():
    global _config
    config_name = os.environ.get("AAEC_FULL_BUILD_CAPTURE_CONFIG")
    if not config_name:
        return
    path = Path(config_name)
    info = path.lstat()
    if not stat.S_ISREG(info.st_mode) or info.st_size > 65536:
        raise RuntimeError("Capture config is not a bounded regular file")
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != os.environ.get("AAEC_FULL_BUILD_CAPTURE_CONFIG_SHA256"):
        raise RuntimeError("Capture config digest mismatch")
    config = json.loads(raw)
    verifier = Path(config["verifier"])
    if Path(sys.argv[0]).resolve() != verifier:
        return
    _config = config
    if config["schema"] != "aaec-complete-build-capture-v1":
        raise RuntimeError("Capture config schema")
    if sys.argv != config["verifier_argv"]:
        raise RuntimeError("Canonical verifier argv mismatch")
    root = Path(config["repository_root"])
    output = Path(config["output_directory"])
    temporary = Path(os.environ["RUNNER_TEMP"]).resolve()
    if root != Path.cwd().resolve() or verifier != root / "tools/verify.py":
        raise RuntimeError("Canonical verifier path mismatch")
    if Path(config["lean_directory"]) != root / "lean":
        raise RuntimeError("Lean directory mismatch")
    if (output != output.resolve() or not output.is_dir()
            or temporary not in output.parents or output.is_symlink()):
        raise RuntimeError("Capture output must be an existing owned temporary directory")
    if verifier.is_symlink() or not verifier.is_file():
        raise RuntimeError("Verifier is not a regular source file")
    source = verifier.read_bytes()
    if hashlib.sha256(source).hexdigest() != config["verifier_sha256"]:
        raise RuntimeError("Canonical verifier bytes changed")
    if hashlib.sha256(Path(__file__).read_bytes()).hexdigest() != config["observer_sha256"]:
        raise RuntimeError("Observer bytes changed")
    lines = source.decode("utf-8").splitlines()
    if (lines[config["build_line"] - 1] != config["expected_build_line"]
            or lines[config["capture_line"] - 1] != config["expected_capture_line"]
            or config["capture_line"] != config["build_line"] + 1):
        raise RuntimeError("Pinned capture boundary mismatch")
    argv = config["build_argv"]
    if (not isinstance(argv, list) or len(argv) < 3 or argv[:2] != ["lake", "build"]
            or argv[2:] != sorted(set(argv[2:]))
            or not all(isinstance(x, str) and x.startswith("P196.") for x in argv[2:])):
        raise RuntimeError("Expected exact sorted selected Lake modules")
    if sys.gettrace() is not None:
        raise RuntimeError("Existing trace hook")
    _json("INSTALL.json", {"status": "INSTALLED", "input_commit": config["input_commit"],
        "verifier_sha256": config["verifier_sha256"], "observer_sha256": config["observer_sha256"],
        "python_version": sys.version, "argv": sys.argv, "pid": os.getpid()})
    atexit.register(_finish)
    sys.addaudithook(_audit)
    _partial_install()
    _state["installed"] = True

try:
    _install()
except BaseException as error:
    if _config is not None:
        _failure(type(error).__name__ + ": " + str(error))
    raise SystemExit("AAEC complete-build capture initialization failed: " + str(error))
