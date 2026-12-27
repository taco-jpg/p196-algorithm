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
    _state["installed"] = True

try:
    _install()
except BaseException as error:
    if _config is not None:
        _failure(type(error).__name__ + ": " + str(error))
    raise SystemExit("AAEC complete-build capture initialization failed: " + str(error))
