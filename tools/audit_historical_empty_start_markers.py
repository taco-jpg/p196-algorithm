"""Content-bound non-JSON interrupted native receipt markers retained as exact evidence."""
import hashlib
import json
from pathlib import Path

EMPTY_SHA256 = "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
MARKERS = {
    "research/checkpoints/manager599-earlier000-second-native/logs/04_audit.started.json": {
        "manifest": "94cd7129475cb7d6a17c87df47356495e616f719",
        "failure": "logs/04_audit_start_failure.json",
        "failure_blob": "4cde83f3cd07caad5257d3de23c5d59edb76f31c",
        "status": "RUNNER_START_RECORD_ENOSPC_BEFORE_NATIVE",
        "native_field": "lean_process_started",
    },
    "research/checkpoints/manager599-earlier100-u18-physical-witness/logs/03_audit.started.json": {
        "manifest": "653fd75c4b7aeabde1a19b52b5b2497ca0ed5a4e",
        "failure": "logs/03_audit_startup_failure.json",
        "failure_blob": "dcde292369bb03c6ae4449e4f35915d1e4378df2",
        "status": "FAILED_BEFORE_LEAN_LAUNCH",
        "native_field": "native_invoked",
    },
    "research/checkpoints/manager599-u18-binary-pullback/attempts/binary01_terminal_io_failure/binary01_compile.json": {
        "base": "research/checkpoints/manager599-u18-binary-pullback",
        "manifest": "628db2ef30ad411832e60033b582366b40cb04df",
        "failure": "attempts/binary01_terminal_io_failure/OBSERVATION.json",
        "failure_blob": "3dec958177f8d1e8a9c6ba891dbbd9d3a764305f",
        "status": "NATIVE_EXECUTED_TERMINAL_RECEIPT_WRITE_ENOSPC",
        "checks": {"accepted": False, "child_exit_code": "UNKNOWN", "terminal_receipt_bytes": 0},
        "note": "Exact failed terminal receipt write after native execution; child exit and resource outcomes unknown, object unverified, no accepted result."
    },
    "research/checkpoints/manager599-u18-four-inverse-language/attempts/fourinv02_prelaunch_io/fourinv02_compile.started.json": {
        "base": "research/checkpoints/manager599-u18-four-inverse-language",
        "manifest": "a4f333369c141069ecdb8ccfe06847449bd7e2d0",
        "failure": "attempts/fourinv02_prelaunch_io/OBSERVATION.json",
        "failure_blob": "f0a85e28b51b5ca7c50a54f3836a35e6e325cba1",
        "status": "PRELAUNCH_FILESYSTEM_ERROR_NO_NATIVE_DISPATCH",
        "checks": {"lean_native_calls": 0, "started_file_bytes": 0, "terminal_receipt_exists": False},
    },
    "research/checkpoints/manager599-u18-unbounded-width-family/logs/08_proof_audit.started.json": {
        "base": "research/checkpoints/manager599-u18-unbounded-width-family",
        "manifest": "1bdf33089b9313b18f49262ef4c6e8c20e3fc09f",
        "failure": "logs/08_proof_audit.prelaunch_failure.json",
        "failure_blob": "494ce7ea495b96a98872bb85941b2ac0159985a5",
        "status": "PRELAUNCH_FILESYSTEM_FAILURE_NO_LEAN_CALL",
        "checks": {"stage": "08_proof_audit", "started_file_bytes": 0},
    },
}


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def require(condition, message):
    if not condition:
        raise ValueError(message)


def read(root, name):
    path = root / name
    require(path.is_file() and not path.is_symlink()
            and path.resolve().is_relative_to(root.resolve()),
            "Missing/unsafe historical empty-marker dependent file: " + name)
    return path.read_bytes()


def inspect(name, *, root, original_name=None, path_map=None):
    original_name = name if original_name is None else original_name
    if original_name not in MARKERS:
        require(path_map is None, "An unlisted empty marker cannot use a physical path binding")
        return None
    spec = MARKERS[original_name]
    base = spec.get("base", Path(original_name).parent.parent.as_posix())
    rel = Path(original_name).relative_to(base).as_posix()
    manifest_original = base + "/MANIFEST.json"
    failure_original = base + "/" + spec["failure"]
    required = {original_name, manifest_original, failure_original}
    path_map = {key: key for key in required} if path_map is None else path_map
    require(isinstance(path_map, dict) and set(path_map) == required
            and all(isinstance(value, str) for value in path_map.values())
            and len(set(path_map.values())) == len(required)
            and path_map[original_name] == name,
            "Historical empty-marker physical binding differs")
    raw = read(root, name)
    require(raw == b"", "Historical interrupted native receipt marker must retain exact empty bytes")
    manifest_path = path_map[manifest_original]
    raw_manifest = read(root, manifest_path)
    require(blob(raw_manifest) == spec["manifest"], "Historical empty-marker manifest identity differs")
    manifest = json.loads(raw_manifest)
    entries = manifest if isinstance(manifest, list) else manifest["files"]
    matching = [r for r in entries if r.get("path", r.get("checkpoint_path")) in {rel, original_name}]
    require(len(matching) == 1 and matching[0]["bytes"] == 0
            and matching[0]["sha256"] == EMPTY_SHA256,
            "Historical empty-marker manifest does not bind exact retained bytes")
    failure_path = path_map[failure_original]
    raw_failure = read(root, failure_path)
    require(blob(raw_failure) == spec["failure_blob"], "Historical startup failure receipt differs")
    failure = json.loads(raw_failure)
    require(failure["status"] == spec["status"]
            and ("native_field" not in spec or failure[spec["native_field"]] is False)
            and all(failure.get(k) == v for k, v in spec.get("checks", {}).items()),
            "Historical startup failure scope differs")
    return {"path": name, "original_path": original_name,
            "status": "verified-historical-empty-native-receipt-marker",
            "bytes": 0, "sha256": EMPTY_SHA256, "manifest": manifest_path,
            "manifest_git_blob_sha1": spec["manifest"], "failure_receipt": failure_path,
            "failure_receipt_git_blob_sha1": spec["failure_blob"],
            "note": spec.get("note", "Exact pre-native failed-write evidence, not parsed JSON or accepted native result.")}
