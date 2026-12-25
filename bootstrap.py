#!/usr/bin/env python3
"""Materialize pinned continuation controls from the exact controller checkout."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys

REPOSITORY = "taco-jpg/p196-algorithm"
ROOT = Path("/workspace/library-files/.p196-continuation104")
TARGET = Path("/workspace/library-files/.p196-review104")
WORK = ROOT / "continuation_preparation_01"
OUTPUT = WORK / "bootstrap"
BRANCH = "refs/heads/maintenance/subject-migration-final-continuation-20261225"
MAX_BLOB = 32 * 1024**2
MAX_CONTROLS = 128 * 1024**2
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")

class BootstrapError(RuntimeError):
    pass

def need(value, message):
    if not value:
        raise BootstrapError(message)

def pairs(items):
    result = {}
    for key, value in items:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result

def parse(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs,
                      parse_constant=lambda _: (_ for _ in ()).throw(BootstrapError("Nonfinite JSON")))

def encode(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2, allow_nan=False) + "\n").encode()

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def identity(raw):
    return {"bytes": len(raw), "sha256": sha(raw),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def file_identity(path):
    size = path.stat().st_size
    h, g = hashlib.sha256(), hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    count = 0
    with path.open("rb") as stream:
        while chunk := stream.read(1024 * 1024):
            h.update(chunk); g.update(chunk); count += len(chunk)
    need(count == size and path.stat().st_size == size, "File changed during identity read")
    return {"bytes": count, "sha256": h.hexdigest(), "git_blob": g.hexdigest()}

def regular(path):
    need(path.is_absolute() and path.resolve(strict=True) == path, "Noncanonical input path")
    need(stat.S_ISREG(path.lstat().st_mode) and not path.is_symlink(), "Expected regular input")
    return path.read_bytes()

def fresh(path, raw, mode=0o600):
    need(path.parent.resolve(strict=True) == path.parent, "Redirected output ancestry")
    with path.open("xb") as stream:
        stream.write(raw); stream.flush(); os.fsync(stream.fileno())
    path.chmod(mode)

def bind(raw, pin):
    need(set(pin) == {"bytes", "sha256", "git_blob"}, "Source identity fields differ")
    need(type(pin["bytes"]) is int and 0 <= pin["bytes"] <= MAX_BLOB
         and HEX40.fullmatch(pin["git_blob"]), "Invalid source identity")
    actual = identity(raw)
    need(actual["bytes"] == pin["bytes"] and actual["git_blob"] == pin["git_blob"],
         "Source bytes or Git identity differ")
    need(pin["sha256"] is None or (HEX64.fullmatch(pin["sha256"]) and actual["sha256"] == pin["sha256"]),
         "Source SHA256 differs")
    return actual

def relative(value):
    path = PurePosixPath(value)
    need(value and not path.is_absolute() and path.parts and path.as_posix() == value
         and all(x not in (".", "..", ".git") for x in path.parts) and "\\" not in value and "\0" not in value,
         "Invalid source-relative path")
    return path

def select(value, pointer):
    need(isinstance(pointer, list), "Pointer must be explicit")
    for key in pointer:
        if isinstance(value, dict):
            need(type(key) is str and key in value, "Missing JSON member")
        elif isinstance(value, list):
            need(type(key) is int and 0 <= key < len(value), "Invalid JSON array offset")
        else:
            raise BootstrapError("Pointer crosses a scalar")
        value = value[key]
    need(type(value) is str, "Selected embedded source must be complete UTF8 text")
    return value.encode("utf-8")

def main():
    need(sys.flags.optimize == 0, "Assertions must remain enabled")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controller-root", type=Path, required=True)
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--manifest-sha256", required=True)
    args = parser.parse_args()
    source_root = args.controller_root
    need(source_root.is_absolute() and source_root.resolve(strict=True) == source_root
         and (source_root / ".git").is_dir() and not (source_root / ".git").is_symlink(),
         "Real exact controller checkout required")
    for key, value in (("GITHUB_REPOSITORY", REPOSITORY), ("GITHUB_REF", BRANCH),
                       ("GITHUB_EVENT_NAME", "push"), ("GITHUB_JOB", "final_prepare"),
                       ("RUNNER_OS", "Linux"), ("RUNNER_ENVIRONMENT", "github-hosted")):
        need(os.environ.get(key) == value, "Unexpected continuation execution context")
    controller = os.environ.get("GITHUB_SHA", "")
    need(HEX40.fullmatch(controller), "Actual controller commit missing")
    env = {key: value for key, value in os.environ.items()
           if not key.startswith("GIT_") and key not in ("GITHUB_TOKEN", "GH_TOKEN", "PYTHONOPTIMIZE")}
    env.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL="/dev/null",
               GIT_CONFIG_SYSTEM="/dev/null", GIT_NO_REPLACE_OBJECTS="1",
               GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0", GIT_TERMINAL_PROMPT="0")
    def git(*argv):
        result = subprocess.run(["git", "-C", str(source_root), "-c", "core.hooksPath=/dev/null", *argv],
                                env=env, stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=30, check=False)
        need(result.returncode == 0, "Read-only controller Git observation failed")
        return result.stdout
    need(git("rev-parse", "HEAD").decode().strip() == controller, "Controller checkout HEAD differs")
    need(git("status", "--porcelain=v1", "-z", "--untracked-files=all") == b"", "Controller checkout is not clean")
    need(args.manifest.stat().st_size <= MAX_BLOB, "Bootstrap manifest exceeds bound")
    raw = regular(args.manifest)
    need(HEX64.fullmatch(args.manifest_sha256) and sha(raw) == args.manifest_sha256, "Root manifest digest differs")
    need(args.manifest.is_relative_to(source_root), "Manifest is outside controller checkout")
    manifest_name = args.manifest.relative_to(source_root).as_posix()
    need(git("show", controller + ":" + manifest_name) == raw, "Manifest differs from controller commit")
    manifest = parse(raw)
    need(set(manifest) == {"schema", "execution_owner", "controller_binding", "files"}, "Manifest fields differ")
    need(manifest["schema"] == "p196.continuation-bootstrap.v1"
         and manifest["execution_owner"] == "agent:189"
         and manifest["controller_binding"] == "OBSERVED_GITHUB_SHA_OF_THIS_EXACT_CHECKOUT",
         "Bootstrap authority differs")
    need(ROOT.is_dir() and ROOT.resolve(strict=True) == ROOT and not WORK.exists() and not WORK.is_symlink()
         and not TARGET.exists() and not TARGET.is_symlink(), "Fresh isolated continuation namespace required")
    files = manifest["files"]
    need(isinstance(files, list) and 0 < len(files) <= 1000, "Source file universe exceeds bound")
    destinations = set()
    prepared, outer_cache, total = [], {}, 0
    for item in files:
        need(set(item) == {"destination", "mode", "source", "identity"}, "Source record fields differ")
        destination = ROOT.joinpath(*relative(item["destination"]).parts)
        need(destination != ROOT and not destination.is_relative_to(TARGET)
             and not destination.is_relative_to(OUTPUT) and destination not in destinations,
             "Source destination overlaps protected or duplicate path")
        destinations.add(destination)
        need(item["mode"] in (0o644, 0o755), "Unexpected control-file mode")
        spec = item["source"]
        need(set(spec) == {"path", "identity", "pointer"}, "Source locator fields differ")
        source_path = source_root.joinpath(*relative(spec["path"]).parts)
        if source_path not in outer_cache:
            need(source_path.stat().st_size <= MAX_BLOB, "Source container exceeds bound")
            body = regular(source_path)
            bind(body, spec["identity"])
            need(git("show", controller + ":" + spec["path"]) == body, "Source differs from controller commit")
            outer_cache[source_path] = body
            need(sum(len(x) for x in outer_cache.values()) <= MAX_CONTROLS, "Source containers exceed aggregate bound")
        body = outer_cache[source_path]
        bind(body, spec["identity"])
        selected = body if spec["pointer"] is None else select(parse(body), spec["pointer"])
        actual = bind(selected, item["identity"])
        total += len(selected)
        need(total <= MAX_CONTROLS, "Selected control bytes exceed aggregate bound")
        need(not destination.exists() and not destination.is_symlink(), "Existing destination is not owned by bootstrap")
        prepared.append((destination, selected, item["mode"], actual))
    WORK.mkdir(mode=0o700)
    OUTPUT.mkdir(mode=0o700)
    fresh(OUTPUT / "manifest.json", raw)
    receipt = {"schema": "p196.continuation-bootstrap-receipt.v1", "status": "STARTED",
               "controller_commit": controller, "manifest": identity(raw), "execution_owner": "agent:189",
               "installed": [], "python_syntax": [], "canonical_writes": 0, "native_runs": 0,
               "remote_ref_writes": 0, "controller_request_self_reference": False}
    def save():
        pending = OUTPUT / "receipt.pending"
        pending.write_bytes(encode(receipt)); pending.chmod(0o600)
        os.replace(pending, OUTPUT / "receipt.json")
    save()
    try:
        for path, body, mode, actual in prepared:
            path.parent.mkdir(parents=True, exist_ok=True, mode=0o700)
            fresh(path, body, mode)
            need(regular(path) == body and stat.S_IMODE(path.lstat().st_mode) == mode,
                 "Materialized source byte or mode readback differs")
            receipt["installed"].append({"path": str(path), "mode": oct(mode), **actual})
            if path.suffix == ".py":
                compile(body, str(path), "exec", dont_inherit=True, optimize=0)
                receipt["python_syntax"].append({"path": str(path), "status": "passed", **actual})
            save()
        need(git("rev-parse", "HEAD").decode().strip() == controller
             and git("status", "--porcelain=v1", "-z", "--untracked-files=all") == b"",
             "Controller source changed during materialization")
        receipt["status"] = "passed"
        receipt["executed"] = True
    except BaseException as error:
        receipt.update(status="failed", executed=True,
                       error={"type": type(error).__name__, "message": str(error)[:2048]})
        save()
        raise
    save()
    print(json.dumps({"status": receipt["status"], "receipt": str(OUTPUT / "receipt.json"),
                      "installed_files": len(receipt["installed"]),
                      "python_syntax_checks": len(receipt["python_syntax"]),
                      "canonical_writes": 0, "native_runs": 0}, sort_keys=True))
    return 0

if __name__ == "__main__":
    raise SystemExit(main())
