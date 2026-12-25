#!/usr/bin/env python3
"""Bind only current controller and wrapper descriptors in the retained recovery template."""
from __future__ import annotations
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import sys
import traceback

EXTERNAL = Path("/workspace/library-files/.p196-continuation104")
WORK = EXTERNAL / "continuation_preparation_01"
CONFIG = {
    "recovery": ("retained-source-recovery.template.json",
                 ("wrapper_request", "wrapper_receipt")),
}
MAX_INPUT = 16 * 1024**2

def need(condition, message):
    if not condition:
        raise RuntimeError(message)

def identity(raw):
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def stamp(info):
    return (info.st_dev, info.st_ino, info.st_size, info.st_mtime_ns,
            info.st_ctime_ns, stat.S_IMODE(info.st_mode))

def read(path, mode=None):
    need(path.is_absolute() and path.resolve(strict=True) == path, 'Redirected input: ' + str(path))
    fd = os.open(path, os.O_RDONLY | getattr(os, 'O_NOFOLLOW', 0))
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode), 'Nonregular input: ' + str(path))
        if mode is not None:
            need(stat.S_IMODE(before.st_mode) == mode, 'Input mode differs: ' + str(path))
        with os.fdopen(fd, 'rb', closefd=False) as stream:
            raw = stream.read()
        need(len(raw) == before.st_size and stamp(os.fstat(fd)) == stamp(before)
             and stamp(path.lstat()) == stamp(before), 'Input changed during read: ' + str(path))
        return raw, stat.S_IMODE(before.st_mode)
    finally:
        os.close(fd)

def descriptor(path):
    need(path.is_absolute() and path.resolve(strict=True) == path, 'Redirected artifact: ' + str(path))
    fd = os.open(path, os.O_RDONLY | getattr(os, 'O_NOFOLLOW', 0))
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode), 'Nonregular artifact: ' + str(path))
        sha256 = hashlib.sha256()
        git_blob = hashlib.sha1(b'blob ' + str(before.st_size).encode() + b'\0')
        count = 0
        with os.fdopen(fd, 'rb', closefd=False) as stream:
            for chunk in iter(lambda: stream.read(1024 * 1024), b''):
                count += len(chunk)
                sha256.update(chunk)
                git_blob.update(chunk)
        need(count == before.st_size and stamp(os.fstat(fd)) == stamp(before)
             and stamp(path.lstat()) == stamp(before), 'Artifact changed during read: ' + str(path))
        return {'path': str(path), 'bytes': count, 'sha256': sha256.hexdigest(),
                'git_blob': git_blob.hexdigest(), 'filesystem_mode': stat.S_IMODE(before.st_mode)}
    finally:
        os.close(fd)

def strict(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result, 'Duplicate JSON key')
            result[key] = value
        return result
    def invalid(value):
        raise ValueError('Nonfinite JSON constant: ' + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)

def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2, allow_nan=False) + '\n').encode()


def bounded(path):
    need(path.is_absolute() and path.resolve(strict=True) == path
         and stat.S_ISREG(path.lstat().st_mode) and path.stat().st_size <= MAX_INPUT,
         "Canonical bounded regular binding input required")
    return read(path)

def fresh(path, raw):
    need(path.parent.resolve(strict=True) == path.parent, "Redirected request output ancestry")
    with os.fdopen(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    need(read(path, 0o600)[0] == raw, "Request output readback differs")
    return {"path": str(path), **identity(raw)}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kind", choices=tuple(CONFIG), required=True)
    args = parser.parse_args()
    output = EXTERNAL / "caller_requests" / args.kind
    owned = False
    try:
        need(sys.flags.isolated == 1 and sys.flags.optimize == 0 and sys.dont_write_bytecode
             and os.environ.get("PYTHONOPTIMIZE") == "0", "Nonoptimized isolated Python -B is required")
        for name, expected in (
                ("GITHUB_REPOSITORY", "taco-jpg/p196-algorithm"),
                ("GITHUB_REF", "refs/heads/maintenance/subject-migration-final-continuation-20261225"),
                ("GITHUB_JOB", "final_prepare"), ("GITHUB_EVENT_NAME", "push")):
            need(os.environ.get(name) == expected, "Actual continuation context differs")
        commit = os.environ.get("GITHUB_SHA", "")
        need(re.fullmatch(r"[0-9a-f]{40}", commit) is not None, "Actual controller identity missing")
        boot_raw, _ = bounded(WORK / "bootstrap/receipt.json")
        bootstrap = strict(boot_raw)
        need(bootstrap.get("executed") is True and bootstrap.get("status") == "passed"
             and bootstrap.get("controller_commit") == commit
             and bootstrap.get("execution_owner") == "agent:99", "Exact bootstrap has not passed")
        name, allowed = CONFIG[args.kind]
        template_path = WORK / "inputs" / name
        self_path = Path(__file__).absolute()
        verified_bodies = {}
        for path in (self_path, template_path):
            raw, mode = bounded(path)
            installed = [row for row in bootstrap["installed"] if row["path"] == str(path)]
            pin = identity(raw)
            need(mode == 0o644 and len(installed) == 1
                 and all(installed[0][key] == pin[key] for key in pin),
                 "Executed binder or exact template is not bootstrap-bound")
            verified_bodies[str(path)] = raw
        self_raw = verified_bodies[str(self_path)]
        template_raw = verified_bodies[str(template_path)]
        template = strict(template_raw)
        need(type(template) is dict
             and template.get("schema") == "p196.retained-source-recovery.request.v1"
             and set(template) == {"schema", "controller", "self_source", "wrapper_source",
                                   "diagnostic_packet", "wrapper_request", "wrapper_receipt"},
             "Reviewed recovery request template shape differs")
        controller = template["controller"]
        need(controller == {
            "repository": "taco-jpg/p196-algorithm",
            "commit": None,
            "ref": "refs/heads/maintenance/subject-migration-final-continuation-20261225",
            "job": "final_prepare", "execution_owner": "agent:99"},
            "Recovery controller template differs")
        request = strict(template_raw)
        request["controller"]["commit"] = commit
        watched = []
        changes = []
        for key, declared in template.items():
            if not isinstance(declared, dict) or "path" not in declared:
                continue
            need(set(declared) in (
                    {"path", "bytes", "sha256", "git_blob"},
                    {"path", "bytes", "sha256", "git_blob", "filesystem_mode"}),
                 "Unsupported request descriptor fields")
            path = Path(declared["path"])
            raw, mode = bounded(path)
            actual = {"path": str(path), **identity(raw)}
            if "filesystem_mode" in declared:
                actual["filesystem_mode"] = mode
            if key in allowed:
                need(all(declared[field] is None for field in ("bytes", "sha256", "git_blob")),
                     "Actual descriptor identity was already bound")
                need("filesystem_mode" not in declared or declared["filesystem_mode"] is None
                     or declared["filesystem_mode"] == mode, "Declared filesystem mode differs")
                request[key] = actual
                changes.append(key)
            else:
                need(declared == actual, "Fixed reviewed descriptor differs: " + key)
            watched.append({"field": key, **actual})
        need(set(changes) == set(allowed) and len(changes) == len(allowed),
             "Actual descriptor binding scope differs")
        inverse = strict(encoded(request))
        for key in allowed:
            inverse[key] = template[key]
        inverse["controller"]["commit"] = None
        need(inverse == template, "Actual recovery binding altered an unrelated field")
        if not output.parent.exists():
            output.parent.mkdir(mode=0o700)
        need(output.parent.resolve(strict=True) == output.parent
             and not output.exists() and not output.is_symlink(), "Fresh request namespace required")
        output.mkdir(mode=0o700)
        owned = True
        fresh(output / "original-template.json", template_raw)
        for row in watched:
            raw, mode = bounded(Path(row["path"]))
            need(identity(raw) == {key: row[key] for key in ("bytes", "sha256", "git_blob")}
                 and ("filesystem_mode" not in row or row["filesystem_mode"] == mode),
                 "Bound input changed while emitting actual request")
        need(bounded(self_path)[0] == self_raw
             and bounded(template_path)[0] == template_raw
             and bounded(WORK / "bootstrap/receipt.json")[0] == boot_raw,
             "Bootstrap-bound source, template or bootstrap receipt changed")
        request_pin = fresh(output / "request.json", encoded(request))
        receipt = {
            "schema": "p196.retained-source-recovery.actual-request-binding.v1",
            "status": "BOUND_NOT_EXECUTED", "executed": True, "kind": args.kind,
            "controller_commit": commit,
            "original_template": {"path": str(template_path), **identity(template_raw)},
            "self_source": {"path": str(self_path), **identity(self_raw)},
            "actual_request": request_pin, "changed_descriptors": changes,
            "changed_controller_field": ["controller", "commit"],
            "controller_before": None, "controller_after": commit,
            "complete_template_inverse_equal": True, "observed_inputs": watched,
            "consumer_invocations": 0, "canonical_writes": 0, "native_runs": 0,
            "artifact_acquisitions": 0, "remote_ref_writes": 0,
            "actual_independent_component_acceptance": None, "main_publication": None}
        receipt_pin = fresh(output / "receipt.json", encoded(receipt))
        print(json.dumps({"status": receipt["status"], "kind": args.kind,
                          "request": request_pin, "receipt": receipt_pin}, sort_keys=True))
        return 0
    except BaseException as error:
        failure = {
            "schema": "p196.retained-source-recovery.actual-request-binding.failure.v1",
            "status": "FAILED_WITHOUT_CONSUMER_EXECUTION", "kind": args.kind,
            "error": {"type": type(error).__name__, "message": str(error)[:2048]},
            "traceback": traceback.format_exc(), "owned_output": owned,
            "canonical_writes": 0, "native_runs": 0, "artifact_acquisitions": 0,
            "remote_ref_writes": 0}
        if owned:
            try:
                fresh(output / "failure.json", encoded(failure))
            except BaseException as evidence_error:
                failure["failure_receipt_error"] = type(evidence_error).__name__
        print(json.dumps(failure), file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
