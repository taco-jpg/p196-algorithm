#!/usr/bin/env python3
"""Bind the actual restored-source continuation requests without running their consumers."""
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
ROOT = Path("/workspace/library-files/.p196-review104")
WORK = EXTERNAL / "continuation_preparation_01"
SOURCE_EXPORT_CONTROLLER = "91fbf45d8e46aef4e5ed9ddd9d9ed15abbc46210"
PINS = json.loads(r'''{
  "restoration_binder": {
    "path": "/workspace/library-files/.p196-continuation104/continuation_preparation_01/controls/bind_retained_export_restoration.py",
    "bytes": 43091,
    "sha256": "d88020d9b5df3eb0e351723aff3523697886b37c242201a09bc4ab698cbe6237",
    "git_blob": "16e2373d59241340e91e834f0ce4f032a85ec1a7"
  },
  "restorer": {
    "path": "/workspace/library-files/.p196-continuation104/continuation_preparation_01/controls/restore_workspace.py",
    "git_blob": "4dead009193c3f52f6e4dd1b7c9ef10ef17eeae3",
    "bytes": 52276,
    "sha256": "9a579971849a1c3caf58fe8e85ad86de7cdbff857bb90e53ffc1ff6b7d5ab490"
  },
  "intake": {
    "path": "/workspace/library-files/.p196-continuation104/continuation_preparation_01/controls/intake_export_diagnostic.py",
    "bytes": 22111,
    "sha256": "a62bc92f6689e9d639f7ae2099e41b2683e9bc79b88dfcf30dc7c7567683d588",
    "git_blob": "9fe78f1cb215f2cd49a7f2212a253837fd0a3804"
  },
  "materializer_safety": {
    "path": "/workspace/library-files/.p196-continuation104/continuation_preparation_01/controls/materializer_safety.py",
    "git_blob": "81ef9011b7010ac3558b26ac6e7a9583000f0403",
    "bytes": 69623,
    "sha256": "759bcd8f64ef8d4a711180c912dd4e627900090470e51fd6eecfd9654a3b6454"
  },
  "exporter": {
    "path": "/workspace/library-files/.p196-continuation104/continuation_preparation_01/controls/export_workspace.py",
    "git_blob": "eaaa2afa07fce8a7742d45f59418edcff9843356",
    "bytes": 23550,
    "sha256": "81da48946bf8bcf9e410307348fec3327f76dfa68570e49a278b5e739d601c8b"
  },
  "op6_template": {
    "path": "/workspace/library-files/.p196-continuation104/continuation_preparation_01/inputs/operational-custody-caller.template.json",
    "git_blob": "66f8163a26ad8308d5e5e853cccf25547c5fbd76",
    "bytes": 497,
    "sha256": "2e4d10536ebcf72e4e0f572b326f2bda5fb3df9002fd26154d5ffe93c83a10fc"
  },
  "diagnostic_contract": {
    "path": "/workspace/library-files/.p196-continuation104/continuation_preparation_01/controls/inspect_retained_export_contract.py",
    "bytes": 62237,
    "sha256": "46d37bb96a9cbeb258989e797ebcf211685aec273e99ed5401106fd8dd1e3d89",
    "git_blob": "89d3ef6a522dab635091c7b801dc473c819ea3b9"
  }
}''')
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


def observed(path, expected=None):
    need(path.stat().st_size <= MAX_INPUT, "Runtime binding input exceeds its bound")
    raw, mode = read(path)
    pin = {"path": str(path), **identity(raw)}
    if expected is not None:
        need(pin == expected, "Exact runtime binding input differs: " + str(path))
    return raw, pin, mode

def absent(path):
    need(not path.exists() and not path.is_symlink(), "Fresh output required: " + str(path))

def fresh(path, raw):
    need(path.parent.resolve(strict=True) == path.parent, "Redirected output parent")
    with os.fdopen(os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600), "wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    need(read(path, 0o600)[0] == raw, "Actual request output readback differs")
    return {"path": str(path), **identity(raw)}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--kind", choices=("restoration", "operational6"), required=True)
    args = parser.parse_args()
    output = EXTERNAL / "caller_requests" / args.kind
    owned = False
    try:
        need(sys.flags.isolated == 1 and sys.flags.optimize == 0 and sys.dont_write_bytecode
             and os.environ.get("PYTHONOPTIMIZE") == "0", "Explicit nonoptimized isolated Python -B is required")
        for name, expected in (
                ("GITHUB_REPOSITORY", "taco-jpg/p196-algorithm"),
                ("GITHUB_REF", "refs/heads/maintenance/subject-migration-final-continuation-20261225"),
                ("GITHUB_JOB", "final_prepare"), ("GITHUB_EVENT_NAME", "push")):
            need(os.environ.get(name) == expected, "Actual source restoration context differs")
        controller = os.environ.get("GITHUB_SHA", "")
        need(re.fullmatch(r"[0-9a-f]{40}", controller) is not None, "Actual controller identity is missing")
        boot_raw, boot_pin, _ = observed(WORK / "bootstrap/receipt.json")
        bootstrap = strict(boot_raw)
        need(bootstrap.get("status") == "passed" and bootstrap.get("executed") is True
             and bootstrap.get("controller_commit") == controller
             and bootstrap.get("execution_owner") == "agent:189", "Actual bootstrap has not passed")
        self_path = Path(__file__).absolute()
        self_raw, self_pin, self_mode = observed(self_path)
        own = [row for row in bootstrap["installed"] if row["path"] == str(self_path)]
        need(len(own) == 1 and self_mode == 0o644
             and all(own[0][key] == self_pin[key] for key in ("bytes", "sha256", "git_blob")),
             "Executed request binder is not the actual reviewed bootstrap input")
        need(EXTERNAL.resolve(strict=True) == EXTERNAL and EXTERNAL.is_dir(),
             "Canonical external namespace is required")
        if not output.parent.exists():
            output.parent.mkdir(mode=0o700)
        need(output.parent.resolve(strict=True) == output.parent and not output.parent.is_symlink(),
             "Redirected request directory")
        absent(output)
        output.mkdir(mode=0o700)
        owned = True
        reads = [{"role": "bootstrap", **boot_pin}, {"role": "executed request binder", **self_pin}]
        source_pins = {}
        for label, expected in PINS.items():
            raw, actual, mode = observed(Path(expected["path"]), expected)
            installed = [row for row in bootstrap["installed"] if row["path"] == actual["path"]]
            need(mode == 0o644 and len(installed) == 1
                 and all(installed[0][key] == actual[key] for key in ("bytes", "sha256", "git_blob")),
                 "Pinned control was not installed by this exact bootstrap")
            reads.append({"role": label, **actual})
            source_pins[label] = actual
        if args.kind == "restoration":
            absent(ROOT)
            intake_request_raw, intake_request, _ = observed(EXTERNAL / "retained_export_diagnostic_intake/request.json")
            intake_raw, intake_receipt, _ = observed(EXTERNAL / "retained_export_diagnostic_intake/receipt.json")
            q, result = strict(intake_request_raw), strict(intake_raw)
            need(q["controller"]["commit"] == controller
                 and result["status"] == "passed" and result["executed"] is True
                 and result["controller"] == q["controller"]
                 and result["request"] == identity(intake_request_raw),
                 "Actual one-artifact intake has not passed")
            need(len(q["artifacts"]) == 1
                 and q["artifacts"][0]["label"] == "source-export-diagnostic"
                 and q["artifacts"][0]["controller_commit"] == "11674cc2d2bf05dae016174bdc73694001efba67"
                 and q["artifacts"][0]["artifact_id"] != 17847969359,
                 "The retained diagnostic wrapper differs or directly reacquires the original primary")
            reads.extend([{"role": "actual intake request", **intake_request},
                          {"role": "actual intake receipt", **intake_receipt}])
            request = {
                "schema": "p196.retained-diagnostic-workspace-restoration-binding.request.v1",
                "binder_source": source_pins["restoration_binder"],
                "restorer_source": source_pins["restorer"],
                "helper_sources": {name: source_pins[name] for name in ("materializer_safety", "exporter")},
                "intake_source": source_pins["intake"],
                "intake_request": intake_request, "intake_receipt": intake_receipt,
                "source_export_controller": SOURCE_EXPORT_CONTROLLER,
                "diagnostic_source": source_pins["diagnostic_contract"],
                "diagnostic_controller": q["artifacts"][0]["controller_commit"]}
            inverse = None
        else:
            template_raw, _, _ = observed(Path(PINS["op6_template"]["path"]), PINS["op6_template"])
            template = strict(template_raw)
            need(set(template) == {"schema", "restoration_receipt", "source_materialization_receipt"}
                 and template["schema"] == "p196.operational-custody-six.restored-caller-request.v1",
                 "Original operational6 caller template differs")
            request = strict(template_raw)
            for key in ("restoration_receipt", "source_materialization_receipt"):
                declared = template[key]
                need(set(declared) == {"path", "bytes", "sha256", "git_blob"}
                     and all(declared[name] is None for name in ("bytes", "sha256", "git_blob")),
                     "Original caller-template identity was already filled")
                actual_raw, actual, _ = observed(Path(declared["path"]))
                request[key] = actual
                reads.append({"role": key, **actual})
                if key == "restoration_receipt":
                    restored = strict(actual_raw)
                    need(restored.get("executed") is True
                         and restored.get("status") == "NEW_SOURCE_PREPARATION_WORKSPACE_RESTORED_NOT_ACCEPTED"
                         and restored.get("restorer_source") ==
                         {name: source_pins["restorer"][name] for name in ("bytes", "sha256", "git_blob")},
                         "Actual accepted-source restoration is incomplete")
            need(restored["retained_materializer_receipt"] == request["source_materialization_receipt"],
                 "Restored source does not bind the original materialization receipt")
            inverse = strict(encoded(request))
            for key in ("restoration_receipt", "source_materialization_receipt"):
                inverse[key] = template[key]
            need(inverse == template, "Runtime binding altered an unrelated caller field")
            fresh(output / "original-template.json", template_raw)
        for item in reads:
            expected = {key: item[key] for key in ("path", "bytes", "sha256", "git_blob")}
            observed(Path(item["path"]), expected)
        actual_request = fresh(output / "request.json", encoded(request))
        receipt = {
            "schema": "p196.source-restoration.actual-caller-request.v1",
            "status": "BOUND_NOT_EXECUTED", "executed": True, "kind": args.kind,
            "controller_commit": controller, "self_source": self_pin,
            "bootstrap_receipt": boot_pin, "actual_request": actual_request,
            "original_input_identities": reads,
            "runtime_identity_template_inverse_equal": None if inverse is None else True,
            "request_consumer_invocations": 0, "canonical_writes": 0,
            "native_runs": 0, "artifact_acquisitions": 0, "remote_ref_writes": 0,
            "component_acceptance": None, "main_publication": None, "P196": "UNRESOLVED"}
        receipt_pin = fresh(output / "receipt.json", encoded(receipt))
        print(json.dumps({"status": receipt["status"], "kind": args.kind,
                          "request": actual_request, "receipt": receipt_pin}, sort_keys=True))
        return 0
    except BaseException as error:
        failure = {
            "schema": "p196.source-restoration.actual-caller-request.failure.v1",
            "status": "FAILED_WITHOUT_CONSUMER_EXECUTION", "kind": args.kind,
            "error": {"type": type(error).__name__, "message": str(error)[:2048]},
            "traceback": traceback.format_exc(), "owned_output": owned,
            "canonical_writes": 0, "native_runs": 0, "artifact_acquisitions": 0,
            "remote_ref_writes": 0, "component_acceptance": None}
        if owned:
            try:
                fresh(output / "failure.json", encoded(failure))
            except BaseException as evidence_error:
                failure["failure_receipt_error"] = type(evidence_error).__name__
        print(json.dumps(failure, ensure_ascii=False), file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
