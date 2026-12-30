#!/usr/bin/env python3
"""Exactly12 mocked cases for the frozen Head13 Data artifact-custody reader.

Only source and pinned metadata may be read from the staged gate. Every archive,
member payload, Data object, signed location and token used below is invented.
Network, subprocess and raw-object gzip expansion remain denied unless a case
installs an explicit local mock. Do not execute during source preparation.
"""
import argparse
import base64
import contextlib
import copy
import gzip
import hashlib
import importlib.util
import io
import json
import os
import socket
import stat
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request
import zipfile
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

READER_PIN = {
    "git_blob": "51be400749763725cf50e682d210cf8e6edcca52",
    "bytes": 52574,
    "sha256": "bac86fb72dac1eb0707e8d216557de0c25be0dafbb49dd00e6fd96acd4dc7bb0"
}
CONTRACT_PIN = {
    "git_blob": "fb95a043f59910a73a9db5a048f8a3c00841a6e3",
    "bytes": 9080,
    "sha256": "d65df8361fb1295d0916f6423217881a7c0f59ab11f77ea1b58ec60f5977f31a"
}
BASELINE_SOURCE_PEER_PIN = {
    "git_blob": "cf2256a856db01c85f5299813f6e93e86b7498d2",
    "bytes": 5050,
    "sha256": "a552cdcddfb7b18d8c1ae52f6b10801531072fc4d50e574206856b5f9b379294"
}
HISTORY_PINS = {
    "ORIGINAL_RESULT.json": {
        "git_blob": "d46ecfc3168db9f9ab23b04eb57b78697b5846b7",
        "bytes": 115472,
        "sha256": "fb986882c6e2b78f0c7ad915d08a4bf03554903356c2b8f823ba083ea654718d"
    },
    "ORIGINAL_AUTHENTICATION.json": {
        "git_blob": "11f4a8bcbbf366d22e6cc95edf70c95667ca14c7",
        "bytes": 38182,
        "sha256": "1709f4a617541c0499f6fb4f056935495a3cff02cbd55276af2965977a0addf6"
    },
    "ORIGINAL_RUN.json": {
        "git_blob": "0b960ae6dc830456b130a6995813a2bd35626ee2",
        "bytes": 12627,
        "sha256": "e169de5c90eabf97ba550f3bcce929e01a2ffd956c163c39ef4a1b47c148cab1"
    },
    "ORIGINAL_JOBS.json": {
        "git_blob": "a1b3b84ceacffb848b0b537b9ddfbc599cd55d8b",
        "bytes": 2324,
        "sha256": "ae1a366ed0cfdfbfbf009db1329ba34ee1b72e943a77d7e28e41f5697bfb3941"
    },
    "ORIGINAL_ARTIFACT_METADATA.json": {
        "git_blob": "338b9e70c78f8c4a66c49d9992df7cd7fb81c890",
        "bytes": 811,
        "sha256": "551c1af812ef41c59c22770592ca2cec37c27fee7f2672d2574bf68ea1372588"
    },
    "ORIGINAL_INPUTS.json": {
        "git_blob": "a4ef0ce8906b98d7be26f38b2962d5e5815d4493",
        "bytes": 67943,
        "sha256": "49da724a06b23f458b1f80c27aa1c3f8103cbf8770b37ebcf4f7e54c76839672"
    },
    "ORIGINAL_HANDOFF.json": {
        "git_blob": "1e19b08bc29d0ac3552e7da47409c6b2054aa876",
        "bytes": 8032,
        "sha256": "eee5c9415ee2a8c2a09196c80270b405d7fbdb45ebb4c2d6ef9fdd3ab29b7586"
    },
    "ORIGINAL_DIAGNOSTICS.json": {
        "git_blob": "c8022655bf4f318ef02303ca11b69bdc057e8b93",
        "bytes": 7159,
        "sha256": "567fe950316dc552b8e4a6259ec5ba191175b17ed11c32934ee25e95ea31c2eb"
    }
}
REQUIRED_TESTS = 12
FAKE_TOKEN = "INVENTED_FIXTURE_TOKEN_NOT_A_CREDENTIAL"
FAKE_LOCATION = "https://synthetic.blob.core.windows.net/invented/archive?sig=FIXTURE_ONLY"
EVIDENCE = "p196-head25-thirteen-cover-two-source-evidence/"
CONTROL = "p196-head25-thirteen-cover-two-source-control/"
FIXTURES = "p196-head25-thirteen-cover-two-source-fixtures/"
FORBIDDEN_ATTEMPTS = []

def require(condition, message):
    if not condition:
        raise AssertionError(message)


def pins(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def json_bytes(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def rejects(call, kind=RuntimeError, fragment=None):
    try:
        call()
    except kind as error:
        if fragment is not None:
            require(fragment in str(error), "expected rejection category")
        return error
    raise AssertionError("required rejection did not occur")


def forbidden(*args, **kwargs):
    FORBIDDEN_ATTEMPTS.append("DENIED_BEFORE_EXTERNAL_ACTION")
    raise AssertionError("real network or subprocess forbidden in synthetic fixtures")


@contextlib.contextmanager
def deny_external_io():
    entries = [
        (socket, "create_connection"), (socket.socket, "connect"),
        (socket.socket, "connect_ex"), (socket.socket, "sendto"),
        (urllib.request, "urlopen"), (urllib.request.OpenerDirector, "open"),
        (subprocess, "run"), (subprocess, "Popen"), (os, "system"), (os, "popen"),
        (gzip, "decompress"),
    ]
    entries.extend((os, name) for name in (
        "execl", "execle", "execlp", "execlpe", "execv", "execve", "execvp", "execvpe",
        "spawnl", "spawnle", "spawnlp", "spawnlpe", "spawnv", "spawnve", "spawnvp",
        "spawnvpe", "posix_spawn", "posix_spawnp") if hasattr(os, name))
    with contextlib.ExitStack() as stack:
        for owner, name in entries:
            stack.enter_context(mock.patch.object(owner, name, side_effect=forbidden))
        yield


class Response:
    def __init__(self, raw=b"", status=200, headers=None):
        self.raw = io.BytesIO(raw)
        self.status = status
        self.headers = {} if headers is None else headers
        self.read_sizes = []
        self.closed = False

    def read(self, size):
        self.read_sizes.append(size)
        return self.raw.read(size)

    def close(self):
        self.closed = True

    def __enter__(self):
        return self

    def __exit__(self, *args):
        self.close()


class SequenceClock:
    def __init__(self, values):
        self.values = list(values)
        self.index = 0

    def __call__(self):
        require(self.index < len(self.values), "unexpected extra clock read")
        value = self.values[self.index]
        self.index += 1
        return value


class BrokenResponse(Response):
    def __init__(self, prefix, error):
        super().__init__(prefix)
        self.error = error

    def read(self, size):
        if self.raw.tell() == len(self.raw.getvalue()):
            raise self.error
        return super().read(size)


def load_context(reader_path):
    raw = reader_path.read_bytes()
    require(pins(raw) == READER_PIN, "frozen Head13 artifact reader identity")
    spec = importlib.util.spec_from_file_location("head13_data_custody_fixture_reader", reader_path)
    require(spec is not None and spec.loader is not None, "reader import specification")
    api = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(api)
    gate = reader_path.parent
    cfg = api.strict_json((gate / "INPUTS.json").read_bytes())
    require(cfg["reader"] == READER_PIN and cfg["contract"] == CONTRACT_PIN
            and cfg["bindings"] == HISTORY_PINS,
            "exact frozen reader, contract and eight metadata bindings")
    contract_raw = (gate / "CONTRACT.json").read_bytes()
    require(pins(contract_raw) == CONTRACT_PIN, "staged immutable contract")
    contract = api.strict_json(contract_raw)
    require(contract["reader"] == READER_PIN
            and contract["baseline_reader_peer"] == BASELINE_SOURCE_PEER_PIN,
            "current reader and retained baseline peer are distinct")
    require(pins((gate / "SOURCE_PEER.json").read_bytes()) == cfg["source_peer"],
            "current reader peer is pinned by final immutable INPUTS")
    require(pins(Path(__file__).read_bytes()) == cfg["tests"], "current staged fixture identity")
    history = {}
    for name, expected in HISTORY_PINS.items():
        history[name] = (gate / name).read_bytes()
        require(pins(history[name]) == expected, "whole staged history metadata identity")
    require(api.BINDINGS == HISTORY_PINS and cfg["target"] == api.TARGET
            and cfg["limits"] == api.LIMITS and cfg["selected_members"] == api.EXPECTED_SELECTED
            and len(api.EXPECTED_SELECTED) == 13 and len(api.ORIGINAL_OBJECT_PATHS) == 2
            and cfg["required_synthetic_tests"] == 12
            and cfg["current_archive_transfer_ordinal"] == 1,
            "fixed artifact target, thirteen selected members and two raw headers")
    return SimpleNamespace(api=api, cfg=cfg, gate=gate, reader_path=reader_path,
                           reader_raw=raw, history=history)


def archive_bytes(members, directories=False):
    buffer = io.BytesIO()
    with zipfile.ZipFile(buffer, "w", compression=zipfile.ZIP_DEFLATED) as archive:
        if directories:
            for name in sorted({n.split("/")[0] + "/" for n in members}):
                archive.writestr(name, b"")
        for name, data in members.items():
            archive.writestr(name, data)
    return buffer.getvalue()


def invented_bundle(ctx):
    api = ctx.api
    target = copy.deepcopy(api.TARGET)
    raw_object = b"INVENTED DATA OBJECT ONLY\r\n" + "\u4f60\u597d\u03bb".encode("utf-8") + b"\n"
    compressed = gzip.compress(raw_object, compresslevel=6, mtime=0)
    target["data_object"] = pins(raw_object)
    data_stdout, data_stderr = b"", b""
    cover_stdout, cover_stderr = b"INVENTED FAILED COVER\n", b"INVENTED FAILURE ONLY\n"
    data_process = {"returncode": 0, "termination": None,
                    "stdout": pins(data_stdout), "stderr": pins(data_stderr)}
    cover_process = {"returncode": 1, "termination": None,
                     "stdout": pins(cover_stdout), "stderr": pins(cover_stderr)}
    data = {"module": target["data_module"], "source": target["data_source"],
            "source_git_blob": target["data_source"]["git_blob"],
            "object": target["data_object"], "retained_original_object": target["data_object"],
            "status": "OFFICIAL_COMPILE_AND_PRINTED_AXIOMS_PASS", "execution": data_process, "axioms": []}
    cover = {"module": target["cover_module"], "source": target["cover_source"],
             "status": "OFFICIAL_COMPILE_FAILED", "execution": cover_process}
    result = {
        "schema": "p196-head25-thirteen-cover-two-source-verification-result-v1",
        "status": "SUBJECT_FAILURES_PRESERVED",
        "activation": {"commit": target["head_sha"], "run_id": str(target["run_id"]), "run_attempt": 1},
        "subjects": [data, cover], "native_invocations": 2, "completed_process_records": 2,
        "current_source_first_invocations": 1, "observed_failure_repair_invocations": 1,
        "restored_original_count": 57, "old_source_compiles": 0, "old_proof_replays": 0,
        "accepted_original_recompiles": 0, "native195_raw_objects_adopted": 0,
        "canonical_acceptance": False, "ledger_changed": False,
    }
    inputs = {"ready": True, "required_synthetic_tests": 37,
              "controller": pins(b"INVENTED CONTROLLER SOURCE"),
              "tests": pins(b"INVENTED FIXTURE SOURCE"),
              "restoration": pins(b"INVENTED RESTORATION METADATA"),
              "staged_metadata_bindings": {"invented.json": pins(b"INVENTED METADATA")}}
    fixtures = {
        "schema": "p196-cp114-synthetic-controller-fixtures-v1", "status": "PASS",
        "tests_run": 37, "required_tests": 37, "failures": [], "errors": [], "skipped": [],
        "controller": inputs["controller"], "tests": inputs["tests"], "restoration": inputs["restoration"],
        "original_payloads_read": 0, "original_archives_opened": 0, "network_requests": 0, "Lean_invocations": 0,
    }
    ast_record = {
        "schema": "p196-head25-thirteen-cover-two-hosted-ast-preflight-v1",
        "status": "EXACT_TWO_FROZEN_PYTHON_SOURCES_PARSED",
        "metadata_files": len(inputs["staged_metadata_bindings"]),
        "controller_invocations": 0, "lean_invocations": 0,
        "records": [{"filename": filename, "bytes": inputs[field]["bytes"], "sha256": inputs[field]["sha256"]}
                    for filename, field in (("controller.py", "controller"), ("tests.py", "tests"))],
    }
    outer = {"schema": "p196-cp114-outer-controller-process-v1",
             "run_id": str(target["run_id"]), "run_attempt": "1",
             "returncode": 1, "stdout_tee_returncode": 0,
             "wall_limit_minutes": 185, "kill_grace_seconds": 15, "elapsed_seconds": 1.0}
    envelope = {
        "schema": "p196-cp114-original-official-object-v1", "module": target["data_module"],
        "source": target["data_source"], "original_object": target["data_object"],
        "encoding": "gzip+base64", "compressed_bytes": len(compressed),
        "compressed_sha256": hashlib.sha256(compressed).hexdigest(),
        "data": base64.b64encode(compressed).decode("ascii"), "execution": data_process,
        "old_object_recompiled": False, "canonical_acceptance": False,
        "inherited_research_distribution_qualification_preserved": True,
    }
    envelope_raw = json_bytes(envelope)
    target["envelope_bytes"] = len(envelope_raw)
    members = {
        EVIDENCE + "RESULT.json": json_bytes(result), CONTROL + "AST.json": json_bytes(ast_record),
        CONTROL + "PROCESS.json": json_bytes(outer), FIXTURES + "RESULT.json": json_bytes(fixtures),
    }
    for row, stdout, stderr in ((data, data_stdout, data_stderr), (cover, cover_stdout, cover_stderr)):
        prefix = EVIDENCE + "subjects/" + row["module"] + "/"
        members.update({prefix + "EXECUTION.json": json_bytes(row),
                        prefix + "PROCESS.json": json_bytes(row["execution"]),
                        prefix + "STDOUT.txt": stdout, prefix + "STDERR.txt": stderr})
    envelope_path = EVIDENCE + "subjects/" + target["data_module"] + "/ORIGINAL_OBJECT.json"
    members[envelope_path] = envelope_raw
    require(set(members) == set(api.EXPECTED_SELECTED) and len(members) == 13,
            "invented exact thirteen selected members")
    archive_members = dict(members)
    archive_members.update({name: raw_object for name in api.ORIGINAL_OBJECT_PATHS})
    raw_archive = archive_bytes(archive_members)
    target["archive_bytes"] = len(raw_archive)
    target["archive_sha256"] = hashlib.sha256(raw_archive).hexdigest()
    run = {"id": target["run_id"], "run_attempt": 1, "head_sha": target["head_sha"],
           "head_branch": target["branch"], "path": target["workflow"], "event": "push",
           "status": "completed", "conclusion": "failure"}
    artifact = {
        "id": target["artifact_id"], "name": target["artifact_name"],
        "size_in_bytes": target["archive_bytes"], "digest": "sha256:" + target["archive_sha256"],
        "expired": False, "workflow_run": {"id": target["run_id"],
            "head_sha": target["head_sha"], "head_branch": target["branch"]},
    }
    step_outcomes = (
        ("Verify frozen files and run 37 synthetic controller cases", "success"),
        ("Restore57 exact original imports and verify two Head25 thirteen-cover sources", "failure"),
        ("Preserve all receipts, complete logs and original new outputs", "success"),
    )
    job = {"id": target["job_id"], "run_id": target["run_id"], "run_attempt": 1,
           "head_sha": target["head_sha"], "status": "completed", "conclusion": "failure",
           "steps": [{"name": name, "status": "completed", "conclusion": outcome}
                     for name, outcome in step_outcomes]}
    auth = {
        "status": "AUTHENTICATED_ORIGINAL_SOURCE_PROCESS_DATA_PASS_COVER_OOM_NEW_DATA_OBJECT_CUSTODY_PENDING",
        "original_result": pins(json_bytes(result)), "passed": 243, "failed": [],
        "successful_subjects": [data], "failed_subjects": [cover], "new_original_objects": [],
    }
    records = {
        "ORIGINAL_RESULT.json": result, "ORIGINAL_AUTHENTICATION.json": auth,
        "ORIGINAL_RUN.json": run, "ORIGINAL_JOBS.json": {"total_count": 1, "jobs": [job]},
        "ORIGINAL_ARTIFACT_METADATA.json": {"total_count": 1, "artifacts": [artifact]},
        "ORIGINAL_INPUTS.json": inputs,
        "ORIGINAL_HANDOFF.json": {"authentication": pins(json_bytes(auth)), "artifact_requests": 0},
        "ORIGINAL_DIAGNOSTICS.json": {"synthetic_only": True, "failed_module": target["cover_module"]},
    }
    record_bytes = {name: json_bytes(value) for name, value in records.items()}
    bindings = {name: pins(value) for name, value in record_bytes.items()}
    cfg = copy.deepcopy(ctx.cfg)
    cfg.update({"ready": True, "target": target, "bindings": bindings})
    return SimpleNamespace(target=target, raw_object=raw_object, compressed=compressed,
                           envelope=envelope, envelope_path=envelope_path, records=records,
                           record_bytes=record_bytes, bindings=bindings, cfg=cfg, members=members,
                           archive_members=archive_members, raw_archive=raw_archive,
                           run=run, artifact=artifact)


@contextlib.contextmanager
def patched_bundle(api, bundle):
    with mock.patch.object(api, "TARGET", bundle.target), \
            mock.patch.object(api, "BINDINGS", bundle.bindings):
        yield


def write_metadata(gate, bundle):
    gate.mkdir(parents=True, exist_ok=True)
    for name, raw in bundle.record_bytes.items():
        (gate / name).write_bytes(raw)
    return gate


def refresh_metadata(bundle, refresh_result_pin=True, refresh_handoff_pin=True):
    if refresh_result_pin:
        bundle.records["ORIGINAL_AUTHENTICATION.json"]["original_result"] = pins(
            json_bytes(bundle.records["ORIGINAL_RESULT.json"]))
    if refresh_handoff_pin:
        bundle.records["ORIGINAL_HANDOFF.json"]["authentication"] = pins(
            json_bytes(bundle.records["ORIGINAL_AUTHENTICATION.json"]))
    bundle.record_bytes = {name: json_bytes(value) for name, value in bundle.records.items()}
    bundle.bindings = {name: pins(value) for name, value in bundle.record_bytes.items()}
    bundle.cfg["bindings"] = bundle.bindings


def test_01_strict_json_pins_and_fixed_eight_bindings(ctx):
    api = ctx.api
    raw = b"\x00\xffPIN\r\n"
    require(api.pin_bytes(raw) == pins(raw) and api.verify_bytes(raw, pins(raw)) == pins(raw),
            "complete byte, SHA256 and Git identity")
    for field, wrong in (("bytes", len(raw) + 1), ("sha256", "0" * 64), ("git_blob", "0" * 40)):
        altered = dict(pins(raw), **{field: wrong})
        rejects(lambda value=altered: api.verify_bytes(raw, value), RuntimeError, "exact file pin")
    for duplicate in (b'{"a":1,"a":2}', b'{"a":{"b":1,"b":2}}'):
        rejects(lambda value=duplicate: api.strict_json(value), RuntimeError, "duplicate")
    rejects(lambda: api.strict_json(b'"\xff"'), UnicodeDecodeError)
    require(api.strict_json(b'{"a":[1,true,null]}') == {"a": [1, True, None]}, "ordinary strict JSON")
    actual = api.validate_frozen(ctx.cfg, ctx.gate)
    require(set(actual) == set(HISTORY_PINS) and len(actual) == 8, "actual staged metadata only")
    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)
        bundle = invented_bundle(ctx)
        with patched_bundle(api, bundle):
            gate = write_metadata(base / "base", bundle)
            require(api.validate_frozen(bundle.cfg, gate) == bundle.records, "invented complete metadata API")
            for key, wrong in (
                ("schema", "wrong"), ("target", {}), ("limits", {}), ("bindings", {}),
                ("required_synthetic_tests", 11), ("branch", "other"), ("workflow", "other"),
                ("owned_prefix", "other"), ("selected_members", []),
                ("current_archive_transfer_ordinal", 2), ("maximum_current_archive_requests", 2),
                ("original_job_log_requests", 1), ("Lean_invocations", 1), ("source_invocations", 1),
                ("raw_object_gzip_decodes", 1), ("object_installations", 1)):
                cfg = copy.deepcopy(bundle.cfg)
                cfg[key] = wrong
                rejects(lambda value=cfg: api.validate_frozen(value, gate))
            for number, name in enumerate(bundle.record_bytes):
                changed_gate = write_metadata(base / ("raw%02d" % number), bundle)
                (changed_gate / name).write_bytes(bundle.record_bytes[name] + b" ")
                rejects(lambda value=changed_gate: api.validate_frozen(bundle.cfg, value),
                        RuntimeError, "exact file pin")
        mutations = [
            ("ORIGINAL_RESULT.json", ("schema",), "wrong"),
            ("ORIGINAL_RESULT.json", ("status",), "PASS"),
            ("ORIGINAL_RESULT.json", ("activation", "commit"), "0" * 40),
            ("ORIGINAL_RESULT.json", ("activation", "run_id"), "1"),
            ("ORIGINAL_RESULT.json", ("activation", "run_attempt"), 2),
            ("ORIGINAL_RESULT.json", ("subjects",), []),
            ("ORIGINAL_RESULT.json", ("native_invocations",), 1),
            ("ORIGINAL_RESULT.json", ("completed_process_records",), 1),
            ("ORIGINAL_RESULT.json", ("current_source_first_invocations",), 2),
            ("ORIGINAL_RESULT.json", ("observed_failure_repair_invocations",), 0),
            ("ORIGINAL_RESULT.json", ("subjects", 0, "module"), "wrong"),
            ("ORIGINAL_RESULT.json", ("subjects", 0, "source"), {}),
            ("ORIGINAL_RESULT.json", ("subjects", 0, "source_git_blob"), "0" * 40),
            ("ORIGINAL_RESULT.json", ("subjects", 0, "object"), {}),
            ("ORIGINAL_RESULT.json", ("subjects", 0, "retained_original_object"), {}),
            ("ORIGINAL_RESULT.json", ("subjects", 0, "status"), "FAILED"),
            ("ORIGINAL_RESULT.json", ("subjects", 0, "execution", "returncode"), 1),
            ("ORIGINAL_RESULT.json", ("subjects", 0, "execution", "termination"), "timeout"),
            ("ORIGINAL_RESULT.json", ("subjects", 0, "axioms"), [{"invented": True}]),
            ("ORIGINAL_RESULT.json", ("subjects", 1, "module"), "wrong"),
            ("ORIGINAL_RESULT.json", ("subjects", 1, "source"), {}),
            ("ORIGINAL_RESULT.json", ("subjects", 1, "status"), "PASS"),
            ("ORIGINAL_RESULT.json", ("subjects", 1, "execution", "returncode"), 0),
            ("ORIGINAL_RESULT.json", ("subjects", 1, "object"), {}),
            ("ORIGINAL_RESULT.json", ("subjects", 1, "axioms"), []),
            ("ORIGINAL_RESULT.json", ("restored_original_count",), 56),
            ("ORIGINAL_RESULT.json", ("old_source_compiles",), 1),
            ("ORIGINAL_RESULT.json", ("old_proof_replays",), 1),
            ("ORIGINAL_RESULT.json", ("accepted_original_recompiles",), 1),
            ("ORIGINAL_RESULT.json", ("native195_raw_objects_adopted",), 1),
            ("ORIGINAL_RESULT.json", ("canonical_acceptance",), True),
            ("ORIGINAL_RESULT.json", ("ledger_changed",), True),
            ("ORIGINAL_AUTHENTICATION.json", ("status",), "PASS"),
            ("ORIGINAL_AUTHENTICATION.json", ("original_result",), {}),
            ("ORIGINAL_AUTHENTICATION.json", ("passed",), 242),
            ("ORIGINAL_AUTHENTICATION.json", ("failed",), ["invented"]),
            ("ORIGINAL_AUTHENTICATION.json", ("successful_subjects",), []),
            ("ORIGINAL_AUTHENTICATION.json", ("failed_subjects",), []),
            ("ORIGINAL_AUTHENTICATION.json", ("new_original_objects",), [{}]),
            ("ORIGINAL_ARTIFACT_METADATA.json", ("total_count",), 2),
            ("ORIGINAL_ARTIFACT_METADATA.json", ("artifacts",), []),
            ("ORIGINAL_JOBS.json", ("total_count",), 2),
            ("ORIGINAL_JOBS.json", ("jobs",), []),
            ("ORIGINAL_JOBS.json", ("jobs", 0, "id"), 1),
            ("ORIGINAL_JOBS.json", ("jobs", 0, "run_id"), 1),
            ("ORIGINAL_JOBS.json", ("jobs", 0, "run_attempt"), 2),
            ("ORIGINAL_JOBS.json", ("jobs", 0, "head_sha"), "0" * 40),
            ("ORIGINAL_JOBS.json", ("jobs", 0, "status"), "in_progress"),
            ("ORIGINAL_JOBS.json", ("jobs", 0, "conclusion"), "success"),
            ("ORIGINAL_JOBS.json", ("jobs", 0, "steps"), []),
            ("ORIGINAL_JOBS.json", ("jobs", 0, "steps", 0, "conclusion"), "failure"),
            ("ORIGINAL_JOBS.json", ("jobs", 0, "steps", 1, "conclusion"), "success"),
            ("ORIGINAL_JOBS.json", ("jobs", 0, "steps", 2, "status"), "in_progress"),
            ("ORIGINAL_HANDOFF.json", ("authentication",), {}),
            ("ORIGINAL_HANDOFF.json", ("artifact_requests",), 1),
            ("ORIGINAL_INPUTS.json", ("ready",), False),
            ("ORIGINAL_INPUTS.json", ("required_synthetic_tests",), 36),
        ]
        for index, (filename, path, wrong) in enumerate(mutations):
            changed = invented_bundle(ctx)
            value = changed.records[filename]
            for key in path[:-1]:
                value = value[key]
            value[path[-1]] = wrong
            refresh_metadata(changed,
                refresh_result_pin=(filename, path) != ("ORIGINAL_AUTHENTICATION.json", ("original_result",)),
                refresh_handoff_pin=(filename, path) != ("ORIGINAL_HANDOFF.json", ("authentication",)))
            with patched_bundle(api, changed):
                gate = write_metadata(base / ("mutation%02d" % index), changed)
                rejects(lambda: api.validate_frozen(changed.cfg, gate))


def test_02_actual_activation_inverse_and_live_archive_identity(ctx):
    api = ctx.api
    head, parent, stage, tree = (str(i) * 40 for i in (1, 2, 3, 4))
    cfg = copy.deepcopy(ctx.cfg)
    cfg.update({"ready": True, "source_stage_commit": stage, "source_stage_tree": tree})
    raw = json_bytes(cfg)
    before = raw.replace(b'"ready": true', b'"ready": false', 1)
    old_hash, new_hash = hashlib.sha256(before).hexdigest(), hashlib.sha256(raw).hexdigest()
    old_workflow = ("name: invented\nenv:\n  P196_INPUTS_SHA256: " + old_hash + "\n").encode()
    new_workflow = old_workflow.replace(old_hash.encode(), new_hash.encode(), 1)
    config_path = api.GATE + "/gate/INPUTS.json"
    answers = {
        ("rev-parse", "HEAD"): (head + "\n").encode(),
        ("rev-list", "--parents", "-n", "1", head): (head + " " + parent + "\n").encode(),
        ("rev-list", "--parents", "-n", "1", parent): (parent + " " + stage + "\n").encode(),
        ("rev-parse", stage + "^{tree}"): (tree + "\n").encode(),
        ("show", parent + ":" + config_path): before,
        ("show", parent + ":" + api.WORKFLOW): old_workflow,
        ("diff", "--name-status", parent, head): ("M\t" + config_path + "\nM\t" + api.WORKFLOW + "\n").encode(),
    }
    env = {"GITHUB_REPOSITORY": api.REPOSITORY, "GITHUB_EVENT_NAME": "push",
           "GITHUB_REF": "refs/heads/" + api.BRANCH, "GITHUB_RUN_ATTEMPT": "1",
           "GITHUB_WORKFLOW_REF": api.REPOSITORY + "/" + api.WORKFLOW + "@refs/heads/" + api.BRANCH,
           "P196_INPUTS_SHA256": new_hash, "GITHUB_SHA": head}
    with tempfile.TemporaryDirectory() as temporary:
        root = Path(temporary)
        path = root / api.WORKFLOW
        path.parent.mkdir(parents=True)
        path.write_bytes(new_workflow)

        def run(overrides=None, environment=None):
            calls = []
            current = dict(answers)
            current.update(overrides or {})

            def fake_git(arguments, directory):
                require(directory == root and tuple(arguments) in current, "exact mocked Git read only")
                calls.append(tuple(arguments))
                return current[tuple(arguments)]

            with mock.patch.dict(os.environ, env if environment is None else environment, clear=True), \
                    mock.patch.object(api, "git_read", side_effect=fake_git):
                value = api.validate_activation(raw, cfg, root)
            return value, calls

        result, calls = run()
        require(result == {"head": head, "sole_parent": parent, "source_stage": stage,
                           "source_stage_tree": tree, "ready_only_inverse": True}
                and len(calls) == 7, "complete actual ready/workflow inverse")
        for variable, wrong in (
                ("GITHUB_REPOSITORY", "other/repository"), ("GITHUB_EVENT_NAME", "workflow_dispatch"),
                ("GITHUB_RUN_ATTEMPT", "2"), ("GITHUB_REF", "refs/heads/other"),
                ("GITHUB_WORKFLOW_REF", "wrong"), ("P196_INPUTS_SHA256", "0" * 64),
                ("GITHUB_SHA", "bad")):
            rejects(lambda e=dict(env, **{variable: wrong}): run(environment=e))
        for mutation in [
            {("rev-parse", "HEAD"): b"0" * 40},
            {("rev-list", "--parents", "-n", "1", head): (head + " " + parent + " " + stage).encode()},
            {("rev-list", "--parents", "-n", "1", parent): (parent + " " + head).encode()},
            {("rev-parse", stage + "^{tree}"): b"0" * 40},
            {("show", parent + ":" + config_path): before + b" "},
            {("show", parent + ":" + api.WORKFLOW): old_workflow + b"# extra\n"},
            {("diff", "--name-status", parent, head):
                answers[("diff", "--name-status", parent, head)] + b"A\textra.txt\n"},
        ]:
            rejects(lambda value=mutation: run(overrides=value))
        with mock.patch.dict(os.environ, env, clear=True):
            rejects(lambda: api.validate_activation(raw, dict(cfg, ready=False), root),
                    RuntimeError, "inert configuration")
    bundle = invented_bundle(ctx)
    with patched_bundle(api, bundle):
        require(api.validate_live(bundle.run, bundle.artifact) is True, "same saved artifact and original failed run")
        for key, wrong in (
                ("id", 1), ("run_attempt", 2), ("head_sha", "0" * 40), ("head_branch", "wrong"),
                ("path", "wrong"), ("event", "workflow_dispatch"),
                ("status", "in_progress"), ("conclusion", "success")):
            altered = dict(bundle.run, **{key: wrong})
            rejects(lambda value=altered: api.validate_live(value, bundle.artifact))
        for key, wrong in (
                ("id", 1), ("name", "wrong"), ("size_in_bytes", 1), ("digest", "sha256:" + "0" * 64),
                ("expired", True), ("workflow_run", {"id": 1, "head_sha": "0" * 40, "head_branch": "wrong"})):
            altered = dict(bundle.artifact, **{key: wrong})
            rejects(lambda value=altered: api.validate_live(bundle.run, value))


def test_03_api_endpoint_confinement_request_limits_and_bounds(ctx):
    api = ctx.api
    prefix = "/repos/" + api.REPOSITORY
    run_path = prefix + "/actions/runs/" + str(api.TARGET["run_id"])
    artifact_path = prefix + "/actions/artifacts/" + str(api.TARGET["artifact_id"])
    archive_path = artifact_path + "/zip"
    with tempfile.TemporaryDirectory() as temporary:
        output = Path(temporary)
        calls = []

        class Opener:
            def open(self, request, timeout):
                calls.append((request, timeout))
                return Response(b"{}", status=201 if request.get_method() == "POST" else 200)

        with mock.patch.object(api.urllib.request, "build_opener", return_value=Opener()):
            client = api.CustodyAPI(FAKE_TOKEN, output, api.time.monotonic() + 60)
        for path in (run_path, artifact_path):
            raw, value = client.json_request("GET", path, "INVENTED_METADATA")
            require(raw == b"{}" and value == {}, "exact mocked metadata")
        blob_sha = "a" * 40
        client.expected_blobs.add(blob_sha)
        client.json_request("GET", prefix + "/git/blobs/" + blob_sha, "INVENTED_READBACK")
        client.json_request("POST", prefix + "/git/blobs", "INVENTED_CREATE", b"{}")
        forbidden_paths = [
            ("GET", prefix + "/actions/jobs/" + str(api.TARGET["job_id"]) + "/logs", None),
            ("GET", prefix + "/actions/runs/" + str(api.TARGET["run_id"]) + "/logs", None),
            ("GET", prefix + "/actions/artifacts/1/zip", None),
            ("GET", "/repos/other/repository/actions/runs/1", None),
            ("POST", prefix + "/git/refs", b"{}"),
            ("POST", prefix + "/git/trees", b"{}"),
            ("PATCH", prefix + "/git/refs/heads/main", b"{}"),
            ("GET", prefix + "/git/blobs/" + "b" * 40, None),
            ("GET", run_path, b"{}"), ("POST", prefix + "/git/blobs", None),
        ]
        for method, path, body in forbidden_paths:
            count = len(calls)
            rejects(lambda m=method, p=path, b=body: client.request(m, p, "FORBIDDEN", b))
            require(len(calls) == count, "rejected route/body makes no mocked request")
        client.request("GET", archive_path, "ONE_ARCHIVE").close()
        require(client.archive_requests == 1, "exact archive latch counter")
        count = len(calls)
        rejects(lambda: client.request("GET", archive_path, "NO_RETRY"),
                RuntimeError, "single original Head13 artifact")
        require(len(calls) == count, "second archive request never dispatched")
        for request, timeout in calls:
            headers = {k.lower(): v for k, v in request.header_items()}
            require(timeout == api.LIMITS["http_timeout_seconds"]
                    and headers["authorization"] == "Bearer " + FAKE_TOKEN
                    and headers["accept-encoding"] == "identity", "confined API headers and timeout")
        journal = api.strict_json((output / "HTTP_READS.json").read_bytes())
        require(len(journal) == len(calls) and all(row["retry_count"] == 0 for row in journal),
                "each mocked request has one retained journal row")
        with mock.patch.object(api, "HTTP_READS", [{}] * api.LIMITS["maximum_network_requests"]):
            rejects(lambda: client.request("GET", run_path, "COUNT_LIMIT"), RuntimeError, "count bound")
        with mock.patch.object(api.time, "monotonic", return_value=client.deadline + 1):
            rejects(lambda: client.request("GET", run_path, "TIME_LIMIT"), RuntimeError, "wall limit")
        for maximum in (0, api.LIMITS["maximum_blob_response_bytes"] + 1):
            rejects(lambda value=maximum: client.json_request("GET", run_path, "BAD_BOUND", maximum=value))
        for response in (Response(b"x" * 5), Response(b"{}", status=500), Response(b'{"a":1,"a":2}')):
            with mock.patch.object(client, "request", return_value=response):
                rejects(lambda: client.json_request("GET", run_path, "BOUNDED", maximum=4))
        require(FAKE_TOKEN not in json.dumps(journal), "no token in retained request journal")


def test_04_actual_redirect_stream_and_token_removal(ctx):
    api = ctx.api
    for url in (FAKE_LOCATION, "https://results-receiver.actions.githubusercontent.com/x",
                "https://example.actions.githubusercontent.com:443/x?sig=INVENTED"):
        value = api.validate_redirect(url)
        require(value["signed_url_not_retained"] is True and value["authorization_forwarded"] is False
                and value["complete_signed_url_sha256"] == hashlib.sha256(url.encode()).hexdigest()
                and url not in json.dumps(value), "trusted redacted signed-location descriptor")
    for url in (
            "http://example.blob.core.windows.net/x", "https://evil.example/x",
            "https://example.blob.core.windows.net.evil.example/x", "https://blob.core.windows.net/x",
            "https://user@example.blob.core.windows.net/x",
            "https://user:pass@example.blob.core.windows.net/x",
            "https://example.blob.core.windows.net:444/x", "https://example.blob.core.windows.net/x#x"):
        rejects(lambda value=url: api.validate_redirect(value))
    require(api.NoRedirect().redirect_request(None, None, 302, "invented", {}, FAKE_LOCATION) is None,
            "no automatic redirect handler")
    raw = b"INVENTED ZIP TRANSFER BYTES\r\n\x00\xff"

    def run(output, location=FAKE_LOCATION, response=None, redirect_status=302):
        calls = []
        response = Response(raw, headers={"Content-Length": str(len(raw))}) if response is None else response

        class Opener:
            def open(self, request, timeout):
                calls.append((request, timeout))
                if len(calls) == 1:
                    if redirect_status == 200:
                        return Response()
                    raise urllib.error.HTTPError(request.full_url, redirect_status, "invented",
                                                 {"Location": location}, io.BytesIO())
                require(len(calls) == 2, "one storage followup only")
                return response

        target = dict(api.TARGET, archive_bytes=len(raw))
        with mock.patch.object(api, "TARGET", target), \
                mock.patch.object(api.urllib.request, "build_opener", return_value=Opener()):
            client = api.CustodyAPI(FAKE_TOKEN, output, api.time.monotonic() + 60)
            total = client.download_archive(output / "archive.bin")
        return client, total, calls

    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)
        good = base / "good"
        good.mkdir()
        client, total, calls = run(good)
        require(total == len(raw) and (good / "archive.bin").read_bytes() == raw and len(calls) == 2,
                "actual download helper preserves exact invented bytes")
        first = {k.lower(): v for k, v in calls[0][0].header_items()}
        second = {k.lower(): v for k, v in calls[1][0].header_items()}
        require(first["authorization"] == "Bearer " + FAKE_TOKEN
                and "authorization" not in second and "cookie" not in second
                and second["accept-encoding"] == "identity", "token removed at signed storage")
        require(calls[0][0].full_url == "https://api.github.com/repos/" + api.REPOSITORY
                + "/actions/artifacts/" + str(api.TARGET["artifact_id"]) + "/zip"
                and calls[1][0].full_url == FAKE_LOCATION, "only exact existing recovery artifact")
        descriptor = api.strict_json((good / "SIGNED_REDIRECT_DESCRIPTOR.json").read_bytes())
        require(descriptor["authorization_forwarded"] is False and FAKE_LOCATION not in json.dumps(descriptor),
                "complete signed URL is not published")
        cases = [
            {"location": "https://evil.example/x"},
            {"location": "https://synthetic.blob.core.windows.net/" + "x" * 16400},
            {"redirect_status": 200}, {"redirect_status": 301},
            {"response": Response(raw, status=403)},
            {"response": Response(raw, headers={"Content-Length": "1"})},
            {"response": Response(raw[:-1])},
        ]
        for index, kwargs in enumerate(cases):
            output = base / ("bad%02d" % index)
            output.mkdir()
            api.HTTP_READS.clear()
            rejects(lambda p=output, values=kwargs: run(p, **values))
        require(client.archive_requests == 1, "successful mocked download consumed one archive request")


def test_05_stream_bounds_deadlines_partial_and_exclusive(ctx):
    api = ctx.api
    raw = b"\x00\xff\r\n" + bytes(range(256)) * 257
    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)
        exact = base / "exact.bin"
        response = Response(raw)
        require(api.stream_body(response, exact, len(raw), 7, now=lambda: 7) == len(raw)
                and exact.read_bytes() == raw, "exact stream cap and bytes")
        require(all(1 <= n <= 65536 for n in response.read_sizes), "bounded reads")
        empty = base / "empty.bin"
        require(api.stream_body(Response(), empty, 0, 0, now=lambda: 0) == 0, "empty zero-cap stream")
        for index, value in enumerate((b"ABCDE", b"\x00\xff\xfe\xfd\xfc")):
            path = base / ("overflow%d.bin" % index)
            response = Response(value)
            rejects(lambda: api.stream_body(response, path, 4, 1, now=lambda: 0), RuntimeError, "byte limit")
            require(path.read_bytes() == value[:4] and response.read_sizes == [5],
                    "exact bounded prefix retained without retry")
        invalid = base / "wrong-type.bin"
        rejects(lambda: api.stream_body(SimpleNamespace(read=lambda n: "not bytes"), invalid,
                                       10, 1, now=lambda: 0), RuntimeError, "raw response bytes")
        require(invalid.read_bytes() == b"", "invalid chunk never encoded")
        deadline_cases = [
            ([2], b"", "wall limit"), ([0, 2], b"", "read deadline"),
            ([0, 0, 0, 2], b"AB", "read deadline"),
            ([0, 0, 0, 0, 2], b"AB", "final deadline"),
        ]
        for index, (times, retained, fragment) in enumerate(deadline_cases):
            path = base / ("deadline%d.bin" % index)
            rejects(lambda p=path, t=times: api.stream_body(
                Response(b"AB"), p, 2, 1, now=SequenceClock(t)), RuntimeError, fragment)
            require(path.read_bytes() == retained, "deadline preserves prior accepted bytes")
        equal = base / "equal.bin"
        require(api.stream_body(Response(b"AB"), equal, 2, 1, now=SequenceClock([1] * 5)) == 2,
                "deadline equality includes final EOF")
        partial = base / "partial.bin"
        prefix = b"INVENTED\x00\xffPARTIAL"
        rejects(lambda: api.stream_body(BrokenResponse(prefix, OSError("invented")),
                                       partial, 4096, 1, now=lambda: 0), OSError)
        require(partial.read_bytes() == prefix, "interrupted prefix unchanged")
        response = Response(b"OVERWRITE")
        rejects(lambda: api.stream_body(response, exact, 100, 1, now=lambda: 0), FileExistsError)
        require(exact.read_bytes() == raw and response.read_sizes == [], "exclusive refusal before read")


def test_06_bounded_hash_archive_identity_and_utf8_parts(ctx):
    api = ctx.api
    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)
        raw = b"\x00\xffPIN\r\n"
        path = base / "raw.bin"
        path.write_bytes(raw)
        require(api.pin_file(path, len(raw), 1, now=SequenceClock([1, 1, 1])) == pins(raw),
                "complete file pin at deadline equality")
        rejects(lambda: api.pin_file(path, len(raw) - 1, 1, now=lambda: 0), RuntimeError, "file bound")
        rejects(lambda: api.pin_file(path, len(raw), 1, now=SequenceClock([0, 0, 2])),
                RuntimeError, "final deadline")
        rejects(lambda: api.pin_file(path, len(raw), 1, now=SequenceClock([2])), RuntimeError, "hash wall")
        alias = base / "alias.bin"
        alias.symlink_to(path)
        rejects(lambda: api.pin_file(alias, len(raw), 1, now=lambda: 0), RuntimeError, "regular file")
        rejects(lambda: api.pin_file(base, len(raw), 1, now=lambda: 0), RuntimeError, "regular file")
        require(path.read_bytes() == raw, "hash rejection preserves file")
    bundle = invented_bundle(ctx)
    with patched_bundle(api, bundle):
        require(api.verify_archive(bundle.raw_archive) == pins(bundle.raw_archive), "whole invented archive identity")
        rejects(lambda: api.verify_archive(bundle.raw_archive + b"x"), RuntimeError, "byte length")
        damaged = bundle.raw_archive[:-1] + bytes([bundle.raw_archive[-1] ^ 1])
        rejects(lambda: api.verify_archive(damaged), RuntimeError, "SHA256")
        rejects(lambda: api.verify_archive("not bytes"), RuntimeError, "byte length")
    raw = ("A\u20ac\u4f60B" * 7).encode("utf-8")
    with mock.patch.dict(api.LIMITS, {"text_part_bytes": 5}):
        parts = api.split_utf8(raw)
        require(b"".join(p["data"] for p in parts) == raw and parts[0]["offset"] == 0,
                "full original UTF8 bytes reconstructed exactly")
        offset = 0
        for part in parts:
            require(part["offset"] == offset and 0 < len(part["data"]) <= 5, "ordered bounded parts")
            part["data"].decode("utf-8")
            offset += len(part["data"])
        require(offset == len(raw) and api.split_utf8(b"") == [], "complete exact UTF8 coverage")
    rejects(lambda: api.split_utf8(b"\xff"), UnicodeDecodeError)
    with mock.patch.dict(api.LIMITS, {"text_part_bytes": 1}):
        rejects(lambda: api.split_utf8("\u20ac".encode()), RuntimeError, "part progress")


def test_07_thirteen_selected_members_two_raw_headers_and_zip_limits(ctx):
    api = ctx.api
    bundle = invented_bundle(ctx)
    deadline = api.time.monotonic() + 60
    with patched_bundle(api, bundle):
        for directories in (False, True):
            members, observations = api.read_members(
                archive_bytes(bundle.archive_members, directories=directories), deadline)
            regular = [x for x in observations if not x["directory"]]
            require(members == bundle.members and len(regular) == 15,
                    "thirteen selected bytes and two untouched raw headers")
            require(all(x["payload_read"] and x["pin"] == pins(members[x["path"]])
                        for x in regular if x["path"] in members),
                    "complete selected-member observations")
            require(all(not x["payload_read"] and "pin" not in x
                        and x["preserved_by_complete_archive"] is True
                        for x in regular if x["path"] in api.ORIGINAL_OBJECT_PATHS),
                    "raw object entries remain unopened")

    def info(name, data, **overrides):
        value = SimpleNamespace(filename=name, data=data, external_attr=stat.S_IFREG << 16,
                                flag_bits=0, compress_type=zipfile.ZIP_STORED, file_size=len(data),
                                compress_size=len(data), CRC=0)
        for key, item in overrides.items():
            setattr(value, key, item)
        value.is_dir = lambda: value.filename.endswith("/")
        return value

    entries = [info(name, data) for name, data in bundle.archive_members.items()]
    opened = []

    def run(items, end=deadline):
        opened.clear()

        class Archive:
            def __enter__(self):
                return self
            def __exit__(self, *args):
                return False
            def infolist(self):
                return items
            def open(self, entry, mode):
                require(mode == "r" and entry.filename in api.EXPECTED_SELECTED,
                        "only selected metadata/envelope payloads may be opened")
                opened.append(entry.filename)
                return io.BytesIO(entry.data)
        with patched_bundle(api, bundle), mock.patch.object(api.zipfile, "ZipFile", return_value=Archive()):
            return api.read_members(b"INVENTED ARCHIVE DESCRIPTOR", end)

    require(run(entries)[0] == bundle.members and set(opened) == set(api.EXPECTED_SELECTED)
            and len(opened) == 13, "actual member validator never opens raw entries")
    extra = info(EVIDENCE + "UNSELECTED.txt", b"INVENTED UNSELECTED")
    members, observations = run(entries + [extra])
    require(members == bundle.members and extra.filename not in opened
            and observations[-1]["payload_read"] is False,
            "safe unselected member is preserved only by the whole archive")
    rejects(lambda: run(entries[1:]), RuntimeError, "all thirteen")
    rejects(lambda: run(entries[:-1]), RuntimeError, "both original raw copies")
    rejects(lambda: run(entries + [entries[0]]), RuntimeError, "unique archive paths")
    with mock.patch.dict(api.LIMITS, {"maximum_archive_entries": len(entries) - 1}):
        rejects(lambda: run(entries), RuntimeError, "entry bound")
    first = entries[0]
    for name in ("../escape", "/absolute", "./dot", "a//b", "a\\b", "a\0b", ""):
        changed = [info(name, first.data), *entries[1:]]
        rejects(lambda value=changed: run(value), RuntimeError, "safe original archive path")
    rejects(lambda: run([info("unexpected.txt", b"x"), *entries[1:]]),
            RuntimeError, "safe original archive path")
    rejects(lambda: run([info("unexpected/", b"", external_attr=stat.S_IFDIR << 16), *entries]),
            RuntimeError, "safe original archive path")
    rejects(lambda: run([info(EVIDENCE, b"x", external_attr=stat.S_IFDIR << 16), *entries]),
            RuntimeError, "empty archive directory")
    for overrides, fragment in (
            ({"external_attr": stat.S_IFLNK << 16}, "special file"),
            ({"flag_bits": 1}, "unencrypted"),
            ({"compress_type": zipfile.ZIP_BZIP2}, "unencrypted"),
            ({"file_size": api.LIMITS["maximum_member_bytes"] + 1}, "regular bounded member"),
            ({"file_size": len(first.data) + 1}, "complete bounded selected member")):
        changed = [info(first.filename, first.data, **overrides), *entries[1:]]
        rejects(lambda value=changed: run(value), RuntimeError, fragment)
    for raw_name in api.ORIGINAL_OBJECT_PATHS:
        changed = [info(x.filename, x.data, file_size=len(x.data) + 1) if x.filename == raw_name else x
                   for x in entries]
        rejects(lambda value=changed: run(value), RuntimeError, "raw member length")
    with mock.patch.dict(api.LIMITS, {"maximum_selected_member_bytes": len(first.data) - 1}):
        rejects(lambda: run(entries), RuntimeError, "selected metadata member bound")
    with mock.patch.dict(api.LIMITS, {"maximum_uncompressed_bytes": 1}):
        rejects(lambda: run(entries), RuntimeError, "total uncompressed")
    with mock.patch.object(api.time, "monotonic", return_value=deadline + 1):
        rejects(lambda: run(entries), RuntimeError, "archive inspection wall")
    clock = SequenceClock([deadline - 1] * (len(entries) + 13) + [deadline + 1])
    with mock.patch.object(api.time, "monotonic", side_effect=clock):
        rejects(lambda: run(entries), RuntimeError, "archive inspection final")


def test_08_original_metadata_envelope_and_compressed_identity(ctx):
    api = ctx.api
    bundle = invented_bundle(ctx)
    with patched_bundle(api, bundle):
        checks, compressed = api.validate_member_metadata(bundle.members, bundle.records)
        expected = {
            "original_result_exact": True, "original_subjects_exact": 2,
            "original_processes_exact": 2, "original_stdout_stderr_exact": 4,
            "original_AST_and_fixed37_exact": True, "original_outer_failure_preserved": True,
            "envelope": pins(bundle.members[bundle.envelope_path]), "compressed": pins(bundle.compressed),
            "Data_source": bundle.target["data_source"], "Data_object_declared": bundle.target["data_object"],
            "raw_object_gzip_decodes": 0, "raw_identity_verified": False,
            "object_installations": 0, "object_reusable": False,
        }
        require(checks == expected and compressed == bundle.compressed,
                "exact source/process/envelope/gzip identity without raw expansion")
        members = dict(bundle.members)
        members[EVIDENCE + "RESULT.json"] += b" "
        rejects(lambda: api.validate_member_metadata(members, bundle.records), RuntimeError, "exact file pin")
        for row in bundle.records["ORIGINAL_RESULT.json"]["subjects"]:
            prefix = EVIDENCE + "subjects/" + row["module"] + "/"
            for filename in ("EXECUTION.json", "PROCESS.json"):
                members = dict(bundle.members)
                members[prefix + filename] = b"{}\n"
                rejects(lambda value=members: api.validate_member_metadata(value, bundle.records),
                        RuntimeError, "complete original subject")
            for filename in ("STDOUT.txt", "STDERR.txt"):
                members = dict(bundle.members)
                members[prefix + filename] += b" "
                rejects(lambda value=members: api.validate_member_metadata(value, bundle.records),
                        RuntimeError, "exact file pin")
        fixture = api.strict_json(bundle.members[FIXTURES + "RESULT.json"])
        for key, wrong in (
                ("schema", "wrong"), ("status", "FAIL"), ("tests_run", 36), ("required_tests", 36),
                ("failures", ["invented"]), ("errors", ["invented"]), ("skipped", ["invented"]),
                ("controller", {}), ("tests", {}), ("restoration", {}),
                ("original_payloads_read", 1), ("original_archives_opened", 1),
                ("network_requests", 1), ("Lean_invocations", 1)):
            members = dict(bundle.members)
            members[FIXTURES + "RESULT.json"] = json_bytes(dict(fixture, **{key: wrong}))
            rejects(lambda value=members: api.validate_member_metadata(value, bundle.records))
        ast_record = api.strict_json(bundle.members[CONTROL + "AST.json"])
        for key, wrong in (
                ("schema", "wrong"), ("status", "wrong"), ("metadata_files", 0),
                ("controller_invocations", 1), ("lean_invocations", 1), ("records", [])):
            members = dict(bundle.members)
            members[CONTROL + "AST.json"] = json_bytes(dict(ast_record, **{key: wrong}))
            rejects(lambda value=members: api.validate_member_metadata(value, bundle.records))
        for field, wrong in (("filename", "other.py"), ("bytes", 0), ("sha256", "0" * 64)):
            changed = copy.deepcopy(ast_record)
            changed["records"][1][field] = wrong
            members = dict(bundle.members)
            members[CONTROL + "AST.json"] = json_bytes(changed)
            rejects(lambda value=members: api.validate_member_metadata(value, bundle.records),
                    RuntimeError, "exact original parsed Python")
        outer = api.strict_json(bundle.members[CONTROL + "PROCESS.json"])
        for key, wrong in (
                ("schema", "wrong"), ("returncode", 0), ("stdout_tee_returncode", 1),
                ("run_id", "1"), ("run_attempt", "2"), ("wall_limit_minutes", 184),
                ("kill_grace_seconds", 14), ("elapsed_seconds", -1), ("elapsed_seconds", 185 * 60 + 1)):
            members = dict(bundle.members)
            members[CONTROL + "PROCESS.json"] = json_bytes(dict(outer, **{key: wrong}))
            rejects(lambda value=members: api.validate_member_metadata(value, bundle.records))
        members = dict(bundle.members)
        members[bundle.envelope_path] += b" "
        rejects(lambda: api.validate_member_metadata(members, bundle.records),
                RuntimeError, "envelope byte length")
        mutations = [
            ("schema", "wrong"), ("module", "wrong"), ("source", {}), ("original_object", {}),
            ("encoding", "raw"), ("execution", {}), ("old_object_recompiled", True),
            ("canonical_acceptance", True), ("inherited_research_distribution_qualification_preserved", False),
            ("compressed_bytes", 0), ("compressed_bytes", True),
            ("compressed_bytes", api.LIMITS["maximum_git_blob_bytes"] + 1),
            ("compressed_bytes", len(bundle.compressed) + 1), ("compressed_sha256", "0" * 64),
            ("data", 0), ("data", "@" * len(bundle.envelope["data"])),
            ("data", bundle.envelope["data"] + "\n"),
        ]
        for key, wrong in mutations:
            changed = dict(bundle.envelope, **{key: wrong})
            changed_raw = json_bytes(changed)
            members = dict(bundle.members)
            members[bundle.envelope_path] = changed_raw
            with mock.patch.dict(api.TARGET, {"envelope_bytes": len(changed_raw)}):
                rejects(lambda value=members: api.validate_member_metadata(value, bundle.records), Exception)
        for changed in (dict(bundle.envelope, unexpected=True),
                        {k: v for k, v in bundle.envelope.items() if k != "source"}):
            changed_raw = json_bytes(changed)
            members = dict(bundle.members)
            members[bundle.envelope_path] = changed_raw
            with mock.patch.dict(api.TARGET, {"envelope_bytes": len(changed_raw)}):
                rejects(lambda value=members: api.validate_member_metadata(value, bundle.records),
                        RuntimeError, "complete original envelope fields")
        noncanonical = dict(bundle.envelope, compressed_bytes=1, data="AB==",
                            compressed_sha256=hashlib.sha256(b"\x00").hexdigest())
        noncanonical_raw = json_bytes(noncanonical)
        members = dict(bundle.members)
        members[bundle.envelope_path] = noncanonical_raw
        with mock.patch.dict(api.TARGET, {"envelope_bytes": len(noncanonical_raw)}):
            rejects(lambda: api.validate_member_metadata(members, bundle.records),
                    RuntimeError, "exact compressed payload")
        require(compressed == bundle.compressed and checks["raw_identity_verified"] is False,
                "compressed validation never becomes raw-object qualification")


def test_09_blob_readback_cache_and_unknown_no_retry(ctx):
    api = ctx.api
    raw = b"INVENTED CONTENT ADDRESSED BYTES\r\n"
    expected = pins(raw)
    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)

        def new_client(name):
            output = base / name
            output.mkdir()
            with mock.patch.object(api.urllib.request, "build_opener", return_value=SimpleNamespace(open=forbidden)):
                return api.CustodyAPI(FAKE_TOKEN, output, api.time.monotonic() + 60)

        client = new_client("good")
        calls = []

        def responses(method, path, label, body=None, maximum=None):
            calls.append((method, path, label, body, maximum))
            if method == "POST":
                payload = api.strict_json(body)
                require(payload == {"encoding": "base64", "content": base64.b64encode(raw).decode()},
                        "exact invented create payload")
                value = {"sha": expected["git_blob"]}
            else:
                value = {"encoding": "base64", "sha": expected["git_blob"], "size": len(raw),
                         "content": base64.b64encode(raw).decode()}
            return json_bytes(value), value

        with mock.patch.object(client, "json_request", side_effect=responses):
            result = client.put_blob(raw, "invented.bin")
            require(result == {**expected, "remote_full_readback": True}
                    and [r[0] for r in calls] == ["POST", "GET"], "exact full readback")
            result["bytes"] = 0
            require(client.put_blob(raw, "same-content.bin")["bytes"] == len(raw)
                    and len(calls) == 2, "cache reuses complete publication and returns a copy")
        journal = api.strict_json((client.output / "BLOBS.json").read_bytes())
        require(len(journal) == 1 and journal[0]["status"] == "REMOTE_FULL_READBACK"
                and journal[0]["retry_count"] == 0, "whole publication journal")

        failures = [
            "post_unknown", "wrong_create", "read_unknown", "wrong_encoding",
            "wrong_sha", "wrong_size", "wrong_content", "invalid_base64",
        ]
        for mode in failures:
            failed = new_client(mode)
            requests = []

            def broken(method, path, label, body=None, maximum=None):
                requests.append(method)
                if method == "POST":
                    if mode == "post_unknown":
                        raise OSError("invented dispatch outcome unknown")
                    value = {"sha": "0" * 40 if mode == "wrong_create" else expected["git_blob"]}
                else:
                    if mode == "read_unknown":
                        raise OSError("invented readback outcome unknown")
                    value = {"encoding": "base64", "sha": expected["git_blob"], "size": len(raw),
                             "content": base64.b64encode(raw).decode()}
                    changes = {
                        "wrong_encoding": ("encoding", "utf-8"), "wrong_sha": ("sha", "0" * 40),
                        "wrong_size": ("size", len(raw) + 1),
                        "wrong_content": ("content", base64.b64encode(b"OTHER").decode()),
                        "invalid_base64": ("content", "@@@"),
                    }
                    if mode in changes:
                        key, item = changes[mode]
                        value[key] = item
                return json_bytes(value), value

            with mock.patch.object(failed, "json_request", side_effect=broken):
                rejects(lambda: failed.put_blob(raw, "invented.bin"), Exception)
                before = list(requests)
                rejects(lambda: failed.put_blob(raw, "same.bin"), RuntimeError, "never retried")
                require(requests == before and expected["git_blob"] in failed.expected_blobs
                        and expected["git_blob"] not in failed.completed_blobs,
                        "uncertain publication cannot be retried or adopted")
            journal = api.strict_json((failed.output / "BLOBS.json").read_bytes())
            require(len(journal) == 1 and journal[0]["remote_full_readback"] is False
                    and journal[0]["status"] in ("CREATE_DISPATCHED", "CREATED_READBACK_PENDING"),
                    "exact unfinished publication state retained")
        limited = new_client("limit")
        with mock.patch.dict(api.LIMITS, {"maximum_git_blob_writes": 0}):
            rejects(lambda: limited.put_blob(raw, "limit"), RuntimeError, "publication bound")
        rejects(lambda: limited.put_blob("not bytes", "bad"), RuntimeError, "bounded exact")
        with mock.patch.dict(api.LIMITS, {"maximum_git_blob_bytes": len(raw) - 1}):
            rejects(lambda: limited.put_blob(raw, "oversize"), RuntimeError, "bounded exact")


def test_10_whole_archive_envelope_and_compressed_data_retention(ctx):
    api = ctx.api
    bundle = invented_bundle(ctx)
    with tempfile.TemporaryDirectory() as temporary:
        output = Path(temporary)
        calls, bounds = [], []

        class FakeAPI:
            archive_requests = 1
            def put_blob(self, data, path):
                calls.append((path, data))
                return {**pins(data), "remote_full_readback": True}
            def bound(self):
                bounds.append(True)

        deadline = api.time.monotonic() + 60
        compressed_path = output / "INVENTED_ARCHIVE.zip.gz"
        with patched_bundle(api, bundle):
            archive_gzip = api.compress_archive(bundle.raw_archive, compressed_path, deadline)
            require(archive_gzip == gzip.compress(bundle.raw_archive, compresslevel=6, mtime=0)
                    and compressed_path.read_bytes() == archive_gzip,
                    "whole invented ZIP compressed exactly and retained before members")
            rejects(lambda: api.compress_archive(bundle.raw_archive, compressed_path, deadline),
                    FileExistsError)
            require(compressed_path.read_bytes() == archive_gzip, "exclusive archive transport preserved")
            rejects(lambda: api.compress_archive(bundle.raw_archive + b"x", output / "bad.gz", deadline),
                    RuntimeError, "exact archive byte length")
            with mock.patch.dict(api.LIMITS, {"maximum_compressed_archive_bytes": 1}):
                rejects(lambda: api.compress_archive(bundle.raw_archive, output / "limited.gz", deadline),
                        RuntimeError, "bounded complete archive compression")
            require(not (output / "limited.gz").exists(), "oversized transport is not written")
            with mock.patch.object(api.time, "monotonic", return_value=deadline + 1):
                rejects(lambda: api.compress_archive(bundle.raw_archive, output / "late.gz", deadline),
                        RuntimeError, "compression start deadline")
            with mock.patch.object(api.time, "monotonic",
                                   side_effect=SequenceClock([deadline - 1, deadline - 1, deadline + 1])):
                rejects(lambda: api.compress_archive(bundle.raw_archive, output / "late_final.gz", deadline),
                        RuntimeError, "compression final deadline")
            require((output / "late_final.gz").read_bytes() == archive_gzip,
                    "late finalization preserves already written compressed archive")
            with mock.patch.dict(api.LIMITS, {"binary_part_bytes": 31}):
                transport = api.retain_binary_parts(FakeAPI(), archive_gzip, "original_archive_gzip_parts")
            binary_calls = list(calls)
            require(transport["whole"] == pins(archive_gzip)
                    and transport["encoding"] == "RAW_BINARY_EXACT_CONTIGUOUS_PARTS"
                    and b"".join(data for _, data in binary_calls) == archive_gzip
                    and len(transport["parts"]) == len(binary_calls),
                    "whole archive gzip has lossless contiguous byte custody")
            offset = 0
            for index, (part, (path, raw)) in enumerate(zip(transport["parts"], binary_calls)):
                require(part["index"] == index and part["path"] == path and part["offset"] == offset
                        and all(part[k] == pins(raw)[k] for k in ("bytes", "sha256", "git_blob")),
                        "each exact binary part and offset")
                offset += len(raw)
            require(offset == len(archive_gzip) and len(bounds) == len(binary_calls) + 1,
                    "complete binary coverage and cooperative bound checks")
            checks, compressed = api.validate_member_metadata(bundle.members, bundle.records)
            archive_record = {"original": pins(bundle.raw_archive), "compressed": transport,
                              "encoding": "gzip+exact-binary-parts"}
            calls.clear()
            with mock.patch.dict(api.LIMITS, {"text_part_bytes": 64}):
                manifest, pin = api.retain_members(FakeAPI(), bundle.members, [],
                    archive_record, checks, compressed, {"head": "1" * 40}, output)
        ordinary = [(path, raw) for path, raw in calls if path.startswith("selected/")]
        require([path for path, _ in ordinary] ==
                ["selected/" + n for n in sorted(bundle.members) if n != bundle.envelope_path]
                and len(ordinary) == 12
                and all(raw == bundle.members[path[len("selected/"):]] for path, raw in ordinary),
                "all twelve ordinary selected records retain exact bytes and order")
        envelope_calls = [(path, raw) for path, raw in calls if path.startswith("data_envelope_parts/")]
        require(b"".join(raw for _, raw in envelope_calls) == bundle.members[bundle.envelope_path]
                and len(envelope_calls) == len(manifest["envelope_parts"]),
                "complete original envelope remains an exact UTF8 partition")
        offset = 0
        for index, (part, (path, raw)) in enumerate(zip(manifest["envelope_parts"], envelope_calls)):
            require(part["index"] == index and part["path"] == path and part["offset"] == offset
                    and all(part[k] == pins(raw)[k] for k in ("bytes", "sha256", "git_blob")),
                    "each envelope part retains exact byte identity and offset")
            raw.decode("utf-8")
            offset += len(raw)
        require(offset == len(bundle.members[bundle.envelope_path])
                and manifest["original_envelope"] == pins(bundle.members[bundle.envelope_path])
                and manifest["selected_member_count"] == len(manifest["selected_members"]) == 13,
                "all envelope bytes and selected members are covered")
        compressed_calls = [(path, raw) for path, raw in calls if path == "data_original/ORIGINAL.olean.gz"]
        require(compressed_calls == [("data_original/ORIGINAL.olean.gz", bundle.compressed)]
                and manifest["compressed_original_object"] ==
                    {**pins(bundle.compressed), "remote_full_readback": True}
                and pin == {**pins((output / "CUSTODY_MANIFEST.json").read_bytes()), "remote_full_readback": True},
                "original gzip and complete manifest have full byte custody")
        for key in ("original_job_log_endpoint_requests", "prior_artifact_acquisitions",
                    "automatic_retries", "native_subject_invocations", "Lean_invocations",
                    "raw_object_gzip_decodes", "object_installations", "Git_ref_changes"):
            require(manifest[key] == 0, "custody does not authorize another acquisition or proof")
        for key in ("raw_object_identity_verified", "object_reusable", "canonical_acceptance", "ledger_adoption"):
            require(manifest[key] is False, "gzip retention does not qualify the raw object")
        require(manifest["current_transfer_ordinal"] == manifest["original_artifact_acquisitions"] == 1
                and manifest["whole_original_archive_preserved_losslessly"] is True
                and manifest["unselected_archive_members_not_inflated"] is True
                and manifest["publications_are_unreferenced_content_addressed_blobs_only"] is True,
                "precise first-artifact data-only custody scope")
        wrong_checks = dict(checks, compressed=pins(b"INVENTED OTHER GZIP"))
        with patched_bundle(api, bundle):
            rejects(lambda: api.retain_members(FakeAPI(), bundle.members, [], archive_record,
                wrong_checks, compressed, {}, output), RuntimeError, "Data compressed identity")


def run_mocked_main(ctx, base, mode="success"):
    api = ctx.api
    bundle = invented_bundle(ctx)
    root = base / "workspace"
    runner_temp = base / "runner"
    root.mkdir(parents=True)
    runner_temp.mkdir()
    gate = write_metadata(root / api.GATE / "gate", bundle)
    for field, filename, raw in (
            ("tests", "tests.py", b"# INVENTED STAGED FIXTURE\n"),
            ("source_peer", "SOURCE_PEER.json", json_bytes({"synthetic_only": True, "kind": "source"})),
            ("fixture_peer", "FIXTURE_PEER.json", json_bytes({"synthetic_only": True, "kind": "fixture"}))):
        (gate / filename).write_bytes(raw)
        bundle.cfg[field] = pins(raw)
    if mode == "invalid_scope":
        bundle.cfg["original_job_log_requests"] = 1
    if mode == "wrong_fixture_peer":
        (gate / "FIXTURE_PEER.json").write_bytes(b"INVENTED WRONG PEER")
    (gate / "INPUTS.json").write_bytes(json_bytes(bundle.cfg))
    output = runner_temp / "p196-head13-data-artifact-custody-evidence"
    clock = SimpleNamespace(value=0.0)
    events = []
    clients = []
    hash_calls = []
    finalization_fault = []
    partial = b"INVENTED PARTIAL ARCHIVE PREFIX\x00\xff"
    latch_bytes = b"INVENTED EXISTING EXCLUSIVE LATCH\n"
    real_pin_file = api.pin_file
    real_atomic_json = api.atomic_json
    real_read_members = api.read_members
    real_compress_archive = api.compress_archive
    real_validate_member_metadata = api.validate_member_metadata
    api.HTTP_READS.clear()

    def bounded_pin(path, maximum, deadline, now=None):
        hash_calls.append({"maximum": maximum, "deadline": deadline})
        require(deadline <= 60.0 and deadline <= api.LIMITS["controller_wall_seconds"],
                "each actual main hash uses the inherited bounded deadline")
        if mode == "initial_hash_failure" and len(hash_calls) == 1:
            raise RuntimeError("invented initial hash deadline failure")
        if mode == "final_hash_failure" and len(hash_calls) == 2:
            raise RuntimeError("invented final hash deadline failure")
        return real_pin_file(path, maximum, deadline, now=lambda: clock.value)

    def atomic(path, value):
        if path.name == "RESULT.json" and value.get("status") == \
                "COMPLETE_ORIGINAL_ARTIFACT_AND_DATA_GZIP_RETAINED_RAW_PENDING":
            if mode == "final_receipt_failure" and not finalization_fault:
                finalization_fault.append("INVENTED_WRITE_FAILURE")
                raise OSError("invented final receipt write failure")
            real_atomic_json(path, value)
            if mode == "late_finalization":
                clock.value = api.LIMITS["controller_wall_seconds"] + 1.0
            return
        return real_atomic_json(path, value)

    def checked_members(raw, deadline):
        require(("archive_published",) in events, "whole archive retained before member interpretation")
        events.append(("interpret_members",))
        require(deadline == api.LIMITS["hash_wall_seconds"], "bounded member inspection")
        return real_read_members(raw, deadline)

    def checked_compress(raw, path, deadline):
        require(deadline == api.LIMITS["archive_compression_wall_seconds"], "bounded archive compression")
        if mode == "archive_compression_failure":
            raise RuntimeError("invented archive compression failure")
        return real_compress_archive(raw, path, deadline)

    def checked_metadata(members, records):
        require(("archive_published",) in events, "archive precedes semantic member checks")
        value = real_validate_member_metadata(members, records)
        if mode == "metadata_failure":
            raise RuntimeError("invented selected metadata failure")
        return value

    class FakeAPI:
        def __init__(self, token, destination, deadline):
            require(token == FAKE_TOKEN and destination == output
                    and deadline == api.LIMITS["controller_wall_seconds"], "fixed mocked client boundary")
            self.output = destination
            self.deadline = deadline
            self.archive_requests = 0
            self.blob_rows = []
            self.cache = {}
            self.published = {}
            clients.append(self)

        def bound(self):
            require(clock.value <= self.deadline, "mocked client deadline")

        def json_request(self, method, path, label, body=None, maximum=None):
            prefix = "/repos/" + api.REPOSITORY
            run_path = prefix + "/actions/runs/" + str(bundle.target["run_id"])
            artifact_path = prefix + "/actions/artifacts/" + str(bundle.target["artifact_id"])
            require(method == "GET" and path in (run_path, artifact_path) and body is None,
                    "mocked main metadata is confined to the saved original run")
            events.append(("metadata", path))
            api.HTTP_READS.append({"kind": label, "status": "MOCKED_COMPLETE", "retry_count": 0})
            value = bundle.run if path == run_path else bundle.artifact
            if mode == "latch_collision" and path == artifact_path:
                (output / "ARCHIVE_ACQUISITION.STARTED.json").write_bytes(latch_bytes)
            return json_bytes(value), value

        def download_archive(self, path):
            require(self.archive_requests == 0, "mocked archive call cannot retry")
            latch_path = output / "ARCHIVE_ACQUISITION.STARTED.json"
            require(latch_path.is_file(), "pre-request latch exists before any transfer")
            latch = api.strict_json(latch_path.read_bytes())
            require(latch["current_transfer_ordinal"] == 1 and latch["current_request_limit"] == 1
                    and latch["original_job_log_requests"] == 0 and latch["retry_count"] == 0,
                    "precise pre-request latch scope")
            state = api.strict_json((output / "RESULT.json").read_bytes())
            require(state["archive_acquisition_started"] is True, "started receipt precedes transfer")
            self.archive_requests = 1
            events.append(("download",))
            api.HTTP_READS.append({"kind": "MOCKED_ARCHIVE", "status": "MOCKED_STARTED", "retry_count": 0})
            with path.open("xb") as handle:
                handle.write(partial if mode == "partial_download" else bundle.raw_archive)
                handle.flush()
                os.fsync(handle.fileno())
            if mode == "partial_download":
                raise OSError("invented transfer interruption")
            return len(bundle.raw_archive)

        def put_blob(self, data, logical_path):
            expected = pins(data)
            if expected["git_blob"] in self.cache:
                return dict(self.cache[expected["git_blob"]])
            row = {"logical_path": logical_path, "pin": expected, "status": "CREATE_DISPATCHED",
                   "retry_count": 0, "remote_full_readback": False}
            self.blob_rows.append(row)
            real_atomic_json(output / "BLOBS.json", self.blob_rows)
            events.append(("blob", logical_path))
            if (mode == "unknown_blob" and logical_path == "original_archive_gzip_parts/part0000.bin") or \
                    (mode == "envelope_publication_failure" and logical_path.startswith("data_envelope_parts/")):
                raise OSError("invented unknown create response")
            row["status"] = "REMOTE_FULL_READBACK"
            row["remote_full_readback"] = True
            real_atomic_json(output / "BLOBS.json", self.blob_rows)
            observed = {**expected, "remote_full_readback": True}
            self.cache[expected["git_blob"]] = observed
            self.published[logical_path] = data
            if logical_path == "ORIGINAL_ARCHIVE_CUSTODY.json":
                events.append(("archive_published",))
            return dict(observed)

    env = {"GITHUB_WORKSPACE": str(root), "RUNNER_TEMP": str(runner_temp),
           "GITHUB_RUN_ID": "999", "GITHUB_RUN_ATTEMPT": "1",
           "GH_TOKEN": "" if mode == "missing_token" else FAKE_TOKEN}
    stdout = io.StringIO()
    with patched_bundle(api, bundle), mock.patch.dict(os.environ, env, clear=True), \
            mock.patch.object(api, "validate_activation", return_value={"head": "1" * 40}), \
            mock.patch.object(api, "CustodyAPI", FakeAPI), \
            mock.patch.object(api.signal, "signal", return_value=None), \
            mock.patch.object(api.time, "monotonic", side_effect=lambda: clock.value), \
            mock.patch.object(api, "pin_file", side_effect=bounded_pin), \
            mock.patch.object(api, "atomic_json", side_effect=atomic), \
            mock.patch.object(api, "read_members", side_effect=checked_members), \
            mock.patch.object(api, "compress_archive", side_effect=checked_compress), \
            mock.patch.object(api, "validate_member_metadata", side_effect=checked_metadata), \
            contextlib.redirect_stdout(stdout):
        code = api.main()
    retained = (output / "RESULT.json").read_bytes()
    result = api.strict_json(retained)
    lines = [line for line in stdout.getvalue().splitlines()
             if line.startswith("P196_HEAD13_DATA_ARTIFACT_CUSTODY_RESULT_BASE64=")]
    require(len(lines) == 1, "one actual main result marker")
    encoded = lines[0].split("=", 1)[1]
    decoded = base64.b64decode(encoded, validate=True)
    require(decoded == retained and base64.b64encode(decoded).decode() == encoded,
            "actual marker preserves complete final receipt")
    require(FAKE_TOKEN not in retained.decode() and FAKE_LOCATION not in retained.decode(),
            "failure/success receipts redact token and signed location")
    return SimpleNamespace(code=code, result=result, output=output, bundle=bundle, events=events,
                           clients=clients, hash_calls=hash_calls, partial=partial,
                           latch_bytes=latch_bytes, stdout=stdout.getvalue())


def test_11_main_success_latch_order_and_complete_retention(ctx):
    api = ctx.api
    with tempfile.TemporaryDirectory() as temporary:
        run = run_mocked_main(ctx, Path(temporary) / "success")
        require(run.code == 0 and run.result["status"] ==
                "COMPLETE_ORIGINAL_ARTIFACT_AND_DATA_GZIP_RETAINED_RAW_PENDING", "actual main mocked success")
        require(run.result["archive_acquisition_started"] is True
                and run.result["archive_download_complete"] is True
                and run.result["archive_identity_verified"] is True
                and run.result["current_original_artifact_acquisitions"] == 1
                and run.result["archive_member_count"] == 15
                and run.result["selected_member_count"] == 13, "complete single-transfer state")
        require([event[0] for event in run.events[:3]] == ["metadata", "metadata", "download"]
                and run.events.index(("archive_published",)) < run.events.index(("interpret_members",)),
                "metadata, fsynced latch, transfer, complete archive custody, then interpretation")
        require(run.events.count(("download",)) == 1
                and len(run.hash_calls) == 2 and all(row["deadline"] == 60.0 for row in run.hash_calls),
                "one transfer and two separately bounded hash passes")
        archive = run.output / "ORIGINAL_ARCHIVE.zip"
        archive_gzip = run.output / "ORIGINAL_ARCHIVE.zip.gz"
        require(archive.read_bytes() == run.bundle.raw_archive
                and run.result["retained_archive_file"] == pins(run.bundle.raw_archive)
                and archive_gzip.read_bytes() == gzip.compress(run.bundle.raw_archive, compresslevel=6, mtime=0),
                "whole archive and complete compressed transport retained")
        manifest_raw = (run.output / "CUSTODY_MANIFEST.json").read_bytes()
        manifest = api.strict_json(manifest_raw)
        require(len(manifest["selected_members"]) == 13 and run.result["custody_manifest"] ==
                {**pins(manifest_raw), "remote_full_readback": True},
                "complete manifest and publication receipt")
        published = run.clients[0].published
        transport = run.result["original_archive"]["compressed"]
        require(b"".join(published[part["path"]] for part in transport["parts"]) == archive_gzip.read_bytes()
                and transport["whole"] == pins(archive_gzip.read_bytes())
                and run.result["original_archive"]["original"] == pins(run.bundle.raw_archive),
                "all compressed archive parts preserve the full exact ZIP")
        require(b"".join(published[part["path"]] for part in manifest["envelope_parts"]) ==
                run.bundle.members[run.bundle.envelope_path]
                and published["data_original/ORIGINAL.olean.gz"] == run.bundle.compressed
                and run.result["compressed_original_object"] ==
                    {**pins(run.bundle.compressed), "remote_full_readback": True},
                "complete envelope and original Data gzip are preserved")
        for key in ("original_job_log_endpoint_requests", "prior_original_artifact_acquisitions",
                    "automatic_retries", "native_subject_invocations", "Lean_invocations",
                    "raw_object_gzip_decodes", "object_installations", "Git_ref_changes"):
            require(run.result[key] == 0, "main does not expand data-only custody")
        for key in ("raw_object_identity_verified", "object_reusable", "canonical_acceptance", "ledger_adoption"):
            require(run.result[key] is False, "success does not qualify a raw object")
        require(run.result["deadline_policy"]["archive_hash_seconds_per_pass"] == 60
                and run.result["deadline_policy"]["archive_compression_seconds"] == 120
                and run.result["deadline_policy"]["cooperative_seconds"] == 1080
                and run.result["deadline_policy"]["hard_outer_minutes_including_stdout"] == 20,
                "exact finalization deadline contract")


def test_12_main_failures_preserve_bytes_and_revoke_success(ctx):
    api = ctx.api
    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)
        modes = ("invalid_scope", "wrong_fixture_peer", "missing_token", "latch_collision",
                 "partial_download", "initial_hash_failure", "unknown_blob", "final_hash_failure",
                 "late_finalization", "final_receipt_failure", "archive_compression_failure",
                 "metadata_failure", "envelope_publication_failure")
        for mode in modes:
            run = run_mocked_main(ctx, base / mode, mode)
            require(run.code == 2 and run.result["status"] ==
                    "STOPPED_WITH_PRESERVED_ARCHIVE_AND_PUBLICATION_JOURNAL",
                    "all mocked failures revoke ordinary success")
            require(run.events.count(("download",)) <= 1
                    and run.result["automatic_retries"] == 0
                    and run.result["original_job_log_endpoint_requests"] == 0,
                    "failure never triggers transfer or original-log retry")
            archive = run.output / "ORIGINAL_ARCHIVE.zip"
            if mode in ("invalid_scope", "wrong_fixture_peer", "missing_token"):
                require(not run.clients and not archive.exists()
                        and run.result["archive_acquisition_started"] is False,
                        "pre-acquisition failure makes no client or archive")
            elif mode == "latch_collision":
                require(run.result["failure"]["type"] == "FileExistsError"
                        and run.result["current_original_artifact_acquisitions"] == 0
                        and run.result["archive_acquisition_started"] is False
                        and (run.output / "ARCHIVE_ACQUISITION.STARTED.json").read_bytes() == run.latch_bytes
                        and not archive.exists(), "existing latch is preserved before any transfer")
            elif mode == "partial_download":
                require(archive.read_bytes() == run.partial
                        and run.result["retained_archive_file"] == pins(run.partial)
                        and run.result["archive_download_complete"] is False
                        and run.result["archive_acquisition_started"] is True,
                        "partial archive prefix and exact failure receipt retained")
            else:
                require(archive.read_bytes() == run.bundle.raw_archive,
                        "complete archive is retained even when later custody fails")
            if mode == "unknown_blob":
                rows = api.strict_json((run.output / "BLOBS.json").read_bytes())
                require(len(rows) == 1 and rows[0]["status"] == "CREATE_DISPATCHED"
                        and rows[0]["remote_full_readback"] is False
                        and run.events.count(("blob", "original_archive_gzip_parts/part0000.bin")) == 1
                        and ("interpret_members",) not in run.events,
                        "unknown blob outcome retained without retry or interpretation")
            if mode in ("metadata_failure", "envelope_publication_failure"):
                require(("archive_published",) in run.events and ("interpret_members",) in run.events
                        and (run.output / "ORIGINAL_ARCHIVE_CUSTODY.json").is_file(),
                        "member-stage failure preserves complete earlier archive custody")
            if mode == "envelope_publication_failure":
                rows = api.strict_json((run.output / "BLOBS.json").read_bytes())
                unknown = [row for row in rows if row["status"] == "CREATE_DISPATCHED"]
                require(len(unknown) == 1 and unknown[0]["logical_path"].startswith("data_envelope_parts/")
                        and unknown[0]["remote_full_readback"] is False
                        and sum(event[0] == "blob" and event[1].startswith("data_envelope_parts/")
                                for event in run.events) == 1,
                        "unknown envelope create is preserved without retry")
            if mode == "archive_compression_failure":
                require(run.result["archive_identity_verified"] is True
                        and not any(event[0] == "blob" for event in run.events)
                        and ("interpret_members",) not in run.events,
                        "compression failure retains raw ZIP without interpretation")
            if mode == "initial_hash_failure":
                require(run.result["archive_identity_verified"] is False
                        and not any(event[0] == "blob" for event in run.events),
                        "initial hash failure cannot publish or adopt archive identity")
            if mode == "final_hash_failure":
                require(run.result["retained_archive_hash_failure"]["file_preserved"] is True
                        and run.result["retained_archive_hash_failure"]["complete_receipt_success_revoked"] is True,
                        "post-success hash failure revokes COMPLETE")
            if mode in ("late_finalization", "final_receipt_failure"):
                require(run.result["finalization_failure"]["complete_receipt_success_revoked"] is True
                        and run.result["finalization_failure"]["archive_and_publication_journal_preserved"] is True
                        and (run.output / "BLOBS.json").is_file(),
                        "final deadline/write failure preserves all evidence and revokes COMPLETE")
        existing_root = base / "existing"
        output = existing_root / "p196-head13-data-artifact-custody-evidence"
        output.mkdir(parents=True)
        (output / "sentinel").write_bytes(b"INVENTED EXISTING EXECUTION")
        with mock.patch.dict(os.environ, {"GITHUB_WORKSPACE": str(base),
                                         "RUNNER_TEMP": str(existing_root)}, clear=True):
            rejects(api.main, RuntimeError, "existing custody output")
        require((output / "sentinel").read_bytes() == b"INVENTED EXISTING EXECUTION"
                and not (output / "RESULT.json").exists(), "existing execution is untouched")


TESTS = (
    test_01_strict_json_pins_and_fixed_eight_bindings,
    test_02_actual_activation_inverse_and_live_archive_identity,
    test_03_api_endpoint_confinement_request_limits_and_bounds,
    test_04_actual_redirect_stream_and_token_removal,
    test_05_stream_bounds_deadlines_partial_and_exclusive,
    test_06_bounded_hash_archive_identity_and_utf8_parts,
    test_07_thirteen_selected_members_two_raw_headers_and_zip_limits,
    test_08_original_metadata_envelope_and_compressed_identity,
    test_09_blob_readback_cache_and_unknown_no_retry,
    test_10_whole_archive_envelope_and_compressed_data_retention,
    test_11_main_success_latch_order_and_complete_retention,
    test_12_main_failures_preserve_bytes_and_revoke_success,
)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--report", required=True, type=Path)
    parser.add_argument("--reader", type=Path, default=Path(__file__).with_name("reader.py"))
    options = parser.parse_args()
    require(len(TESTS) == REQUIRED_TESTS == 12 and len({test.__name__ for test in TESTS}) == 12,
            "exact twelve distinct required cases")
    outcomes = []
    preflight_failure = None
    ctx = None
    with deny_external_io():
        try:
            ctx = load_context(options.reader)
        except BaseException as error:
            preflight_failure = {"error_type": type(error).__name__, "subject_not_called": True}
        else:
            for test in TESTS:
                ctx.api.HTTP_READS.clear()
                before = len(FORBIDDEN_ATTEMPTS)
                try:
                    test(ctx)
                    require(len(FORBIDDEN_ATTEMPTS) == before, "unexpected unmocked I/O attempt")
                except BaseException as error:
                    outcomes.append({"name": test.__name__, "passed": False,
                                     "error_type": type(error).__name__})
                else:
                    outcomes.append({"name": test.__name__, "passed": True})
    passed = sum(row["passed"] for row in outcomes)
    success = (preflight_failure is None and len(outcomes) == 12 and passed == 12
               and not FORBIDDEN_ATTEMPTS)
    report = {
        "schema": "p196-head13-data-artifact-custody-synthetic12-result-v1",
        "status": "PASS" if success else "FAIL", "required": 12, "executed": len(outcomes),
        "passed": passed, "failed": len(outcomes) - passed, "preflight_failure": preflight_failure,
        "reader": READER_PIN, "contract": CONTRACT_PIN, "source_peer": None if ctx is None else ctx.cfg["source_peer"],
        "baseline_source_peer": BASELINE_SOURCE_PEER_PIN,
        "history_pins": HISTORY_PINS, "cases": outcomes,
        "denied_external_io_attempts": len(FORBIDDEN_ATTEMPTS),
        "real_network_requests": 0, "real_subprocess_invocations": 0,
        "original_log_or_payload_access": 0, "Lean_invocations": 0,
        "raw_object_gzip_decodes": 0, "object_installations": 0,
        "scope": "Invented archives, member payloads and metadata; actual reader APIs under explicit mocks.",
    }
    options.report.parent.mkdir(parents=True, exist_ok=True)
    with options.report.open("xb") as handle:
        handle.write(json_bytes(report))
    print(json.dumps({"status": report["status"], "required": 12,
                      "executed": len(outcomes), "passed": passed}))
    return 0 if success else 1


if __name__ == "__main__":
    sys.exit(main())
