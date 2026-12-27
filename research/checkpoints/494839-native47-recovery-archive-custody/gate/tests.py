#!/usr/bin/env python3
"""Exactly12 mocked cases for the frozen Native47 archive-custody reader.

Only source and pinned metadata may be read from the staged gate. Every archive,
member payload, signed location and token used by the tests is invented. Network
and subprocess entry points are denied unless a case installs an explicit mock.
Do not execute this fixture during source preparation.
"""
import argparse
import base64
import contextlib
import copy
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
    "git_blob": "38e658489f302f0242ef2399429d48440484cddd",
    "bytes": 41521,
    "sha256": "996a8bb8c7decd4037e5bf6df247bf11f09045f2b8c8fdcf52f200ef92788a56"
}
CONTRACT_PIN = {
    "git_blob": "0a8ad7750ea32457499858e80e59a57f74cc0eec",
    "bytes": 7979,
    "sha256": "734f899b219e44c0abfed57609d0f3a7eff295704a64be42919f5052d4256ae3"
}
SOURCE_PEER_PIN = {
    "git_blob": "cf2256a856db01c85f5299813f6e93e86b7498d2",
    "bytes": 5050,
    "sha256": "a552cdcddfb7b18d8c1ae52f6b10801531072fc4d50e574206856b5f9b379294"
}
HISTORY_PINS = {
    "RECOVERY_ACTIVATION.json": {
        "git_blob": "182e2578595f02b09ea05ae9aa12a091c4834597",
        "bytes": 22827,
        "sha256": "5a1d57a4ef57f6a13c2a95214596aebf13a9faf48567d714d6468ed73768dca2"
    },
    "READER_RESULT.json": {
        "git_blob": "1c6f7ef9305f43254fa9a96d99dbe943aadc6b4d",
        "bytes": 3134,
        "sha256": "2fa31baf38f88a99f522ff9f73a022dab7a7fcec34b7fe531036bfe1c6d800c8"
    },
    "READER_AUTHENTICATION.json": {
        "git_blob": "a94378719dce28333b85299a8c7b38678561c30b",
        "bytes": 4397,
        "sha256": "a0df7b9e7e1180522e961d8c029909faf0095a84464c5a7dd9883cf5dd366c22"
    },
    "ARCHIVE_ACQUISITION.json": {
        "git_blob": "6d900d96affc8d61b293e2f874c8d77a7554df75",
        "bytes": 1971,
        "sha256": "a372885f7e0f2f61db35fbbf6e76ea859558c4f55f24aa46843d5748c53a7e69"
    },
    "FILE_REFERENCE_MATERIALIZATION.json": {
        "git_blob": "cfd5a3a1209cc69d10448f24469f9b369f03bfae",
        "bytes": 947,
        "sha256": "26756dd0d44ded8125caf7f2f09e778deff4e762bae90b791eb40f437cd9bba4"
    },
    "RECOVERY_INPUTS.json": {
        "git_blob": "5400647432ee6b145453a2460810dce04272140a",
        "bytes": 5757,
        "sha256": "43e03bad19143fab6f767fd33eeca7a80d3cc6581f3ff4c6cc5e7055ff4dbffe"
    },
    "ORIGINAL_TERMINAL.json": {
        "git_blob": "a1c76321ade6873a8f582cf4176c9d27850c62c9",
        "bytes": 32573,
        "sha256": "0d6dd8916410094b55e2a3f40b43ab75cc153b35c8d636866301afb876697ead"
    },
    "FIRST_REQUEST_FAILURE.json": {
        "git_blob": "890da917cc2b35baa02cc8931a70c75029f57b4f",
        "bytes": 1761,
        "sha256": "8f9efdcd739d232f4db8d3fa15f41f064789e943b6a36997a0e53c9d40ce5a18"
    },
    "FIRST_REQUEST_LATCH.json": {
        "git_blob": "36fbc79f483773a28c458c9a78c81300213c9314",
        "bytes": 1990,
        "sha256": "7575e94c1a3ed34b5d6526dbe22c81bcd54a2e362b4e312fd0a1ab9ff0ba58ae"
    }
}
REQUIRED_TESTS = 12
FAKE_TOKEN = "INVENTED_FIXTURE_TOKEN_NOT_A_CREDENTIAL"
FAKE_LOCATION = "https://synthetic.blob.core.windows.net/invented/archive?sig=FIXTURE_ONLY"
EVIDENCE = "p196-native47-log-recovery2-evidence/"
CONTROL = "p196-native47-log-recovery2-control/"
FIXTURES = "p196-native47-log-recovery2-fixtures/"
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
    require(pins(raw) == READER_PIN, "frozen archive reader identity")
    spec = importlib.util.spec_from_file_location("archive_custody_fixture_reader", reader_path)
    require(spec is not None and spec.loader is not None, "reader import specification")
    api = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(api)
    gate = reader_path.parent
    cfg = api.strict_json((gate / "INPUTS.json").read_bytes())
    require(cfg["reader"] == READER_PIN and cfg["contract"] == CONTRACT_PIN
            and cfg["source_peer"] == SOURCE_PEER_PIN and cfg["bindings"] == HISTORY_PINS,
            "exact frozen source, contract, review and nine metadata bindings")
    require(pins((gate / "CONTRACT.json").read_bytes()) == CONTRACT_PIN
            and pins((gate / "SOURCE_PEER.json").read_bytes()) == SOURCE_PEER_PIN,
            "staged contract and closed source peer")
    require(pins(Path(__file__).read_bytes()) == cfg["tests"], "current staged fixture identity")
    history = {}
    for name, expected in HISTORY_PINS.items():
        history[name] = (gate / name).read_bytes()
        require(pins(history[name]) == expected, "whole staged history metadata identity")
    require(api.BINDINGS == HISTORY_PINS and cfg["target"] == api.TARGET
            and cfg["limits"] == api.LIMITS and cfg["expected_members"] == api.EXPECTED_MEMBERS
            and len(api.EXPECTED_MEMBERS) == 17 and cfg["required_synthetic_tests"] == 12,
            "fixed archive target, limits and seventeen member names")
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
    raw_log = b"INVENTED PAYLOAD ONLY\r\n" + "\u4f60\u597d\u03bb".encode("utf-8") + b"\n"
    original_run = json_bytes({"id": 9, "synthetic_only": True})
    original_jobs = json_bytes({"jobs": [{"id": 10, "synthetic_only": True}]})
    recovery_inputs = {"reader": pins(b"INVENTED OLD READER SOURCE"), "synthetic_only": True}
    result = {
        "schema": "p196-native47-original-log-recovery2-result-v1",
        "status": "SECOND_ORIGINAL_LOG_RAW_BYTES_RECOVERED",
        "download_completed": True, "log_acquisition_started": True,
        "original": copy.deepcopy(target["original_target"]),
        "recovery_run_id": str(target["recovery_run_id"]), "recovery_run_attempt": "1",
        "activation": {"head": target["recovery_head_sha"]},
        "prior_original_log_request_count": 1, "current_original_log_request_count": 1,
        "current_original_log_acquisition_attempt": 2,
        "first_acquisition_outcome": "UNKNOWN_NO_BYTES_RETURNED",
        "source_invocations": 0, "Lean_invocations": 0, "source_replays": 0,
        "original_artifact_acquisitions": 0, "proof_or_object_acceptance": False,
        "retained_original_log": {**pins(raw_log), "complete": True},
        "live_original_metadata": {"run": pins(original_run), "jobs": pins(original_jobs)},
    }
    records = {
        "RECOVERY_ACTIVATION.json": {"synthetic_only": True},
        "READER_RESULT.json": result,
        "READER_AUTHENTICATION.json": {
            "reader_result": pins(json_bytes(result)), "qualification": {"Native47_objects_qualified": 0}},
        "ARCHIVE_ACQUISITION.json": {
            "artifact_id": target["artifact_id"], "recovery_run_id": target["recovery_run_id"],
            "file_id": target["existing_file_id"], "download_request_count": 1},
        "FILE_REFERENCE_MATERIALIZATION.json": {
            "status": "SIGNED_TRANSFER_AVAILABLE_HOST_OFFLINE_BYTES_NOT_READ"},
        "RECOVERY_INPUTS.json": recovery_inputs,
        "ORIGINAL_TERMINAL.json": {"synthetic_only": True, "name": "terminal"},
        "FIRST_REQUEST_FAILURE.json": {"synthetic_only": True, "outcome": "UNKNOWN_NO_BYTES_RETURNED"},
        "FIRST_REQUEST_LATCH.json": {"synthetic_only": True, "attempt": 1},
    }
    record_bytes = {name: json_bytes(value) for name, value in records.items()}
    bindings = {name: pins(value) for name, value in record_bytes.items()}
    fixture = {
        "status": "PASS", "required": 12, "executed": 12, "passed": 12, "failed": 0,
        "cases": [{"name": "invented_%02d" % i, "passed": True} for i in range(12)],
        "reader": recovery_inputs["reader"], "real_network_requests": 0,
        "real_subprocess_invocations": 0, "original_log_or_payload_access": 0, "Lean_invocations": 0,
    }
    stdout = (b"P196_NATIVE47_LOG_RECOVERY2_RESULT_BASE64="
              + base64.b64encode(record_bytes["READER_RESULT.json"]) + b"\n")
    stderr = b""
    process = {
        "returncode": 0, "stdout_tee_returncode": 0, "run_id": str(target["recovery_run_id"]),
        "run_attempt": "1", "original_log_acquisition_attempt": 2,
        "first_request_outcome": "UNKNOWN_NO_BYTES_RETURNED",
        "stdout": pins(stdout), "stderr": pins(stderr),
    }
    members = {name: b"INVENTED MEMBER\n" for name in api.EXPECTED_MEMBERS}
    members.update({
        FIXTURES + "RESULT.json": json_bytes(fixture), FIXTURES + "STDOUT.txt": b"INVENTED FIXTURE PASS\n",
        FIXTURES + "STDERR.txt": b"", CONTROL + "PROCESS.json": json_bytes(process),
        CONTROL + "STDOUT.txt": stdout, CONTROL + "STDERR.txt": stderr,
        EVIDENCE + "RESULT.json": record_bytes["READER_RESULT.json"],
        EVIDENCE + "INPUTS.original.json": record_bytes["RECOVERY_INPUTS.json"],
        EVIDENCE + "LIVE_ORIGINAL_RUN.json": original_run,
        EVIDENCE + "LIVE_ORIGINAL_JOBS.json": original_jobs,
        EVIDENCE + "ORIGINAL_JOB.log": raw_log,
    })
    for name in ("ORIGINAL_TERMINAL.json", "FIRST_REQUEST_FAILURE.json", "FIRST_REQUEST_LATCH.json"):
        members[EVIDENCE + name] = record_bytes[name]
    raw_archive = archive_bytes(members)
    target["archive_bytes"] = len(raw_archive)
    target["archive_sha256"] = hashlib.sha256(raw_archive).hexdigest()
    cfg = copy.deepcopy(ctx.cfg)
    cfg.update({"ready": True, "target": target, "bindings": bindings, "raw_log": pins(raw_log)})
    run = {"id": target["recovery_run_id"], "run_attempt": 1, "head_sha": target["recovery_head_sha"],
           "head_branch": target["recovery_branch"], "status": "completed", "conclusion": "success"}
    artifact = {
        "id": target["artifact_id"], "name": target["artifact_name"],
        "size_in_bytes": target["archive_bytes"], "digest": "sha256:" + target["archive_sha256"],
        "expired": False, "workflow_run": {"id": target["recovery_run_id"],
            "head_sha": target["recovery_head_sha"], "head_branch": target["recovery_branch"]},
    }
    return SimpleNamespace(target=target, raw_log=raw_log, records=records, record_bytes=record_bytes,
                           bindings=bindings, cfg=cfg, members=members, raw_archive=raw_archive,
                           run=run, artifact=artifact)


@contextlib.contextmanager
def patched_bundle(api, bundle):
    with mock.patch.object(api, "TARGET", bundle.target), \
            mock.patch.object(api, "BINDINGS", bundle.bindings), \
            mock.patch.object(api, "RAW_LOG_PIN", pins(bundle.raw_log)):
        yield


def write_metadata(gate, bundle):
    gate.mkdir(parents=True, exist_ok=True)
    for name, raw in bundle.record_bytes.items():
        (gate / name).write_bytes(raw)
    return gate


def refresh_metadata(bundle):
    bundle.records["READER_AUTHENTICATION.json"]["reader_result"] = pins(
        json_bytes(bundle.records["READER_RESULT.json"]))
    bundle.record_bytes = {name: json_bytes(value) for name, value in bundle.records.items()}
    bundle.bindings = {name: pins(value) for name, value in bundle.record_bytes.items()}
    bundle.cfg["bindings"] = bundle.bindings


def test_01_strict_json_pins_and_fixed_nine_bindings(ctx):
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
    require(set(actual) == set(HISTORY_PINS) and len(actual) == 9, "actual staged metadata only")
    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)
        bundle = invented_bundle(ctx)
        with patched_bundle(api, bundle):
            gate = write_metadata(base / "base", bundle)
            require(api.validate_frozen(bundle.cfg, gate) == bundle.records, "invented complete metadata API")
            for key, wrong in (
                ("schema", "wrong"), ("target", {}), ("limits", {}), ("bindings", {}),
                ("raw_log", {}), ("required_synthetic_tests", 11), ("branch", "other"),
                ("workflow", "other"), ("owned_prefix", "other"), ("expected_members", []),
                ("current_archive_transfer_ordinal", 1), ("maximum_current_archive_requests", 2),
                ("original_job_log_requests", 1), ("Lean_invocations", 1), ("source_invocations", 1)):
                cfg = copy.deepcopy(bundle.cfg)
                cfg[key] = wrong
                rejects(lambda value=cfg: api.validate_frozen(value, gate))
            name = "FIRST_REQUEST_LATCH.json"
            (gate / name).write_bytes(bundle.record_bytes[name] + b" ")
            rejects(lambda: api.validate_frozen(bundle.cfg, gate), RuntimeError, "exact file pin")
        mutations = [
            ("READER_RESULT.json", ("status",), "UNKNOWN"),
            ("READER_RESULT.json", ("download_completed",), False),
            ("READER_RESULT.json", ("log_acquisition_started",), False),
            ("READER_RESULT.json", ("original", "job_id"), 1),
            ("READER_RESULT.json", ("recovery_run_id",), "1"),
            ("READER_RESULT.json", ("recovery_run_attempt",), "2"),
            ("READER_RESULT.json", ("activation", "head"), "0" * 40),
            ("READER_RESULT.json", ("prior_original_log_request_count",), 0),
            ("READER_RESULT.json", ("current_original_log_request_count",), 2),
            ("READER_RESULT.json", ("current_original_log_acquisition_attempt",), 1),
            ("READER_RESULT.json", ("first_acquisition_outcome",), "PASS"),
            ("READER_RESULT.json", ("source_invocations",), 1),
            ("READER_RESULT.json", ("Lean_invocations",), 1),
            ("READER_RESULT.json", ("source_replays",), 1),
            ("READER_RESULT.json", ("original_artifact_acquisitions",), 1),
            ("READER_RESULT.json", ("proof_or_object_acceptance",), True),
            ("READER_RESULT.json", ("retained_original_log", "complete"), False),
            ("READER_RESULT.json", ("retained_original_log", "sha256"), "0" * 64),
            ("ARCHIVE_ACQUISITION.json", ("artifact_id",), 1),
            ("ARCHIVE_ACQUISITION.json", ("recovery_run_id",), 1),
            ("ARCHIVE_ACQUISITION.json", ("file_id",), "wrong"),
            ("ARCHIVE_ACQUISITION.json", ("download_request_count",), 2),
            ("FILE_REFERENCE_MATERIALIZATION.json", ("status",), "RETRIED"),
            ("READER_AUTHENTICATION.json", ("qualification", "Native47_objects_qualified"), 1),
        ]
        for index, (filename, path, wrong) in enumerate(mutations):
            changed = invented_bundle(ctx)
            value = changed.records[filename]
            for key in path[:-1]:
                value = value[key]
            value[path[-1]] = wrong
            refresh_metadata(changed)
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
        require(api.validate_live(bundle.run, bundle.artifact) is True, "same saved archive and recovery")
        for key, wrong in (
                ("id", 1), ("run_attempt", 2), ("head_sha", "0" * 40), ("head_branch", "wrong"),
                ("status", "in_progress"), ("conclusion", "failure")):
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
    run_path = prefix + "/actions/runs/" + str(api.TARGET["recovery_run_id"])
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
            ("GET", prefix + "/actions/jobs/" + str(api.TARGET["original_target"]["job_id"]) + "/logs", None),
            ("GET", prefix + "/actions/runs/" + str(api.TARGET["original_target"]["run_id"]) + "/logs", None),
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
                RuntimeError, "single existing recovery archive")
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


def test_07_exact_seventeen_zip_members_and_zip_limits(ctx):
    api = ctx.api
    bundle = invented_bundle(ctx)
    for directories in (False, True):
        members, observations = api.read_members(archive_bytes(bundle.members, directories=directories))
        require(members == bundle.members and len([x for x in observations if not x["directory"]]) == 17,
                "all seventeen exact invented member bytes")
        require(all(x["pin"] == pins(members[x["path"]]) for x in observations if not x["directory"]),
                "complete per-member observations")

    def info(name, data, **overrides):
        value = SimpleNamespace(filename=name, data=data, external_attr=stat.S_IFREG << 16,
                                flag_bits=0, compress_type=zipfile.ZIP_STORED, file_size=len(data),
                                compress_size=len(data), CRC=0)
        for key, item in overrides.items():
            setattr(value, key, item)
        value.is_dir = lambda: value.filename.endswith("/")
        return value

    entries = [info(name, data) for name, data in bundle.members.items()]

    def run(items):
        class Archive:
            def __enter__(self):
                return self
            def __exit__(self, *args):
                return False
            def infolist(self):
                return items
            def open(self, entry, mode):
                require(mode == "r", "read-only invented archive")
                return io.BytesIO(entry.data)
        with mock.patch.object(api.zipfile, "ZipFile", return_value=Archive()):
            return api.read_members(b"INVENTED ARCHIVE DESCRIPTOR")

    require(run(entries)[0] == bundle.members, "mock ZIP exposes exact real member validator")
    rejects(lambda: run(entries[:-1]), RuntimeError, "all seventeen")
    rejects(lambda: run(entries + [entries[0]]), RuntimeError, "unique archive paths")
    rejects(lambda: run(entries * 4), RuntimeError, "entry bound")
    first = entries[0]
    for name in ("../escape", "/absolute", "./dot", "a//b", "a\\b", "a\0b", ""):
        changed = [info(name, first.data), *entries[1:]]
        rejects(lambda value=changed: run(value), RuntimeError, "safe relative")
    for overrides, fragment in (
            ({"external_attr": stat.S_IFLNK << 16}, "special file"),
            ({"flag_bits": 1}, "unencrypted"),
            ({"compress_type": zipfile.ZIP_BZIP2}, "unencrypted"),
            ({"file_size": api.LIMITS["maximum_member_bytes"] + 1}, "member size"),
            ({"file_size": len(first.data) + 1}, "complete archive member")):
        changed = [info(first.filename, first.data, **overrides), *entries[1:]]
        rejects(lambda value=changed: run(value), RuntimeError, fragment)
    rejects(lambda: run([info("unexpected.txt", b"x"), *entries[1:]]), RuntimeError, "exact regular")
    rejects(lambda: run([info("unexpected/", b"", external_attr=stat.S_IFDIR << 16), *entries]),
            RuntimeError, "expected empty")
    with mock.patch.dict(api.LIMITS, {"maximum_uncompressed_bytes": 1}):
        rejects(lambda: run(entries), RuntimeError, "total uncompressed")
    with mock.patch.dict(api.LIMITS, {"maximum_archive_entries": 16}):
        rejects(lambda: run(entries), RuntimeError, "entry bound")


def test_08_original_member_metadata_and_process_marker(ctx):
    api = ctx.api
    bundle = invented_bundle(ctx)
    with patched_bundle(api, bundle):
        checks = api.validate_member_metadata(bundle.members, bundle.records)
        require(checks == {"original_fixture_status": "PASS", "original_fixture_count": 12,
                           "original_reader_returncode": 0, "raw_log_identity_verified": True,
                           "source_or_object_acceptance": False}, "complete original metadata contract")
        for name in (
                "ORIGINAL_JOB.log", "RESULT.json", "INPUTS.original.json", "ORIGINAL_TERMINAL.json",
                "FIRST_REQUEST_FAILURE.json", "FIRST_REQUEST_LATCH.json",
                "LIVE_ORIGINAL_RUN.json", "LIVE_ORIGINAL_JOBS.json"):
            members = dict(bundle.members)
            members[EVIDENCE + name] += b" "
            rejects(lambda value=members: api.validate_member_metadata(value, bundle.records),
                    RuntimeError, "exact file pin")
        fixture = api.strict_json(bundle.members[FIXTURES + "RESULT.json"])
        for key, wrong in (
                ("status", "FAIL"), ("required", 11), ("executed", 11), ("passed", 11),
                ("failed", 1), ("cases", []), ("reader", {}),
                ("real_network_requests", 1), ("real_subprocess_invocations", 1),
                ("original_log_or_payload_access", 1), ("Lean_invocations", 1)):
            members = dict(bundle.members)
            members[FIXTURES + "RESULT.json"] = json_bytes(dict(fixture, **{key: wrong}))
            rejects(lambda value=members: api.validate_member_metadata(value, bundle.records))
        changed_fixture = copy.deepcopy(fixture)
        changed_fixture["cases"][7]["passed"] = False
        members = dict(bundle.members, **{FIXTURES + "RESULT.json": json_bytes(changed_fixture)})
        rejects(lambda: api.validate_member_metadata(members, bundle.records), RuntimeError, "twelve-case")
        process = api.strict_json(bundle.members[CONTROL + "PROCESS.json"])
        for key, wrong in (
                ("returncode", 1), ("stdout_tee_returncode", 1), ("run_id", "1"),
                ("run_attempt", "2"), ("original_log_acquisition_attempt", 1),
                ("first_request_outcome", "PASS"), ("stdout", pins(b"wrong")), ("stderr", pins(b"wrong"))):
            members = dict(bundle.members)
            members[CONTROL + "PROCESS.json"] = json_bytes(dict(process, **{key: wrong}))
            rejects(lambda value=members: api.validate_member_metadata(value, bundle.records))
        stdout = bundle.members[CONTROL + "STDOUT.txt"]
        for changed in (
                b"NO RESULT MARKER\n", stdout + stdout,
                b"P196_NATIVE47_LOG_RECOVERY2_RESULT_BASE64=" + b"x" * 65537 + b"\n",
                b"P196_NATIVE47_LOG_RECOVERY2_RESULT_BASE64=@@@\n",
                b"P196_NATIVE47_LOG_RECOVERY2_RESULT_BASE64=" + base64.b64encode(b"{}") + b"\n"):
            members = dict(bundle.members)
            members[CONTROL + "STDOUT.txt"] = changed
            members[CONTROL + "PROCESS.json"] = json_bytes(dict(process, stdout=pins(changed)))
            rejects(lambda value=members: api.validate_member_metadata(value, bundle.records), Exception)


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
        with mock.patch.dict(api.LIMITS, {"maximum_log_bytes": len(raw) - 1}):
            rejects(lambda: limited.put_blob(raw, "oversize"), RuntimeError, "bounded exact")


def test_10_all_members_and_exact_raw_partition_retention(ctx):
    api = ctx.api
    bundle = invented_bundle(ctx)
    with tempfile.TemporaryDirectory() as temporary:
        output = Path(temporary)
        calls = []

        class FakeAPI:
            archive_requests = 1
            def put_blob(self, data, path):
                calls.append((path, data))
                return {**pins(data), "remote_full_readback": True}
            def bound(self):
                return None

        with patched_bundle(api, bundle), mock.patch.dict(api.LIMITS, {"text_part_bytes": 8}):
            manifest, pin = api.retain_members(FakeAPI(), bundle.members, [],
                pins(bundle.raw_archive), {"synthetic_only": True}, {"head": "1" * 40}, output)
        member_calls = calls[:17]
        require([path for path, _ in member_calls] == ["members/" + n for n in sorted(bundle.members)]
                and all(data == bundle.members[path[len("members/"):]] for path, data in member_calls),
                "all original seventeen members preserved in exact order and bytes")
        require((output / "ORIGINAL_JOB.log").read_bytes() == bundle.raw_log
                and pin == {**pins((output / "CUSTODY_MANIFEST.json").read_bytes()),
                            "remote_full_readback": True}, "raw local copy and full manifest")
        part_calls = [(path, data) for path, data in calls if path.startswith("original_log_parts/")]
        require(b"".join(data for _, data in part_calls) == bundle.raw_log
                and len(part_calls) == len(manifest["raw_log_parts"]), "exact complete raw text partition")
        offset = 0
        for part, (path, data) in zip(manifest["raw_log_parts"], part_calls):
            require(part["path"] == path and part["offset"] == offset
                    and all(part[k] == pins(data)[k] for k in ("bytes", "sha256", "git_blob")),
                    "each retained part has exact pin and offset")
            offset += len(data)
        require(offset == len(bundle.raw_log) and len(manifest["members"]) == 17, "all byte coverage")
        for key in ("original_job_log_endpoint_requests", "original_Native47_artifact_requests",
                    "automatic_retries", "native_subject_invocations", "Lean_invocations",
                    "raw_object_decodes", "Git_ref_changes"):
            require(manifest[key] == 0, "custody does not authorize new acquisition or proof")
        for key in ("proof_or_object_acceptance", "canonical_acceptance", "ledger_adoption"):
            require(manifest[key] is False, "retention is not proof/object acceptance")
        require(manifest["current_transfer_ordinal"] == 2
                and manifest["publications_are_unreferenced_content_addressed_blobs_only"] is True,
                "precise existing-archive custody scope")
        with patched_bundle(api, bundle):
            rejects(lambda: api.retain_members(FakeAPI(), bundle.members, [], pins(bundle.raw_archive),
                {}, {}, output), FileExistsError)
        require((output / "ORIGINAL_JOB.log").read_bytes() == bundle.raw_log, "exclusive raw copy preserved")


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
    output = runner_temp / "p196-native47-archive-custody-evidence"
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
                "COMPLETE_EXISTING_ARCHIVE_AND_ALL17_MEMBERS_RETAINED_IN_GIT":
            if mode == "final_receipt_failure" and not finalization_fault:
                finalization_fault.append("INVENTED_WRITE_FAILURE")
                raise OSError("invented final receipt write failure")
            real_atomic_json(path, value)
            if mode == "late_finalization":
                clock.value = api.LIMITS["controller_wall_seconds"] + 1.0
            return
        return real_atomic_json(path, value)

    def checked_members(raw):
        require(("archive_published",) in events, "whole archive retained before member interpretation")
        events.append(("interpret_members",))
        return real_read_members(raw)

    class FakeAPI:
        def __init__(self, token, destination, deadline):
            require(token == FAKE_TOKEN and destination == output
                    and deadline == api.LIMITS["controller_wall_seconds"], "fixed mocked client boundary")
            self.output = destination
            self.deadline = deadline
            self.archive_requests = 0
            self.blob_rows = []
            self.cache = {}
            clients.append(self)

        def bound(self):
            require(clock.value <= self.deadline, "mocked client deadline")

        def json_request(self, method, path, label, body=None, maximum=None):
            prefix = "/repos/" + api.REPOSITORY
            run_path = prefix + "/actions/runs/" + str(bundle.target["recovery_run_id"])
            artifact_path = prefix + "/actions/artifacts/" + str(bundle.target["artifact_id"])
            require(method == "GET" and path in (run_path, artifact_path) and body is None,
                    "mocked main metadata is confined to saved recovery")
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
            require(latch["current_transfer_ordinal"] == 2 and latch["current_request_limit"] == 1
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
            if mode == "unknown_blob" and logical_path == "RECOVERY_ARCHIVE.zip":
                raise OSError("invented unknown create response")
            row["status"] = "REMOTE_FULL_READBACK"
            row["remote_full_readback"] = True
            real_atomic_json(output / "BLOBS.json", self.blob_rows)
            observed = {**expected, "remote_full_readback": True}
            self.cache[expected["git_blob"]] = observed
            if logical_path == "RECOVERY_ARCHIVE.zip":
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
            contextlib.redirect_stdout(stdout):
        code = api.main()
    retained = (output / "RESULT.json").read_bytes()
    result = api.strict_json(retained)
    lines = [line for line in stdout.getvalue().splitlines()
             if line.startswith("P196_NATIVE47_ARCHIVE_CUSTODY_RESULT_BASE64=")]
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
                "COMPLETE_EXISTING_ARCHIVE_AND_ALL17_MEMBERS_RETAINED_IN_GIT", "actual main mocked success")
        require(run.result["archive_acquisition_started"] is True
                and run.result["archive_download_complete"] is True
                and run.result["archive_identity_verified"] is True
                and run.result["current_recovery_archive_acquisitions"] == 1
                and run.result["member_count"] == 17, "complete single-transfer state")
        require([event[0] for event in run.events[:3]] == ["metadata", "metadata", "download"]
                and run.events.index(("archive_published",)) < run.events.index(("interpret_members",)),
                "two metadata reads, fsynced latch, transfer, archive publication, then interpretation")
        require(run.events.count(("download",)) == 1
                and len(run.hash_calls) == 2 and all(row["deadline"] == 60.0 for row in run.hash_calls),
                "one transfer and two separately bounded hash passes")
        archive = run.output / "RECOVERY_ARCHIVE.zip"
        require(archive.read_bytes() == run.bundle.raw_archive
                and run.result["retained_archive_file"] == pins(run.bundle.raw_archive),
                "whole archive retained after successful final hash")
        require((run.output / "ORIGINAL_JOB.log").read_bytes() == run.bundle.raw_log,
                "strict raw member retained exactly")
        manifest = api.strict_json((run.output / "CUSTODY_MANIFEST.json").read_bytes())
        require(len(manifest["members"]) == 17 and run.result["custody_manifest"] ==
                {**pins((run.output / "CUSTODY_MANIFEST.json").read_bytes()), "remote_full_readback": True},
                "complete manifest and publication receipt")
        for key in ("original_job_log_endpoint_requests", "original_Native47_artifact_requests",
                    "automatic_retries", "native_subject_invocations", "Lean_invocations",
                    "raw_object_decodes", "Git_ref_changes"):
            require(run.result[key] == 0, "main does not expand data-only custody")
        for key in ("proof_or_object_acceptance", "canonical_acceptance", "ledger_adoption"):
            require(run.result[key] is False, "success does not imply native acceptance")
        require(run.result["deadline_policy"]["archive_hash_seconds_per_pass"] == 60
                and run.result["deadline_policy"]["cooperative_seconds"] == 1080
                and run.result["deadline_policy"]["hard_outer_minutes_including_stdout"] == 20,
                "exact finalization deadline contract")


def test_12_main_failures_preserve_bytes_and_revoke_success(ctx):
    api = ctx.api
    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)
        modes = ("invalid_scope", "wrong_fixture_peer", "missing_token", "latch_collision",
                 "partial_download", "initial_hash_failure", "unknown_blob", "final_hash_failure",
                 "late_finalization", "final_receipt_failure")
        for mode in modes:
            run = run_mocked_main(ctx, base / mode, mode)
            require(run.code == 2 and run.result["status"] ==
                    "STOPPED_WITH_PRESERVED_ARCHIVE_AND_PUBLICATION_JOURNAL",
                    "all mocked failures revoke ordinary success")
            require(run.events.count(("download",)) <= 1
                    and run.result["automatic_retries"] == 0
                    and run.result["original_job_log_endpoint_requests"] == 0,
                    "failure never triggers transfer or original-log retry")
            archive = run.output / "RECOVERY_ARCHIVE.zip"
            if mode in ("invalid_scope", "wrong_fixture_peer", "missing_token"):
                require(not run.clients and not archive.exists()
                        and run.result["archive_acquisition_started"] is False,
                        "pre-acquisition failure makes no client or archive")
            elif mode == "latch_collision":
                require(run.result["failure"]["type"] == "FileExistsError"
                        and run.result["current_recovery_archive_acquisitions"] == 0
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
                        and run.events.count(("blob", "RECOVERY_ARCHIVE.zip")) == 1
                        and ("interpret_members",) not in run.events,
                        "unknown blob outcome retained without retry or interpretation")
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
        output = existing_root / "p196-native47-archive-custody-evidence"
        output.mkdir(parents=True)
        (output / "sentinel").write_bytes(b"INVENTED EXISTING EXECUTION")
        with mock.patch.dict(os.environ, {"GITHUB_WORKSPACE": str(base),
                                         "RUNNER_TEMP": str(existing_root)}, clear=True):
            rejects(api.main, RuntimeError, "existing custody output")
        require((output / "sentinel").read_bytes() == b"INVENTED EXISTING EXECUTION"
                and not (output / "RESULT.json").exists(), "existing execution is untouched")


TESTS = (
    test_01_strict_json_pins_and_fixed_nine_bindings,
    test_02_actual_activation_inverse_and_live_archive_identity,
    test_03_api_endpoint_confinement_request_limits_and_bounds,
    test_04_actual_redirect_stream_and_token_removal,
    test_05_stream_bounds_deadlines_partial_and_exclusive,
    test_06_bounded_hash_archive_identity_and_utf8_parts,
    test_07_exact_seventeen_zip_members_and_zip_limits,
    test_08_original_member_metadata_and_process_marker,
    test_09_blob_readback_cache_and_unknown_no_retry,
    test_10_all_members_and_exact_raw_partition_retention,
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
        "schema": "p196-native47-archive-custody-synthetic12-result-v1",
        "status": "PASS" if success else "FAIL", "required": 12, "executed": len(outcomes),
        "passed": passed, "failed": len(outcomes) - passed, "preflight_failure": preflight_failure,
        "reader": READER_PIN, "contract": CONTRACT_PIN, "source_peer": SOURCE_PEER_PIN,
        "history_pins": HISTORY_PINS, "cases": outcomes,
        "denied_external_io_attempts": len(FORBIDDEN_ATTEMPTS),
        "real_network_requests": 0, "real_subprocess_invocations": 0,
        "original_log_or_payload_access": 0, "Lean_invocations": 0,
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
