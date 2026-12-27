#!/usr/bin/env python3
"""Exactly12 synthetic cases for the frozen Recovery2 reader.

Network and subprocess entry points are denied. Responses, tokens and log bytes
are invented; the three JSON history files are fixed metadata. The reader main
is exercised only with explicit mocks. Do not run during source preparation.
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
import subprocess
import sys
import tempfile
import urllib.error
import urllib.request
from pathlib import Path
from types import SimpleNamespace
from unittest import mock

READER_PIN = {
    "git_blob": "51076e9bfee26878b039f3832278c354416e2f7d", "bytes": 23980,
    "sha256": "f57a652b7c9ab7298c28b07efb2682145af7cfe67fb8a42cbeb3b0df5ed4f103",
}
HISTORY_PINS = {
    "terminal_metadata": {
        "git_blob": "a1c76321ade6873a8f582cf4176c9d27850c62c9", "bytes": 32573,
        "sha256": "0d6dd8916410094b55e2a3f40b43ab75cc153b35c8d636866301afb876697ead",
    },
    "first_request_failure": {
        "git_blob": "890da917cc2b35baa02cc8931a70c75029f57b4f", "bytes": 1761,
        "sha256": "8f9efdcd739d232f4db8d3fa15f41f064789e943b6a36997a0e53c9d40ce5a18",
    },
    "first_request_latch": {
        "git_blob": "36fbc79f483773a28c458c9a78c81300213c9314", "bytes": 1990,
        "sha256": "7575e94c1a3ed34b5d6526dbe22c81bcd54a2e362b4e312fd0a1ab9ff0ba58ae",
    },
}
REQUIRED_TESTS = 12
FAKE_TOKEN = "INVENTED_FIXTURE_TOKEN_NOT_A_CREDENTIAL"
FAKE_LOCATION = "https://synthetic.blob.core.windows.net/invented/log?sig=FIXTURE_ONLY"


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
        return
    raise AssertionError("required rejection did not occur")


def forbidden(*args, **kwargs):
    raise AssertionError("real network or subprocess forbidden in synthetic fixtures")


@contextlib.contextmanager
def deny_external_io():
    with contextlib.ExitStack() as stack:
        for owner, name in [
            (socket, "create_connection"), (socket.socket, "connect"),
            (socket.socket, "connect_ex"), (urllib.request, "urlopen"),
            (urllib.request.OpenerDirector, "open"),
            (subprocess, "run"), (subprocess, "Popen"), (os, "system"), (os, "popen"),
        ]:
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
    require(pins(raw) == READER_PIN, "frozen reader identity")
    spec = importlib.util.spec_from_file_location("recovery2_fixture_reader", reader_path)
    require(spec is not None and spec.loader is not None, "reader import specification")
    api = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(api)
    gate = reader_path.parent
    cfg = api.strict_json((gate / "INPUTS.json").read_bytes())
    require(cfg["reader"] == READER_PIN and cfg["bindings"] == HISTORY_PINS,
            "fixed reader and three actual staged metadata pins")
    history = {}
    for label, filename in api.BINDING_FILES.items():
        value = (gate / filename).read_bytes()
        require(pins(value) == HISTORY_PINS[label], "exact staged historical metadata")
        history[label] = value
    return SimpleNamespace(api=api, gate=gate, cfg=cfg, history=history,
                           reader_path=reader_path, reader_raw=raw)


def history_gate(ctx, directory, overrides=None):
    directory.mkdir(parents=True)
    cfg = copy.deepcopy(ctx.cfg)
    for label, filename in ctx.api.BINDING_FILES.items():
        raw = ctx.history[label]
        if overrides and label in overrides:
            raw = json_bytes(overrides[label])
            cfg["bindings"][label] = pins(raw)
        (directory / filename).write_bytes(raw)
    return cfg


def invented_live_original(ctx):
    """Invent full live metadata; retained connector omissions remain unchanged."""
    original = ctx.api.ORIGINAL
    run = {"id": original["run_id"], "run_attempt": 1,
           "head_sha": original["head_sha"], "head_branch": original["branch"],
           "path": original["workflow"], "event": "push",
           "status": "completed", "conclusion": "cancelled"}
    job = {"id": original["job_id"], "run_id": original["run_id"], "run_attempt": 1,
           "head_sha": original["head_sha"], "status": "completed", "conclusion": "cancelled"}
    return run, job


def mock_main(ctx, directory, download, inject_latch=False):
    """Real main with fake API/activation; case11 checks activation separately."""
    api = ctx.api
    root, runner = directory / "checkout", directory / "runner"
    root.mkdir(parents=True)
    runner.mkdir(parents=True)
    gate = root / api.GATE / "gate"
    cfg = history_gate(ctx, gate)
    tests_raw = b"# invented fixture placeholder; never executed\n"
    (gate / "tests.py").write_bytes(tests_raw)
    cfg["tests"] = pins(tests_raw)
    (gate / "INPUTS.json").write_bytes(json_bytes(cfg))
    live_run, live_job = invented_live_original(ctx)
    events = []
    output = runner / "p196-native47-log-recovery2-evidence"
    old_latch = b"INVENTED_EXISTING_LATCH\x00\xff"

    class FakeAPI:
        def __init__(self, token, output_path):
            require(token == FAKE_TOKEN and output_path == output, "mock API identity")

        def get_json(self, path, label):
            events.append(("metadata", path, label))
            if label == "ORIGINAL_RUN_METADATA":
                value = live_run
            else:
                require(label == "ORIGINAL_JOBS_METADATA", "only two original metadata reads")
                value = {"total_count": 1, "jobs": [live_job]}
                if inject_latch:
                    (output / "ACQUISITION.STARTED.json").write_bytes(old_latch)
            return json_bytes(value), copy.deepcopy(value)

        def log_location(self):
            events.append(("log_location",))
            return FAKE_LOCATION

        def download(self, location, path, deadline):
            require(location == FAKE_LOCATION and path == output / "ORIGINAL_JOB.log",
                    "mock download confinement")
            events.append(("download",))
            return download(api, path, deadline)

    env = {"GITHUB_WORKSPACE": str(root), "RUNNER_TEMP": str(runner),
           "GH_TOKEN": FAKE_TOKEN, "GITHUB_RUN_ID": "987654321", "GITHUB_RUN_ATTEMPT": "1"}
    stream = io.StringIO()
    api.HTTP_READS.clear()
    with mock.patch.dict(os.environ, env, clear=True), \
            mock.patch.object(api, "validate_activation", return_value={"fixture_mock": True}), \
            mock.patch.object(api, "API", FakeAPI), \
            mock.patch.object(api.signal, "signal", return_value=None), \
            mock.patch.object(api.shutil, "disk_usage", return_value=SimpleNamespace(free=3 * 1024**3)), \
            contextlib.redirect_stdout(stream):
        code = api.main()
    result = api.strict_json((output / "RESULT.json").read_bytes())
    lines = stream.getvalue().splitlines()
    require(len(lines) == 1 and lines[0].startswith("P196_NATIVE47_LOG_RECOVERY2_RESULT_BASE64="),
            "one bounded metadata result marker")
    marker = lines[0].split("=", 1)[1]
    require(len(marker) <= 65536 and json.loads(base64.b64decode(marker, validate=True)) == result,
            "metadata marker preserves exact result")
    return code, result, output, events, old_latch


def test_01_strict_json_and_complete_pins(ctx):
    api = ctx.api
    raw = b'{"a":[0,1],"nested":{"value":"synthetic"}}'
    require(api.strict_json(raw) == {"a": [0, 1], "nested": {"value": "synthetic"}},
            "valid exact JSON")
    for duplicate in [b'{"a":1,"a":2}', b'{"x":{"a":1,"a":2}}']:
        rejects(lambda value=duplicate: api.strict_json(value), RuntimeError, "duplicate")
    rejects(lambda: api.strict_json(b"\xff"), UnicodeDecodeError)
    binary = b"\x00\xff\xfe\r\nSYNTHETIC\x80"
    expected = pins(binary)
    require(api.pin_bytes(binary) == expected and api.verify_bytes(binary, expected) == expected,
            "raw byte/hash/Git identity")
    for field, wrong in [("bytes", len(binary) + 1), ("sha256", "0" * 64), ("git_blob", "0" * 40)]:
        altered = dict(expected, **{field: wrong})
        rejects(lambda p=altered: api.verify_bytes(binary, p), RuntimeError, "exact file pin")
    rejects(lambda: api.verify_bytes(binary + b"!", expected), RuntimeError)
    require(pins(ctx.reader_raw) == READER_PIN, "actual bound source")


def test_02_fixed_config_and_three_histories(ctx):
    api = ctx.api
    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)
        cfg = history_gate(ctx, base / "valid")
        result = api.validate_frozen(cfg, base / "valid")
        require(result["first_acquisition_outcome"] == "UNKNOWN_NO_BYTES_RETURNED" and
                result["current_original_log_acquisition_attempt"] == 2 and
                result["complete_historical_pins"] == HISTORY_PINS and
                result["proof_or_object_acceptance"] is False, "history qualification preserved")
        changes = [("schema", "wrong"), ("repository", "other/repository"),
                   ("branch", "wrong"), ("workflow", "wrong"),
                   ("original_log_acquisition_attempt", 1), ("required_synthetic_tests", 13)]
        for field, wrong in changes:
            altered = copy.deepcopy(cfg)
            altered[field] = wrong
            rejects(lambda c=altered: api.validate_frozen(c, base / "valid"))
        altered = copy.deepcopy(cfg)
        altered["limits"]["maximum_log_bytes"] += 1
        rejects(lambda: api.validate_frozen(altered, base / "valid"))
        for mutate in [lambda c: c["bindings"].pop("first_request_latch"),
                       lambda c: c["bindings"].update({"extra": HISTORY_PINS["terminal_metadata"]}),
                       lambda c: c["bindings"]["terminal_metadata"].update({"sha256": "0" * 64})]:
            altered = copy.deepcopy(cfg)
            mutate(altered)
            rejects(lambda c=altered: api.validate_frozen(c, base / "valid"))
        altered = copy.deepcopy(cfg)
        altered["original"]["job_id"] += 1
        rejects(lambda: api.validate_frozen(altered, base / "valid"), RuntimeError,
                "fixed original identity and limits")
        historical = json.loads(ctx.history["terminal_metadata"])
        require("job" not in historical and len(historical["jobs"]) == 1
                and "head_sha" not in historical["jobs"][0]
                and "run_attempt" not in historical["jobs"][0],
                "retained connector job summary omissions remain exact")
        semantic_changes = [
            ("terminal_metadata", ["schema"], "wrong", "terminal observation qualification"),
            ("terminal_metadata", ["status"], "PASS", "terminal observation qualification"),
            ("terminal_metadata", ["run", "id"], 1, "historical original run identity"),
            ("terminal_metadata", ["run", "run_attempt"], 2, "historical original run identity"),
            ("terminal_metadata", ["run", "head_sha"], "0000000000000000000000000000000000000000", "historical original run identity"),
            ("terminal_metadata", ["run", "head_branch"], "other", "historical original run identity"),
            ("terminal_metadata", ["run", "path"], "other", "historical original run identity"),
            ("terminal_metadata", ["run", "event"], "workflow_dispatch", "historical original run identity"),
            ("terminal_metadata", ["run", "status"], "in_progress", "historical original run identity"),
            ("terminal_metadata", ["run", "conclusion"], "success", "historical original run identity"),
            ("terminal_metadata", ["jobs"], [], "historical job summary"),
            ("terminal_metadata", ["jobs", 0, "id"], 1, "historical job summary"),
            ("terminal_metadata", ["jobs", 0, "run_id"], 1, "historical job summary"),
            ("terminal_metadata", ["jobs", 0, "status"], "in_progress", "historical job summary"),
            ("terminal_metadata", ["jobs", 0, "conclusion"], "success", "historical job summary"),
            ("terminal_metadata", ["source_outcomes_inferred"], 1, "without inferred source outcomes"),
            ("terminal_metadata", ["cancellation_cause"], "TIMEOUT", "without inferred source outcomes"),
            ("terminal_metadata", ["original_log_requests"], 1, "without inferred source outcomes"),
            ("terminal_metadata", ["original_artifact_requests"], 1, "without inferred source outcomes"),
            ("first_request_failure", ["schema"], "wrong", "first request identity"),
            ("first_request_failure", ["status"], "PASS", "first request identity"),
            ("first_request_failure", ["run_id"], 1, "first request identity"),
            ("first_request_failure", ["job_id"], 1, "first request identity"),
            ("first_request_failure", ["run_attempt"], 2, "first request identity"),
            ("first_request_failure", ["head"], "0000000000000000000000000000000000000000", "first request identity"),
            ("first_request_failure", ["original_log_request_count"], 2, "consumed first request counts"),
            ("first_request_failure", ["original_artifact_request_count"], 1, "consumed first request counts"),
            ("first_request_failure", ["decoded_original_log_bytes_observed"], 1, "consumed first request counts"),
            ("first_request_failure", ["original_response_complete"], True, "consumed first request counts"),
            ("first_request_failure", ["server_side_result"], "PASS", "consumed first request counts"),
            ("first_request_failure", ["automatic_retry"], True, "consumed first request counts"),
            ("first_request_failure", ["per_source_outcomes"], "PASS", "consumed first request counts"),
            ("first_request_failure", ["unchanged_source_replays"], 1, "no first-request source or payload inference"),
            ("first_request_failure", ["new_native_invocations"], 1, "no first-request source or payload inference"),
            ("first_request_failure", ["parser_invocations"], 1, "no first-request source or payload inference"),
            ("first_request_failure", ["raw_payload_decompressions"], 1, "no first-request source or payload inference"),
            ("first_request_failure", ["exact_tool_response", "isError"], False, "retained exact transport error"),
            ("first_request_failure", ["exact_tool_response", "content"], [{"type": "text", "text": "invented unrelated error"}], "retained exact transport error"),
            ("first_request_latch", ["schema"], "wrong", "original first-request intent"),
            ("first_request_latch", ["acquisition_ordinal_for_this_run"], 2, "original first-request intent"),
            ("first_request_latch", ["run_id"], 1, "original first-request intent"),
            ("first_request_latch", ["job_id"], 1, "original first-request intent"),
            ("first_request_latch", ["run_attempt"], 2, "original first-request intent"),
            ("first_request_latch", ["head"], "0000000000000000000000000000000000000000", "original first-request intent"),
            ("first_request_latch", ["original_log_requests_before"], 1, "first-request one-use restriction"),
            ("first_request_latch", ["original_artifact_requests_before"], 1, "first-request one-use restriction"),
            ("first_request_latch", ["one_request_only"], False, "first-request one-use restriction"),
            ("first_request_latch", ["no_automatic_retry"], False, "first-request one-use restriction"),
            ("first_request_failure", ["intent", "sha256"], "0000000000000000000000000000000000000000000000000000000000000000", "complete exact first-attempt history joins"),
            ("first_request_failure", ["request", "intent", "sha256"], "0000000000000000000000000000000000000000000000000000000000000000", "complete exact first-attempt history joins"),
            ("first_request_failure", ["request", "ordinal"], 2, "complete exact first-attempt history joins"),
            ("first_request_failure", ["request", "no_retry"], False, "complete exact first-attempt history joins"),
            ("first_request_failure", ["request", "request", "repo_full_name"], "other/repository", "complete exact first-attempt history joins"),
            ("first_request_failure", ["request", "request", "job_id"], 1, "complete exact first-attempt history joins"),
            ("first_request_failure", ["terminal_metadata", "sha256"], "0000000000000000000000000000000000000000000000000000000000000000", "complete exact first-attempt history joins"),
            ("first_request_latch", ["terminal_metadata", "sha256"], "0000000000000000000000000000000000000000000000000000000000000000", "complete exact first-attempt history joins"),
        ]
        for i, (label, path, wrong, fragment) in enumerate(semantic_changes):
            value = json.loads(ctx.history[label])
            target_value = value
            for key in path[:-1]:
                target_value = target_value[key]
            target_value[path[-1]] = wrong
            target = base / ("semantic" + str(i))
            altered = history_gate(ctx, target, {label: value})
            rejects(lambda c=altered, p=target: api.validate_frozen(c, p), RuntimeError, fragment)
        require(pins(ctx.history["terminal_metadata"]) == HISTORY_PINS["terminal_metadata"],
                "original history bytes remain pinned after all invented variants")


def test_03_exact_live_original_identity(ctx):
    api = ctx.api
    terminal = json.loads(ctx.history["terminal_metadata"])
    require("head_sha" not in terminal["jobs"][0]
            and "run_attempt" not in terminal["jobs"][0],
            "historical summary is not invented full live metadata")
    run, job = invented_live_original(ctx)
    jobs = {"total_count": 1, "jobs": [job]}
    require(api.validate_original(run, jobs) == job, "exact cancelled original")
    for field, wrong in [("id", 1), ("run_attempt", 2), ("head_sha", "0" * 40),
                         ("head_branch", "other"), ("path", "other"), ("event", "workflow_dispatch"),
                         ("status", "in_progress"), ("conclusion", "success")]:
        altered = copy.deepcopy(run)
        altered[field] = wrong
        rejects(lambda r=altered: api.validate_original(r, jobs))
    for field, wrong in [("id", 1), ("run_id", 1), ("run_attempt", 2),
                         ("head_sha", "0" * 40), ("status", "in_progress"), ("conclusion", "success")]:
        altered = copy.deepcopy(job)
        altered[field] = wrong
        rejects(lambda j=altered: api.validate_original(run, {"total_count": 1, "jobs": [j]}))
    for altered in [{"total_count": 2, "jobs": [job]}, {"total_count": 2, "jobs": [job, job]},
                    {"total_count": 0, "jobs": []}]:
        rejects(lambda j=altered: api.validate_original(run, j))
    for field in ["head_sha", "run_attempt"]:
        missing = copy.deepcopy(job)
        missing.pop(field)
        rejects(lambda j=missing: api.validate_original(run, {"total_count": 1, "jobs": [j]}), KeyError)
    rejects(lambda: api.validate_original(run, {"total_count": 1, "jobs": terminal["jobs"]}), KeyError)
    require(pins(ctx.history["terminal_metadata"]) == HISTORY_PINS["terminal_metadata"],
            "full live mocks never alter the retained job summary")


def test_04_trusted_redirect_and_no_auto_redirect(ctx):
    api = ctx.api
    for url in [FAKE_LOCATION, "https://results-receiver.actions.githubusercontent.com/x",
                "https://example.actions.githubusercontent.com:443/x?token=INVENTED"]:
        result = api.validate_redirect(url)
        require(result["complete_signed_url_sha256"] == hashlib.sha256(url.encode()).hexdigest()
                and result["authorization_forwarded"] is False and result["signed_url_not_retained"] is True,
                "redacted trusted redirect descriptor")
        require(url not in json.dumps(result), "signed URL absent from descriptor")
    invalid = ["http://example.blob.core.windows.net/x", "https://evil.example/x",
               "https://example.blob.core.windows.net.evil.example/x", "https://blob.core.windows.net/x",
               "https://user@example.blob.core.windows.net/x", "https://user:pass@example.blob.core.windows.net/x",
               "https://example.blob.core.windows.net:444/x", "https://example.blob.core.windows.net/x#fragment"]
    for url in invalid:
        rejects(lambda value=url: api.validate_redirect(value))
    require(api.NoRedirect().redirect_request(None, None, 302, "synthetic", {}, FAKE_LOCATION) is None,
            "automatic redirects refused")


def test_05_stream_exact_cap_and_raw_bytes(ctx):
    api = ctx.api
    raw = b"\x00\xff\r\n" + bytes(range(256)) * 257
    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)
        response = Response(raw)
        path = base / "exact.bin"
        total = api.stream_body(response, path, len(raw), 7, now=lambda: 7)
        require(total == len(raw) and path.read_bytes() == raw, "exact cap accepts raw bytes unchanged")
        require(all(1 <= size <= 65536 for size in response.read_sizes), "bounded requested read sizes")
        require(api.pin_file(path, len(raw), 7, now=lambda: 7) == pins(raw), "complete exact byte pins")
        empty = base / "empty.bin"
        require(api.stream_body(Response(), empty, 0, 0, now=lambda: 0) == 0
                and empty.read_bytes() == b"", "empty stream with zero cap")


def test_06_overflow_preserves_bounded_prefix(ctx):
    api = ctx.api
    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)
        for i, raw in enumerate([b"ABCDE", b"\x00\xff\xfe\xfd\xfc"]):
            response = Response(raw)
            path = base / (str(i) + ".bin")
            rejects(lambda: api.stream_body(response, path, 4, 1, now=lambda: 0), RuntimeError, "byte limit")
            require(path.read_bytes() == raw[:4] and path.stat().st_size == 4,
                    "overflow retains exactly permitted prefix")
            require(response.read_sizes == [5], "one-byte overflow detection, no retry")
        response = SimpleNamespace(read=lambda size: "not raw bytes")
        path = base / "wrong-type.bin"
        rejects(lambda: api.stream_body(response, path, 10, 1, now=lambda: 0), RuntimeError, "raw response bytes")
        require(path.read_bytes() == b"", "wrong-type response never encoded or written")


def test_07_stream_deadlines_including_final_eof(ctx):
    api = ctx.api
    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)
        cases = [([2], b"", "wall limit"), ([0, 2], b"", "read deadline"),
                 ([0, 0, 0, 2], b"AB", "read deadline"),
                 ([0, 0, 0, 0, 2], b"AB", "final deadline")]
        for i, (times, retained, fragment) in enumerate(cases):
            path = base / (str(i) + ".bin")
            response = Response(b"AB")
            rejects(lambda p=path, r=response, t=times:
                    api.stream_body(r, p, 2, 1, now=SequenceClock(t)), RuntimeError, fragment)
            require(path.read_bytes() == retained, "deadline retains only previously accepted prefix")
        equality = base / "equality.bin"
        require(api.stream_body(Response(b"AB"), equality, 2, 1, now=SequenceClock([1] * 5)) == 2,
                "exact deadline equality accepted through final EOF")


def test_08_partial_prefix_and_main_failure_retention(ctx):
    api = ctx.api
    prefix = b"INVENTED\x00\xff\r\nPARTIAL"
    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)
        direct = base / "interrupted.bin"
        response = BrokenResponse(prefix, InterruptedError("invented interruption"))
        rejects(lambda: api.stream_body(response, direct, 4096, 1, now=lambda: 0), InterruptedError)
        require(direct.read_bytes() == prefix, "interrupted raw prefix unchanged")

        def fail_download(reader, path, deadline):
            return reader.stream_body(BrokenResponse(prefix, OSError("invented read failure")),
                                      path, 4096, deadline)

        code, result, output, events, _ = mock_main(ctx, base / "main", fail_download)
        require(code == 2 and result["status"] == "RECOVERY_STOPPED_WITH_PRESERVED_EVIDENCE",
                "partial main failure is not success")
        require(result["download_completed"] is False and result["log_acquisition_started"] is True
                and result["current_original_log_request_count"] == 1
                and result["prior_original_log_request_count"] == 1,
                "separate second attempt and retained first unknown")
        require(result["first_acquisition_outcome"] == "UNKNOWN_NO_BYTES_RETURNED"
                and result["failure"]["phase"] == "SECOND_ORIGINAL_LOG_ACQUISITION", "history preserved")
        retained = result["retained_original_log"]
        require(all(retained[k] == pins(prefix)[k] for k in ("bytes", "sha256", "git_blob"))
                and retained["complete"] is False
                and retained["encoding"] == "RAW_BYTES_NOT_DECODED_OR_RECONSTRUCTED", "bounded partial pins")
        require((output / "ORIGINAL_JOB.log").read_bytes() == prefix, "partial file is never removed")
        require([e[0] for e in events] == ["metadata", "metadata", "log_location", "download"],
                "one mocked acquisition, no retry")
        encoded = json.dumps(result)
        require(FAKE_TOKEN not in encoded and FAKE_LOCATION not in encoded, "failure receipt excludes secrets and URL")


def test_09_pin_file_final_deadline_and_regular_file(ctx):
    api = ctx.api
    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)
        path = base / "raw.bin"
        raw = b"\x00\xffPIN\r\n"
        path.write_bytes(raw)
        require(api.pin_file(path, len(raw), 1, now=SequenceClock([1, 1, 1])) == pins(raw),
                "complete raw pin at exact deadline")
        rejects(lambda: api.pin_file(path, len(raw) - 1, 1, now=lambda: 0), RuntimeError, "file bound")
        rejects(lambda: api.pin_file(path, len(raw), 1, now=SequenceClock([0, 0, 2])),
                RuntimeError, "final deadline")
        rejects(lambda: api.pin_file(path, len(raw), 1, now=SequenceClock([2])), RuntimeError, "hash wall")
        alias = base / "alias.bin"
        alias.symlink_to(path)
        rejects(lambda: api.pin_file(alias, len(raw), 1, now=lambda: 0), RuntimeError, "regular file")
        rejects(lambda: api.pin_file(base, len(raw), 1, now=lambda: 0), RuntimeError, "regular file")
        require(path.read_bytes() == raw, "pin failure preserves original bytes")


def test_10_exclusive_output_stream_and_acquisition_latch(ctx):
    api = ctx.api
    with tempfile.TemporaryDirectory() as temporary:
        base = Path(temporary)
        path = base / "existing.bin"
        old = b"EXISTING\x00\xff"
        path.write_bytes(old)
        response = Response(b"NEW")
        rejects(lambda: api.stream_body(response, path, 20, 1, now=lambda: 0), FileExistsError)
        require(path.read_bytes() == old and response.read_sizes == [], "existing stream never read or overwritten")
        runner = base / "existing-runner"
        output = runner / "p196-native47-log-recovery2-evidence"
        output.mkdir(parents=True)
        (output / "sentinel").write_bytes(old)
        with mock.patch.dict(os.environ, {"RUNNER_TEMP": str(runner), "GITHUB_WORKSPACE": str(base)}, clear=True):
            rejects(api.main, RuntimeError, "existing reader output")
        require((output / "sentinel").read_bytes() == old, "existing execution refused before acquisition")
        code, result, output, events, latch = mock_main(ctx, base / "latch", forbidden, inject_latch=True)
        require(code == 2 and result["failure"]["type"] == "FileExistsError"
                and result["log_acquisition_started"] is False
                and result["current_original_log_request_count"] == 0, "exclusive latch failure precedes log call")
        require((output / "ACQUISITION.STARTED.json").read_bytes() == latch, "original latch unchanged")
        require([e[0] for e in events] == ["metadata", "metadata"]
                and not (output / "ORIGINAL_JOB.log").exists(), "no download after duplicate latch")


def test_11_real_activation_inverse_with_mocked_git(ctx):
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
                require(directory == root and tuple(arguments) in current, "only exact mocked Git read")
                calls.append(tuple(arguments))
                return current[tuple(arguments)]

            with mock.patch.dict(os.environ, environment or env, clear=True), \
                    mock.patch.object(api, "git_read", side_effect=fake_git):
                value = api.validate_activation(raw, cfg, root)
            return value, calls

        result, calls = run()
        require(result == {"head": head, "sole_parent": parent, "source_stage": stage,
                           "source_stage_tree": tree, "ready_only_inverse": True}
                and len(calls) == 7, "full actual activation API succeeds with exact inverse")
        for variable, wrong in [("GITHUB_EVENT_NAME", "workflow_dispatch"), ("GITHUB_RUN_ATTEMPT", "2"),
                                ("GITHUB_REF", "refs/heads/other"), ("P196_INPUTS_SHA256", "0" * 64)]:
            altered = dict(env, **{variable: wrong})
            rejects(lambda e=altered: run(environment=e))
        mutations = [
            {("rev-list", "--parents", "-n", "1", head): (head + " " + parent + " " + stage).encode()},
            {("rev-parse", stage + "^{tree}"): b"0" * 40},
            {("show", parent + ":" + config_path): before + b" "},
            {("show", parent + ":" + api.WORKFLOW): old_workflow + b"# extra edit\n"},
            {("diff", "--name-status", parent, head): answers[("diff", "--name-status", parent, head)] + b"A\textra.txt\n"},
        ]
        for mutation in mutations:
            rejects(lambda m=mutation: run(overrides=m))


def test_12_mocked_api_redirect_download_and_no_token_forwarding(ctx):
    api = ctx.api
    raw = b"INVENTED FULL LOG\r\n\x00\xff\x80"
    with tempfile.TemporaryDirectory() as temporary:
        output = Path(temporary)
        calls = []
        api.HTTP_READS.clear()
        metadata = json_bytes({"synthetic": True})
        response = Response(raw, headers={"Content-Length": str(len(raw))})

        class Opener:
            def open(self, request, timeout):
                calls.append((request, timeout))
                if len(calls) == 1:
                    return Response(metadata)
                if len(calls) == 2:
                    raise urllib.error.HTTPError(request.full_url, 302, "invented redirect",
                                                 {"Location": FAKE_LOCATION}, io.BytesIO())
                require(len(calls) == 3, "no retry or extra endpoint")
                return response

        with mock.patch.object(api.urllib.request, "build_opener", return_value=Opener()):
            client = api.API(FAKE_TOKEN, output)
        path = "/repos/" + api.REPOSITORY + "/actions/runs/" + str(api.ORIGINAL["run_id"])
        received, value = client.get_json(path, "SYNTHETIC_METADATA")
        require(received == metadata and value == {"synthetic": True}, "exact mocked metadata response")
        location = client.log_location()
        require(location == FAKE_LOCATION, "expected validated storage location")
        target = output / "invented.bin"
        require(client.download(location, target, api.time.monotonic() + 60) == len(raw)
                and target.read_bytes() == raw and response.closed, "complete mocked raw download")
        require(len(calls) == 3 and all(timeout == api.LIMITS["http_timeout_seconds"] for _, timeout in calls),
                "three exact mocked HTTP calls without retries")
        first_headers = {k.lower(): v for k, v in calls[0][0].header_items()}
        log_headers = {k.lower(): v for k, v in calls[1][0].header_items()}
        storage_headers = {k.lower(): v for k, v in calls[2][0].header_items()}
        require(first_headers["authorization"] == "Bearer " + FAKE_TOKEN
                and log_headers["authorization"] == "Bearer " + FAKE_TOKEN,
                "invented token only on confined API requests")
        require("authorization" not in storage_headers and "cookie" not in storage_headers
                and storage_headers["accept-encoding"] == "identity", "no token forwarded to storage")
        require(calls[1][0].full_url == "https://api.github.com/repos/" + api.REPOSITORY +
                "/actions/jobs/" + str(api.ORIGINAL["job_id"]) + "/logs"
                and calls[2][0].full_url == FAKE_LOCATION, "exact redirect/download path")
        descriptor = api.strict_json((output / "SIGNED_REDIRECT_DESCRIPTOR.json").read_bytes())
        require(descriptor["authorization_forwarded"] is False
                and descriptor["complete_signed_url_sha256"] == hashlib.sha256(FAKE_LOCATION.encode()).hexdigest(),
                "signed URL is hashed only")
        records = api.strict_json((output / "HTTP_READS.json").read_bytes())
        require(len(records) == 3 and all(r["retry_count"] == 0 for r in records)
                and records[-1]["status"] == "COMPLETE" and records[-1]["received_bytes"] == len(raw),
                "complete three-call audit")
        require(FAKE_TOKEN not in json.dumps(records) and FAKE_LOCATION not in json.dumps(records),
                "no credential or signed URL in retained audit")
        rejects(lambda: client.request("/repos/other/repository/actions/runs/1", "BAD"), RuntimeError, "confined")
        require(len(calls) == 3, "rejected API route makes no request")
        with mock.patch.object(client, "request", return_value=Response(b"x" * (api.LIMITS["metadata_bytes"] + 1))):
            rejects(lambda: client.get_json(path, "OVERSIZE"), RuntimeError, "metadata byte limit")
        with mock.patch.object(client, "request", return_value=Response(status=200)):
            rejects(client.log_location, RuntimeError, "expected redirect")


TESTS = (
    test_01_strict_json_and_complete_pins,
    test_02_fixed_config_and_three_histories,
    test_03_exact_live_original_identity,
    test_04_trusted_redirect_and_no_auto_redirect,
    test_05_stream_exact_cap_and_raw_bytes,
    test_06_overflow_preserves_bounded_prefix,
    test_07_stream_deadlines_including_final_eof,
    test_08_partial_prefix_and_main_failure_retention,
    test_09_pin_file_final_deadline_and_regular_file,
    test_10_exclusive_output_stream_and_acquisition_latch,
    test_11_real_activation_inverse_with_mocked_git,
    test_12_mocked_api_redirect_download_and_no_token_forwarding,
)


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--report", required=True, type=Path)
    parser.add_argument("--reader", type=Path, default=Path(__file__).with_name("reader.py"))
    options = parser.parse_args()
    require(len(TESTS) == REQUIRED_TESTS == 12 and len({t.__name__ for t in TESTS}) == 12,
            "exact twelve distinct required cases")
    outcomes = []
    with deny_external_io():
        ctx = load_context(options.reader)
        for test in TESTS:
            ctx.api.HTTP_READS.clear()
            try:
                test(ctx)
            except BaseException as error:
                outcomes.append({"name": test.__name__, "passed": False, "error_type": type(error).__name__})
            else:
                outcomes.append({"name": test.__name__, "passed": True})
    passed = sum(row["passed"] for row in outcomes)
    report = {"schema": "p196-native47-recovery2-synthetic12-result-v1",
              "status": "PASS" if passed == 12 else "FAIL", "required": 12,
              "executed": len(outcomes), "passed": passed, "failed": len(outcomes) - passed,
              "reader": READER_PIN, "history_pins": HISTORY_PINS, "cases": outcomes,
              "real_network_requests": 0, "real_subprocess_invocations": 0,
              "original_log_or_payload_access": 0, "Lean_invocations": 0,
              "scope": "Only synthetic streams and mocked reader/Git/HTTP behavior."}
    options.report.parent.mkdir(parents=True, exist_ok=True)
    with options.report.open("xb") as handle:
        handle.write(json_bytes(report))
    print(json.dumps({"status": report["status"], "required": 12, "executed": len(outcomes), "passed": passed}))
    return 0 if passed == 12 and len(outcomes) == 12 else 1


if __name__ == "__main__":
    sys.exit(main())
