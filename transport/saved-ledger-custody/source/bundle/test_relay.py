"""Twenty-six owned, network-free cases for the fixed integration failure DATA recovery."""
import argparse
import base64
import copy
from contextlib import contextmanager
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import struct
import sys
import tempfile
import unittest
from unittest import mock
import urllib.error
import zipfile

M = None
BASE = None
TOKEN = "owned-synthetic-job-token-123456789"

class Response:
    def __init__(self, code, raw=b"", headers=None):
        self.code = code
        self.headers = dict(headers or {})
        self.headers.setdefault("Content-Length", str(len(raw)))
        self.stream = io.BytesIO(raw)
        self.closed = False

    def read(self, n):
        return self.stream.read(n)

    def close(self):
        self.closed = True


def selected():
    value = copy.deepcopy(BASE)
    value["main_before"] = {"commit": "a" * 40, "tree": "b" * 40}
    value["source_review"] = M.identity(b"owned synthetic review\n")
    return value


def event_and_env():
    env = {
        "GITHUB_REPOSITORY": M.REPOSITORY, "GITHUB_REPOSITORY_ID": str(M.REPOSITORY_ID),
        "GITHUB_ACTOR_ID": str(M.ACTOR_ID), "GITHUB_RUN_ATTEMPT": "1",
        "GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/main",
        "GITHUB_SHA": "c" * 40, "GITHUB_WORKFLOW_SHA": "c" * 40,
        "GITHUB_RUN_ID": "999999", "GITHUB_WORKFLOW_REF":
            M.REPOSITORY + "/" + M.WORKFLOW_PATH + "@refs/heads/main",
    }
    event = {"created": False, "deleted": False, "forced": False, "ref": "refs/heads/main",
             "before": "a" * 40, "after": "c" * 40,
             "repository": {"id": M.REPOSITORY_ID, "full_name": M.REPOSITORY},
             "sender": {"id": M.ACTOR_ID}}
    return event, env



def run_metadata():
    return {"id": M.TARGET["run_id"], "run_attempt": 1, "head_sha": M.TARGET["head"],
            "head_branch": "main", "event": "push", "status": "completed", "conclusion": "failure",
            "path": M.TARGET["workflow_path"], "repository": {"id": M.REPOSITORY_ID},
            "head_repository": {"id": M.REPOSITORY_ID}}


def artifact_metadata():
    return {"id": M.TARGET["artifact_id"], "name": M.TARGET["artifact_name"],
            "size_in_bytes": M.TARGET["archive"]["bytes"], "expired": False,
            "digest": "sha256:" + M.TARGET["archive"]["sha256"],
            "url": M.ARTIFACT_URL, "archive_download_url": M.ZIP_URL,
            "workflow_run": {"id": M.TARGET["run_id"], "head_sha": M.TARGET["head"],
                             "head_branch": "main", "repository_id": M.REPOSITORY_ID,
                             "head_repository_id": M.REPOSITORY_ID}}


class Clock:
    def __init__(self):
        self.now = 0.0
    def __call__(self):
        return self.now
    def sleep(self, value):
        self.now += value


class Network:
    location = "https://owned.blob.core.windows.net/owned?sig=synthetic-only"

    def __init__(self, raw):
        self.raw, self.calls, self.posted, self.responses = raw, [], [], []
        self.run, self.artifact = None, None
        self.fail_post, self.unknown_post = None, None
        self.delivery_code = 200
        self.delivery_headers = {}
        self.run_status = 200

    def open(self, request, timeout):
        method, url = request.get_method(), request.full_url
        headers = dict(request.header_items())
        self.calls.append((method, url, headers, timeout))
        if method == "GET" and url == M.RUN_URL:
            response = Response(self.run_status, M.encode(self.run or run_metadata()))
        elif method == "GET" and url == M.ARTIFACT_URL:
            response = Response(200, M.encode(self.artifact or artifact_metadata()))
        elif method == "GET" and url == M.ZIP_URL:
            response = Response(302, b"", {"Location": self.location})
        elif method == "GET" and url == self.location:
            assert not any(k.lower() == "authorization" for k in headers)
            response = Response(self.delivery_code, self.raw, self.delivery_headers)
        elif method == "POST" and url == M.BLOB_URL:
            assert any(k.lower() == "authorization" for k in headers)
            value = M.parse(request.data)
            raw = (base64.b64decode(value["content"], validate=True)
                   if value["encoding"] == "base64" else value["content"].encode("utf-8"))
            self.posted.append(raw)
            if len(self.posted) == self.unknown_post:
                raise urllib.error.URLError("owned synthetic response lost")
            if len(self.posted) == self.fail_post:
                response = Response(403, b'{"message":"owned denied"}')
            else:
                response = Response(201, M.encode({"sha": M.identity(raw)["git_blob"]}))
        else:
            raise AssertionError("Forbidden fake endpoint " + method + " " + url)
        self.responses.append(response)
        return response


def fixture_files(optional=False):
    names = set(M.DIAGNOSTICS) | set(M.EXPECTED_MEMBERS) | set(M.INTEGRATION_OUTPUTS)
    if optional:
        names.update(M.OPTIONAL_DIAGNOSTICS)
    files = {name: ("owned " + name + "\n").encode("ascii") for name in names}
    files[M.LEDGER_MEMBER] = b'{"owned":"ledger","sequence":[1,2,3]}\n'
    return snapshot_fixture(integration_fixture(files))


def integration_fixture(files):
    prefix = "p196-ledger-integration-evidence/integration/"
    for name in M.INTEGRATION_OUTPUTS:
        files.setdefault(name, ("owned integration " + name + "\n").encode("ascii"))
    files[prefix + "fixed14d.manifest.json"] = files[M.LEDGER_MEMBER]
    files[prefix + "candidate-plan.json"] = M.encode({
        "base_commit": M.INTEGRATION_TARGET["commit"], "base_tree": M.INTEGRATION_TARGET["tree"],
        "ordered_parents": [M.INTEGRATION_TARGET["commit"]], "actual_commit": None,
        "actual_tree_created": False, "tree": "d" * 40})
    preceding = {name[len(prefix):]: M.identity(files[name]) for name in M.INTEGRATION_OUTPUTS
                 if name not in (prefix + "terminal.json", prefix + "integration-report.json")}
    files[prefix + "integration-report.json"] = M.encode({
        "schema": "p196.post14d.integration-report.v1", "status": "EXACT_INTEGRATED_SOURCE_EXPORT_ONLY",
        "output_identities_before_report": preceding,
        "before": preceding["fixed14d.manifest.json"], "after": preceding["integrated.manifest.json"],
        "candidate_plan": preceding["candidate-plan.json"], "whole_manifest_inverse": True,
        "historical_approval_records": 227, "repository_mutated": False, "git_objects_created": False,
        "refs_changed": False, "native_commands": 0, "actual_candidate": None})
    files[prefix + "terminal.json"] = M.encode({
        "schema": "p196.post14d.terminal.v1", "status": "SUCCESS", "actual_export_authenticated": True,
        "native_commands": 0, "refs_changed": False,
        "outputs": {name[len(prefix):]: M.identity(files[name]) for name in M.INTEGRATION_OUTPUTS
                    if name != prefix + "terminal.json"}})
    for suite, selected in M.INTEGRATION_CASES.items():
        files["p196-ledger-integration-evidence/" + suite + "-cases.json"] = M.encode({
            "schema": "p196.post14d.runtime-integration.v1.owned-cases", "suite": suite,
            "count": selected["count"], "methods": ["owned." + suite + "." + name for name in selected["methods"]],
            "complete": True, "successful": True, "failures": 0, "errors": 0, "skips": 0,
            "native_commands": 0})
    return files


def snapshot_fixture(files):
    selected = [{"path": name, "identity": M.identity(raw)} for name, raw in sorted(files.items())
                if name not in ("publication/admission.json", "publication/diagnostic.json")]
    total = sum(row["identity"]["bytes"] for row in selected)
    admission = {
        "schema": "p196.post14d.upload-admission.complete.v1",
        "status": "BOUNDED_COMPLETE_SELECTED_SET", "self_excluded": "publication/admission.json",
        "uploaded_root": "p196-ledger-integration-upload",
        "selection": {"files": selected, "file_count": len(selected), "total_bytes": total,
                      "complete_existing_selected_set": True},
        "snapshot": {"file_count": len(selected), "total_bytes": total,
                     "every_complete_identity_verified": True, "original_payloads_modified": False}}
    files["publication/admission.json"] = M.encode(admission)
    files["publication/diagnostic.json"] = M.encode({
        "schema": "p196.post14d.upload-admission.v1", "status": "ADMITTED",
        "complete_artifact_admitted": True, "payloads_modified": False, "failure": None,
        "selected_inventory": M.identity(files["publication/admission.json"]),
        "owned_cases": {"count": 6, "actual": True, "passed": M.GUARD_CASES}})
    return files


def make_zip(files):
    out = io.BytesIO()
    with zipfile.ZipFile(out, "w", compression=zipfile.ZIP_STORED) as z:
        for name, raw in files.items():
            z.writestr(name, raw)
    return out.getvalue()


@contextmanager
def owned(files=None, raw=None, raw_chunk_bytes=512):
    files = fixture_files() if files is None else files
    raw = make_zip(files) if raw is None else raw
    target = copy.deepcopy(M.TARGET)
    target["archive"] = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
    pins = {name: M.identity(files[name]) for name in M.EXPECTED_MEMBERS if name in files}
    with tempfile.TemporaryDirectory() as tmp, \
         mock.patch.object(M, "TARGET", target), \
         mock.patch.object(M, "EXPECTED_MEMBERS", pins), \
         mock.patch.object(M, "EXPECTED_FILE_COUNT", len(files)), \
         mock.patch.dict(M.LIMITS, {"raw_chunk_bytes": raw_chunk_bytes,
                                   "post_spacing_milliseconds": 0}):
        yield Path(tmp), raw, files


class RecoveryTests(unittest.TestCase):
    def relay(self, root, raw, network=None, clock=None):
        clock = clock or Clock()
        return M.Relay(TOKEN, {"owned": True}, root,
                       opener=network or Network(raw), clock=clock, sleeper=clock.sleep)

    def test_01_complete_streamed_pipeline_and_lossless_carriers(self):
        with owned() as (root, raw, files):
            net = Network(raw); relay = self.relay(root, raw, net); relay.execute()
            self.assertTrue(relay.complete)
            self.assertEqual((root / "original.zip").read_bytes(), raw)
            self.assertEqual(relay.archive_identity, M.identity(raw))
            self.assertEqual(relay.ledger_identity, M.identity(files[M.LEDGER_MEMBER]))
            self.assertTrue(relay.inventory_complete)
            self.assertEqual(len(relay.inventory), len(files))
            self.assertTrue(all(x["complete_CRC_checked"] for x in relay.inventory))
            self.assertTrue(all(x["acknowledged"] for x in relay.publications))
            self.assertEqual(relay.counts["archive_gets"], 1)
            self.assertEqual(relay.counts["signed_delivery_gets"], 1)
            self.assertEqual(relay.receipt()["source_run_conclusion"], "failure")
            self.assertIsNone(relay.manifest()["candidate"])

    def test_02_fixed_targets_endpoints_and_delivery_hosts(self):
        value = selected()
        M.validate_selection(value)
        for field in ("artifact_id", "run_id", "head"):
            wrong = copy.deepcopy(value)
            wrong["target"][field] = "wrong"
            with self.assertRaises(M.Stop):
                M.validate_selection(wrong)
        for url in ("http://owned.blob.core.windows.net/a", "https://api.github.com/a",
                    "https://owned.blob.core.windows.net.attacker.invalid/a",
                    "https://user:pass@owned.blob.core.windows.net/a",
                    "https://owned.blob.core.windows.net:8443/a",
                    "https://owned.blob.core.windows.net/a#fragment"):
            with self.assertRaises((M.Stop, ValueError)):
                M.delivery_url(url)
        self.assertEqual(M.delivery_url(Network.location), Network.location)
        tmp = tempfile.TemporaryDirectory(); self.addCleanup(tmp.cleanup)
        relay = M.Relay(TOKEN, {}, tmp.name, opener=Network(b""), clock=lambda: 0)
        for method, url, category in (("PATCH", M.BLOB_URL, "blob_posts"),
                                     ("POST", M.API + "/git/refs", "blob_posts"),
                                     ("GET", M.ZIP_URL, "metadata_gets"),
                                     ("GET", M.API + "/actions/jobs/1/logs", "metadata_gets")):
            with self.assertRaises(M.Stop):
                relay.once(method, url, category, b"{}" if method != "GET" else None)
        self.assertEqual(relay.counts["requests"], 0)


    def test_03_metadata_failures_precede_original_request(self):
        for which in ("run", "artifact"):
            with owned() as (root, raw, _):
                net = Network(raw)
                if which == "run":
                    net.run = dict(run_metadata(), conclusion="success")
                else:
                    net.artifact = dict(artifact_metadata(), expired=True)
                relay = self.relay(root, raw, net)
                with self.assertRaises(M.Stop):
                    relay.execute()
                self.assertEqual(relay.counts["archive_gets"], 0)
                self.assertEqual(relay.counts["blob_posts"], 0)

    def test_04_exact_push_context_and_missing_bindings(self):
        value = selected()
        event, env = event_and_env()
        self.assertEqual(M.event_binding(value, event, env)["run_id"], 999999)
        for field, wrong in (("created", True), ("forced", True), ("deleted", True),
                             ("before", "0" * 40), ("after", "a" * 40)):
            bad = dict(event, **{field: wrong})
            with self.assertRaises(M.Stop):
                M.event_binding(value, bad, env)
        for field, wrong in (("GITHUB_RUN_ATTEMPT", "2"), ("GITHUB_REF", "refs/heads/other"),
                             ("GITHUB_ACTOR_ID", "1"), ("GITHUB_REPOSITORY_ID", "1"),
                             ("GITHUB_WORKFLOW_SHA", "d" * 40)):
            with self.assertRaises(M.Stop):
                M.event_binding(value, event, dict(env, **{field: wrong}))
        for field in ("source_review", "main_before"):
            bad = copy.deepcopy(value)
            bad[field] = None
            with self.assertRaises(M.Stop):
                M.event_binding(bad, event, env)


    def test_05_critical_complete_reports_precede_bulk_carriers(self):
        with owned() as (root, raw, files):
            net = Network(raw); relay = self.relay(root, raw, net); relay.execute()
            self.assertEqual(net.posted[:len(M.DIAGNOSTICS)], [files[n] for n in M.DIAGNOSTICS])
            self.assertEqual(relay.publications[0]["role"], "p196-ledger-integration-evidence/phases/25-isolated-baseline.stderr")
            first_chunk = next(i for i, row in enumerate(relay.publications) if "/chunk-" in row["role"])
            self.assertGreater(first_chunk, len(M.DIAGNOSTICS))
            self.assertEqual(M.parse(net.posted[len(M.DIAGNOSTICS)])["complete"], True)

    def test_06_wrong_original_identity_never_publishes(self):
        with owned() as (root, raw, _):
            net = Network(raw[:-1] + bytes([raw[-1] ^ 1]))
            relay = self.relay(root, raw, net)
            with self.assertRaisesRegex(M.Stop, "WHOLE_ARCHIVE_IDENTITY"):
                relay.execute()
            self.assertEqual(relay.counts["blob_posts"], 0)
            self.assertTrue((root / "original.zip").exists())

    def test_07_delivery_rejection_never_follows_or_retries(self):
        with owned() as (root, raw, _):
            net = Network(raw); net.delivery_code = 302
            relay = self.relay(root, raw, net)
            with self.assertRaises(M.Stop):
                relay.execute()
            self.assertEqual(relay.counts["archive_gets"], 1)
            self.assertEqual(relay.counts["signed_delivery_gets"], 1)
            self.assertEqual(relay.counts["blob_posts"], 0)

    def test_08_unknown_POST_outcome_is_consumed_once(self):
        with owned() as (root, raw, _):
            net = Network(raw); net.unknown_post = 1
            relay = self.relay(root, raw, net)
            with self.assertRaises(urllib.error.URLError):
                relay.execute()
            self.assertEqual(relay.counts["blob_posts"], 1)
            self.assertEqual(relay.publications[-1]["outcome"], "REQUEST_OUTCOME_UNKNOWN")
            self.assertFalse(relay.publications[-1]["acknowledged"])
            self.assertFalse(relay.complete)

    def test_09_deadline_and_request_limits_precede_extra_call(self):
        with owned() as (root, raw, _):
            clock = Clock(); net = Network(raw); relay = self.relay(root, raw, net, clock)
            clock.now = M.LIMITS["wall_seconds"] + 1
            with self.assertRaisesRegex(M.Stop, "WALL_DEADLINE"):
                relay.once("GET", M.RUN_URL, "metadata_gets")
            self.assertEqual(net.calls, [])
            clock.now = 0
            relay.counts["requests"] = M.LIMITS["requests"]
            with self.assertRaisesRegex(M.Stop, "REQUEST_COUNT"):
                relay.once("GET", M.RUN_URL, "metadata_gets")
            self.assertEqual(net.calls, [])

    def test_10_response_failure_bytes_are_retained_without_secret(self):
        with owned() as (root, raw, _):
            net = Network(raw); net.run_status = 403
            relay = self.relay(root, raw, net)
            with self.assertRaisesRegex(M.Stop, "HTTP_STATUS_REJECTED"):
                relay.execute()
            self.assertEqual(relay.counts["archive_gets"], 0)
            row = relay.http[0]
            self.assertEqual(row["status"], 403)
            self.assertTrue(row["rejected_body_complete"])
            self.assertEqual(M.identity((root / row["rejected_body_file"]).read_bytes()),
                             row["rejected_body_identity"])
            self.assertNotIn(TOKEN, M.encode(relay.receipt()).decode("ascii"))
            with self.assertRaises(M.Stop):
                M.parse(b'{"a":1,"a":2}')
            with self.assertRaises(M.Stop):
                M.parse(b'{"a":NaN}')

    def test_11_exact_large_size_and_request_budget_fit(self):
        self.assertEqual(M.TARGET["archive"]["bytes"], 202928195)
        self.assertEqual(M.TARGET["artifact_id"], 18266275085)
        self.assertEqual(M.LIMITS["archive_gets"], 1)
        self.assertEqual(M.LIMITS["signed_delivery_gets"], 1)
        self.assertEqual(M.LIMITS["raw_chunk_bytes"], 524288)
        self.assertEqual(M.LIMITS["archive_gzip_bytes"], 220200960)
        self.assertEqual(M.LIMITS["archive_gzip_bytes"] // M.LIMITS["raw_chunk_bytes"], 420)
        self.assertLessEqual(420 + len(M.REPORTS) + 4, M.LIMITS["blob_posts"])
        self.assertEqual(M.LIMITS["requests"], M.LIMITS["blob_posts"] + 4)
        # Planning bound for default zlib parameters, with the fixed gzip wrapper.
        default_gzip_bound = M.TARGET["archive"]["bytes"] + 5 * ((M.TARGET["archive"]["bytes"] + 16383) // 16384) + 18
        self.assertEqual(default_gzip_bound, 202990143)
        self.assertLess(default_gzip_bound, M.LIMITS["archive_gzip_bytes"])
        bulk = M.LIMITS["blob_posts"] - len(M.REPORTS) - 4
        sent = (bulk * (M.LIMITS["encoded_chunk_bytes"] + 8192)
                + 4 * ((M.LIMITS["report_total_bytes"] + 2) // 3) + len(M.REPORTS) * 64
                + 4 * (4 * ((M.LIMITS["manifest_bytes"] + 2) // 3) + 64))
        self.assertLessEqual(sent, M.LIMITS["sent_bytes"])
        disk = (M.TARGET["archive"]["bytes"] + M.LIMITS["archive_gzip_bytes"]
                + M.EXPECTED_MEMBERS[M.LEDGER_MEMBER]["bytes"] + M.LIMITS["ledger_gzip_bytes"]
                + M.LIMITS["report_total_bytes"] + 16 * M.LIMITS["manifest_bytes"])
        self.assertLessEqual(disk, M.LIMITS["disk_bytes"])
        self.assertEqual((M.LIMITS["cpu_seconds"], M.LIMITS["wall_seconds"]), (900, 1800))
        fit = M.base64_request_fit(M.EXPECTED_MEMBERS[M.LEDGER_MEMBER]["bytes"])
        self.assertEqual(fit["UTF8_JSON_request_bytes"], 106563703)
        self.assertFalse(fit["fits"])

    def test_12_ZIP_roots_traversal_duplicates_and_special_types_reject(self):
        for name in ("../escape", "/absolute", "other-root/member", "p196-ledger-integration-evidence/../x"):
            info = zipfile.ZipInfo(name); info.CRC = 0
            with self.assertRaises(M.Stop):
                M.member_scope(info)
        info = zipfile.ZipInfo("p196-ledger-integration-evidence/link"); info.CRC = 0
        info.external_attr = (0o120777 << 16)
        with self.assertRaisesRegex(M.Stop, "ZIP_MEMBER_TYPE"):
            M.member_scope(info)
        with owned() as (root, raw, _):
            duplicate = io.BytesIO()
            with zipfile.ZipFile(duplicate, "w") as z:
                z.writestr("p196-ledger-integration-evidence/same", b"a")
                z.writestr("p196-ledger-integration-evidence/same", b"b")
            bad = duplicate.getvalue()
            with mock.patch.dict(M.TARGET, {"archive": {"bytes": len(bad), "sha256": hashlib.sha256(bad).hexdigest()}}):
                relay = self.relay(root, bad)
                with self.assertRaisesRegex(M.Stop, "ZIP_DUPLICATE_MEMBER"):
                    relay.execute()
                self.assertEqual(relay.counts["blob_posts"], 0)

    def test_13_complete_CRC_failure_cannot_become_report_acceptance(self):
        files = fixture_files(); raw = bytearray(make_zip(files))
        with zipfile.ZipFile(io.BytesIO(raw)) as z:
            info = z.infolist()[0]
            offset = info.header_offset + 30 + len(info.filename.encode()) + len(info.extra)
        raw[offset] ^= 1
        with owned(files, bytes(raw)) as (root, bad, _):
            relay = self.relay(root, bad)
            with self.assertRaises(zipfile.BadZipFile):
                relay.execute()
            self.assertFalse(relay.inventory_complete)
            self.assertEqual(relay.counts["blob_posts"], 0)

    def test_14_missing_required_member_is_explicit(self):
        files = fixture_files(); files.pop("p196-ledger-integration-wire/bootstrap.json")
        with owned(files) as (root, raw, _):
            relay = self.relay(root, raw)
            with self.assertRaisesRegex(M.Stop, "EXACT_REQUIRED_MEMBER_DOMAIN"):
                relay.execute()
            self.assertEqual(relay.counts["blob_posts"], 0)
        for missing in ("integrated.manifest.json", "source-pairs.jsonl"):
            files = fixture_files()
            files.pop("p196-ledger-integration-evidence/integration/" + missing)
            with owned(files) as (root, raw, _):
                relay = self.relay(root, raw)
                with self.assertRaisesRegex(M.Stop, "EXACT_REQUIRED_MEMBER_DOMAIN"):
                    relay.execute()
                self.assertEqual(relay.counts["blob_posts"], 0)
        for change in ("terminal", "report", "cases"):
            files = fixture_files()
            prefix = "p196-ledger-integration-evidence/integration/"
            if change == "terminal":
                value = M.parse(files[prefix + "terminal.json"])
                value["outputs"]["integrated.manifest.json"]["sha256"] = "0" * 64
                files[prefix + "terminal.json"] = M.encode(value)
                code = "COMPLETE_INTEGRATION_OUTPUT_IDENTITIES"
            elif change == "report":
                report = M.parse(files[prefix + "integration-report.json"])
                report["output_identities_before_report"]["source-pairs.jsonl"]["sha256"] = "0" * 64
                files[prefix + "integration-report.json"] = M.encode(report)
                value = M.parse(files[prefix + "terminal.json"])
                value["outputs"]["integration-report.json"] = M.identity(files[prefix + "integration-report.json"])
                files[prefix + "terminal.json"] = M.encode(value)
                code = "INTEGRATION_REPORT_OUTPUT_IDENTITIES"
            else:
                name = "p196-ledger-integration-evidence/post14d-cases.json"
                value = M.parse(files[name]); value["count"] -= 1
                files[name] = M.encode(value)
                code = "ORIGINAL_INTEGRATION_OWNED_CASES"
            snapshot_fixture(files)
            with owned(files) as (root, raw, _):
                net = Network(raw); relay = self.relay(root, raw, net)
                with self.assertRaisesRegex(M.Stop, code):
                    relay.execute()
                self.assertEqual(net.posted, [])
                self.assertEqual((root / "original.zip").read_bytes(), raw)

    def test_15_known_member_pin_mismatch_rejects(self):
        with owned() as (root, raw, _):
            bad = copy.deepcopy(M.EXPECTED_MEMBERS)
            bad[M.LEDGER_MEMBER]["sha256"] = "0" * 64
            with mock.patch.object(M, "EXPECTED_MEMBERS", bad):
                relay = self.relay(root, raw)
                with self.assertRaisesRegex(M.Stop, "EXACT_KNOWN_MEMBER_IDENTITY"):
                    relay.execute()
            self.assertEqual(relay.counts["blob_posts"], 0)

    def test_16_secret_crossing_stream_boundary_is_rejected(self):
        scan = M.SecretScan(TOKEN)
        token = TOKEN.encode()
        scan.update(b"prefix" + token[:10])
        with self.assertRaisesRegex(M.Stop, "PRIVATE_BYTES_REJECTED"):
            scan.update(token[10:] + b"suffix")
        files = fixture_files(); files["p196-ledger-integration-evidence/private.bin"] = TOKEN.encode()
        with owned(files) as (root, raw, _):
            relay = self.relay(root, raw)
            with self.assertRaisesRegex(M.Stop, "PRIVATE_BYTES_REJECTED"):
                relay.execute()
            self.assertEqual(relay.counts["blob_posts"], 0)

    def test_17_compressed_caps_and_lossless_gzip_inverse(self):
        with tempfile.TemporaryDirectory() as tmp:
            source, dest = Path(tmp) / "source", Path(tmp) / "out.gz"
            source.write_bytes(bytes(range(256)) * 20)
            expected = M.identity(source.read_bytes())
            with self.assertRaisesRegex(M.Stop, "COMPRESSED_OUTPUT_LIMIT"):
                M.gzip_file(source, dest, expected, 8, lambda: None)
            self.assertTrue(source.exists())
            dest2 = Path(tmp) / "good.gz"
            rep = M.gzip_file(source, dest2, expected, 65536, lambda: None)
            self.assertTrue(rep["complete_roundtrip_verified"])
            self.assertEqual(rep["original_identity"], expected)
            self.assertEqual(M.gzip.open(dest2, "rb").read(), source.read_bytes())

    def test_18_chunk_coordinate_and_all_identity_closure(self):
        with owned() as (root, raw, _):
            relay = self.relay(root, raw); relay.execute()
            for kind, filename, rep in relay.carriers:
                entries = list(M.iter_chunks(root / filename, kind, rep, relay.remaining))
                pieces = []
                for index, (body, row) in enumerate(entries):
                    value = M.parse(body)
                    part = base64.b64decode(value["content"], validate=True)
                    self.assertEqual(value["index"], index)
                    self.assertEqual(value["offset"], sum(map(len, pieces)))
                    self.assertEqual(value["raw_identity"], M.identity(part))
                    self.assertEqual(row["text_identity"], M.identity(body))
                    self.assertEqual(value["original_identity"], rep["original_identity"])
                    pieces.append(part)
                self.assertEqual(M.identity(b"".join(pieces)), rep["compressed_identity"])
                self.assertEqual(b"".join(pieces), (root / filename).read_bytes())

    def test_19_optional_ledger_carrier_never_consumes_archive_budget(self):
        with owned() as (root, raw, _):
            relay = self.relay(root, raw)
            relay.metadata_get(M.RUN_URL, M.verify_run, "source_run")
            relay.metadata_get(M.ARTIFACT_URL, M.verify_artifact, "source_artifact")
            (root / "original.zip").write_bytes(raw)
            relay.archive_identity = M.identity(raw)
            relay.inspect_members()
            original = M.LIMITS["blob_posts"]
            with mock.patch.dict(M.LIMITS, {"blob_posts": len(M.DIAGNOSTICS) + 5,
                                           "raw_chunk_bytes": 1048576}):
                relay.prepare_carriers()
                self.assertEqual([x[0] for x in relay.carriers], ["original-zip"])
                self.assertIn("withheld", relay.ledger_carrier_qualification)
                self.assertFalse(relay.direct_ledger_POST)
            self.assertEqual(M.LIMITS["blob_posts"], original)

    def test_20_POST_pacing_measured_request_and_no_refs(self):
        with owned() as (root, raw, _):
            clock = Clock(); net = Network(raw); relay = self.relay(root, raw, net, clock)
            with mock.patch.dict(M.LIMITS, {"post_spacing_milliseconds": 1250}):
                relay.post_blob(b"first", "owned-one")
                relay.post_blob(b"second", "owned-two")
            self.assertGreaterEqual(clock.now, 1.25)
            self.assertEqual(relay.counts["blob_posts"], 2)
            self.assertTrue(all(x[1] == M.BLOB_URL for x in net.calls))
            self.assertTrue(all(x["request_bytes"] <= M.LIMITS["blob_request_bytes"]
                                for x in relay.publications))

    def test_21_archive_and_member_expansion_limits_remain_finite(self):
        with owned() as (root, raw, _):
            net = Network(raw)
            net.delivery_headers["Content-Length"] = str(len(raw) + 1)
            relay = self.relay(root, raw, net)
            with self.assertRaisesRegex(M.Stop, "ARCHIVE_DECLARED_LENGTH"):
                relay.execute()
            self.assertEqual(relay.counts["blob_posts"], 0)
        info = zipfile.ZipInfo("p196-ledger-integration-evidence/too-large"); info.CRC = 0
        info.file_size = M.LIMITS["zip_member_bytes"] + 1
        with self.assertRaisesRegex(M.Stop, "ZIP_MEMBER_SIZE"):
            M.member_scope(info)

    def test_22_terminal_frames_are_complete_bounded_and_source_only(self):
        raw = M.encode({"owned": "x" * 50000, "candidate": None, "native_acceptance": None})
        stream = io.StringIO()
        with mock.patch("sys.stdout", stream):
            M.emit_frames("owned.json", raw, TOKEN)
        lines = stream.getvalue().splitlines()
        values = [M.parse(x.split(" ", 1)[1].encode("ascii")) for x in lines]
        restored = b"".join(base64.b64decode(v["content"], validate=True) for v in values)
        self.assertEqual(restored, raw)
        self.assertTrue(all(v["identity"] == M.identity(raw) for v in values))
        self.assertEqual([v["index"] for v in values], list(range(len(values))))
        self.assertTrue(all(len(base64.b64decode(v["content"], validate=True))
                            <= M.LIMITS["terminal_frame_bytes"] for v in values))


    def test_23_snapshot_stale_whole_identity_rejects_before_publication(self):
        files = fixture_files()
        admission = M.parse(files["publication/admission.json"])
        admission["selection"]["files"][0]["identity"]["sha256"] = "0" * 64
        files["publication/admission.json"] = M.encode(admission)
        diagnostic = M.parse(files["publication/diagnostic.json"])
        diagnostic["selected_inventory"] = M.identity(files["publication/admission.json"])
        files["publication/diagnostic.json"] = M.encode(diagnostic)
        with owned(files) as (root, raw, _):
            net = Network(raw); relay = self.relay(root, raw, net)
            with self.assertRaisesRegex(M.Stop, "COMPLETE_SNAPSHOT_IDENTITY_DOMAIN"):
                relay.execute()
            self.assertEqual(net.posted, [])
            self.assertEqual((root / "original.zip").read_bytes(), raw)

    def test_24_snapshot_extra_member_rejects_before_publication(self):
        files = fixture_files()
        files["p196-ledger-integration-evidence/undeclared.txt"] = b"unlisted\n"
        with owned(files) as (root, raw, _):
            net = Network(raw); relay = self.relay(root, raw, net)
            with self.assertRaisesRegex(M.Stop, "ORIGINAL_SNAPSHOT_COUNT"):
                relay.execute()
            self.assertEqual(net.posted, [])
            self.assertEqual(relay.counts["archive_gets"], 1)

    def test_25_optional_terminal_presence_and_explicit_absence_are_lossless(self):
        for present in (False, True):
            with owned(fixture_files(optional=present)) as (root, raw, files):
                net = Network(raw); relay = self.relay(root, raw, net); relay.execute()
                self.assertTrue(relay.complete)
                self.assertEqual([x["present"] for x in relay.optional_members],
                                 [present] * len(M.OPTIONAL_DIAGNOSTICS))
                for row in relay.optional_members:
                    if present:
                        self.assertEqual(row["identity"], M.identity(files[row["member"]]))
                        self.assertIn(files[row["member"]], net.posted)
                    else:
                        self.assertIsNone(row["identity"])
                self.assertIsNone(relay.snapshot["current_integration_acceptance"])
                self.assertEqual(set(relay.integration_outputs["outputs"]),
                                 {name.rsplit("/", 1)[-1] for name in M.INTEGRATION_OUTPUTS})
                self.assertIsNone(relay.integration_outputs["current_integration_DATA_acceptance"])
                self.assertEqual(relay.integration_outputs["original_cases"]["post14d"]["count"], 18)

    def test_26_guard_cases_and_whole_snapshot_count_cannot_be_invented(self):
        files = fixture_files()
        diagnostic = M.parse(files["publication/diagnostic.json"])
        diagnostic["owned_cases"]["count"] = 5
        files["publication/diagnostic.json"] = M.encode(diagnostic)
        with owned(files) as (root, raw, _):
            net = Network(raw); relay = self.relay(root, raw, net)
            with self.assertRaisesRegex(M.Stop, "ORIGINAL_SIX_GUARD_CASES"):
                relay.execute()
            self.assertEqual(net.posted, [])
        with owned() as (root, raw, _):
            relay = self.relay(root, raw)
            with mock.patch.object(M, "EXPECTED_FILE_COUNT", 412):
                with self.assertRaisesRegex(M.Stop, "ORIGINAL_SNAPSHOT_COUNT"):
                    relay.execute()


def main():
    global M, BASE
    parser = argparse.ArgumentParser()
    parser.add_argument("--relay", required=True)
    parser.add_argument("--selection", required=True)
    parser.add_argument("-v", action="store_true")
    args = parser.parse_args()
    spec = importlib.util.spec_from_file_location("owned_ledger_recovery", args.relay)
    M = importlib.util.module_from_spec(spec); spec.loader.exec_module(M)
    BASE = M.parse(Path(args.selection).read_bytes())
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(RecoveryTests)
    assert suite.countTestCases() == 26
    with mock.patch.object(M.urllib.request, "build_opener", side_effect=AssertionError("REAL_NETWORK_FORBIDDEN")):
        result = unittest.TextTestRunner(verbosity=2).run(suite)
    print(json.dumps({"schema": "p196-ledger-recovery-owned-fixtures-v1",
                      "cases": result.testsRun, "failures": len(result.failures),
                      "errors": len(result.errors), "skipped": len(result.skipped),
                      "original_requests": 0, "native_commands": 0}, sort_keys=True))
    return 0 if result.wasSuccessful() and result.testsRun == 26 and not result.skipped else 1


if __name__ == "__main__":
    sys.exit(main())
