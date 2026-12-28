#!/usr/bin/env python3
"""Owned synthetic fixtures only; never runs the courier main, native code, Git, or HTTP."""
import base64
import copy
import datetime
import hashlib
import importlib.util
import io
import json
import os
import re
from pathlib import Path
import stat
import struct
import sys
import tempfile
import unittest
from unittest import mock
import warnings
import zipfile

HERE = Path(__file__).resolve().parent
def pin(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()}
MANIFEST_RAW = (HERE / "source-manifest.json").read_bytes()
EXPECTED = json.loads(os.environ["P196_MANIFEST_PIN"])
if pin(MANIFEST_RAW) != EXPECTED:
    raise RuntimeError("fixture source manifest mismatch")
MANIFEST = json.loads(MANIFEST_RAW)
if set(MANIFEST["files"]) != {"courier.py", "test_courier.py", "target.json"}:
    raise RuntimeError("fixture source domain")
for filename, expected in MANIFEST["files"].items():
    if pin((HERE / filename).read_bytes()) != expected:
        raise RuntimeError("fixture complete source mismatch")
if os.environ.get("GITHUB_TOKEN"):
    raise RuntimeError("NO_TOKEN_IN_SYNTHETIC_FIXTURE_PROCESS")
FORBIDDEN = []
def audit(event, args):
    if event.startswith("socket.") or event.startswith("subprocess.") or event in {
            "os.system", "os.posix_spawn", "os.spawn", "os.fork", "os.forkpty", "os.exec"}:
        FORBIDDEN.append(event)
        raise RuntimeError("FIXTURE_FORBIDDEN_" + event)
sys.addaudithook(audit)
spec = importlib.util.spec_from_file_location("owned_courier_fixture", HERE / "courier.py")
C = importlib.util.module_from_spec(spec)
spec.loader.exec_module(C)
FIXED = json.loads((HERE / "target.json").read_bytes())
PREFLIGHT_EMITTER_SOURCE = "def prefix_failure_frame(root, name, token):\n    names = (\"syntax.stderr\", \"syntax.exit\", \"tests.stderr\", \"tests.exit\", \"authorize.stderr\", \"authorize.exit\")\n    frame = {\"schema\": \"p196.prefix-syntax.tail-recovery.pre-acquisition-failure-frame.v1\",\n             \"name\": name, \"status\": \"REJECTED\", \"identity\": None, \"encoding\": \"base64\",\n             \"complete_body\": None, \"reason\": None, \"original_requests\": 0, \"native_invocations\": 0}\n    def fail(code):\n        raise ValueError(code)\n    def stamp(s):\n        return (s.st_dev, s.st_ino, s.st_mode, s.st_uid, s.st_gid, s.st_size, s.st_mtime_ns, s.st_ctime_ns)\n    try:\n        if name not in names:\n            fail(\"FIXED_ROLE_REQUIRED\")\n        if not root.is_absolute() or root.name != \"p196-prefix-syntax-tail-recovery\":\n            fail(\"FIXED_EVIDENCE_ROOT_REQUIRED\")\n        if not root.exists() and not root.is_symlink():\n            frame.update(status=\"ABSENT\", reason=\"EVIDENCE_ROOT_ABSENT\")\n            return frame\n        if any(parent.is_symlink() or not parent.is_dir() for parent in (root, *root.parents)):\n            fail(\"EVIDENCE_PARENT_REJECTED\")\n        path = root / name\n        try:\n            before = path.lstat()\n        except FileNotFoundError:\n            frame.update(status=\"ABSENT\", reason=\"FILE_ABSENT\")\n            return frame\n        if not stat.S_ISREG(before.st_mode) or path.is_symlink():\n            fail(\"REGULAR_FILE_REQUIRED\")\n        if before.st_size > 262144:\n            fail(\"FILE_EXCEEDS_262144\")\n        if not isinstance(token, str) or not 16 <= len(token) <= 16384 or any(c in token for c in \"\\n\\r\\0\"):\n            fail(\"PRIVACY_TOKEN_REQUIRED\")\n        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)\n        try:\n            if stamp(os.fstat(fd)) != stamp(before):\n                fail(\"FILE_CHANGED_ON_OPEN\")\n            with os.fdopen(fd, \"rb\", closefd=False) as stream:\n                body = stream.read(262145)\n            if len(body) != before.st_size or len(body) > 262144:\n                fail(\"FILE_INCOMPLETE_OR_OVERSIZE\")\n            if stamp(os.fstat(fd)) != stamp(before) or stamp(path.lstat()) != stamp(before):\n                fail(\"FILE_CHANGED_DURING_READ\")\n        finally:\n            os.close(fd)\n        secret = token.encode(\"utf-8\")\n        signature = re.compile(rb\"(?:\\bgh[pousr]_[A-Za-z0-9]{20,}|\\bgithub_pat_[A-Za-z0-9_]{20,}|[?&](?:sig|X-Amz-Signature)=[^&\\s\\\"'<>]+)\", re.I)\n        if secret in body or base64.b64encode(b\"x-access-token:\" + secret) in body or signature.search(body):\n            fail(\"PRIVATE_TOKEN_OR_URL_WITHHELD\")\n        identity = {\"bytes\": len(body), \"sha256\": hashlib.sha256(body).hexdigest(),\n                    \"git_blob\": hashlib.sha1(b\"blob \" + str(len(body)).encode(\"ascii\") + b\"\\0\" + body).hexdigest()}\n        frame.update(status=\"COMPLETE\", identity=identity, complete_body=base64.b64encode(body).decode(\"ascii\"))\n    except ValueError as error:\n        frame[\"reason\"] = str(error)\n    except BaseException as error:\n        frame[\"reason\"] = \"READ_FAILED_\" + type(error).__name__\n    return frame\n"
NOW = 100000.0

def iso(seconds):
    return datetime.datetime.fromtimestamp(seconds, datetime.timezone.utc).isoformat(timespec="milliseconds").replace("+00:00", "Z")

def archive(rows):
    out = io.BytesIO()
    with warnings.catch_warnings():
        warnings.simplefilter("ignore", UserWarning)
        with zipfile.ZipFile(out, "w", compression=zipfile.ZIP_STORED) as z:
            for name, body in rows:
                z.writestr(name, body)
    return out.getvalue()

def fixture_fixed(raw):
    f = copy.deepcopy(FIXED)
    f["artifact"].update(bytes=len(raw), sha256=hashlib.sha256(raw).hexdigest())
    return f

def required(extra=()):
    return [(name, ("owned-" + name).encode()) for name in FIXED["required_members"]] + list(extra)

def fixture_controls():
    subject = {"target": FIXED, "source_manifest": EXPECTED}
    docs = {
        "source": {"schema": C.SCHEMA + ".source-approval.v1", "status": "APPROVED_SOURCE",
                   "issuer_agent": 301, "subject": subject, "fixture_only": True},
        "input": {"schema": C.SCHEMA + ".input-approval.v1", "status": "APPROVED_EXACT_ARTIFACT_RECOVERY",
                  "issuer_agent": 301, "subject": subject, "fixture_only": True}}
    for kind, fence in (("assembly", 23), ("transport", 25)):
        task = FIXED[kind + "_task"]
        original = {"fixture_only": True, "task": {"owner": "bowen", "agentNumber": 301, "status": "active",
                    "taskId": task, "fence": fence, "updatedAt": int((NOW - 20) * 1000),
                    "expiresAt": int((NOW + 3600) * 1000)}}
        docs[kind + "-original"] = original
        docs[kind + "-lease"] = {"fixture_only": True, "agent_id": 301, "task": task, "fence": fence,
                    "original_evidence": C.identity(C.encode(original)), "observed_at": iso(NOW - 20),
                    "expires_at": iso(NOW + 3600)}
    binding = {n: C.identity(C.encode(d)) for n, d in docs.items()}
    authority = {"schema": C.SCHEMA + ".new-recovery-authority.v1", "status": "ACTIVE", "issuer_agent": 301,
                 "subject": subject, "source_approval": binding["source"], "input_approval": binding["input"],
                 "issued_at": iso(NOW - 10), "expires_at": iso(NOW + 900),
                 "new_budget": FIXED["new_recovery_budget"], "old_budget_reopened": False, "scope": FIXED["scope"],
                 "opaque_same_repository_artifact_backup": True, "fixture_only": True,
                 "assembly_fence": 23, "transport_fence": 25,
                 "assembly_task": FIXED["assembly_task"], "transport_task": FIXED["transport_task"]}
    docs["authority"] = authority
    binding.update(authority=C.identity(C.encode(authority)), schema=C.SCHEMA + ".binding.v1", source_manifest=EXPECTED)
    return docs, binding

class Response(io.BytesIO):
    def __init__(self, body=b"", code=200, headers=None):
        super().__init__(body)
        self.code, self.headers = code, headers or {}

class Opener:
    def __init__(self, replies):
        self.replies, self.calls = list(replies), []
    def open(self, request, timeout):
        self.calls.append((request, timeout))
        if not self.replies:
            raise AssertionError("unexpected additional network attempt")
        reply = self.replies.pop(0)
        if isinstance(reply, BaseException):
            raise reply
        return reply

def fixture_courier(root, fixed=None, replies=()):
    c = object.__new__(C.Courier)
    c.fixed = copy.deepcopy(FIXED if fixed is None else fixed)
    c.binding = {"authority": {"fixture_only": True}}
    c.controller, c.root, c.token = "a" * 40, root, "fixture-token-value-123456"
    c.api_root = "https://api.github.com/repos/" + FIXED["repository"]
    c.opener = Opener(replies)
    c.requests, c.zip_gets, c.delivery_gets = [], 0, 0
    c.claim, c.final, c.zip_identity = None, None, None
    c.known_blobs, c.known_trees, c.known_commits = set(), set(), set()
    c.metadata = {"/actions/runs/" + str(FIXED["producer"]["run_id"]),
                  "/actions/jobs/" + str(FIXED["producer"]["job_id"]),
                  "/actions/artifacts/" + str(FIXED["artifact"]["id"])}
    return c

class OwnedRecoveryTests(unittest.TestCase):
    def test_01_complete_source_pins(self):
        self.assertEqual(C.identity(MANIFEST_RAW), EXPECTED)
        for name, expected in MANIFEST["files"].items():
            self.assertEqual(C.identity((HERE / name).read_bytes()), expected)
        self.assertEqual(FIXED["artifact"]["bytes"], 10419)
        self.assertEqual(FIXED["artifact"]["sha256"], "2f89cf5c976744bbdd32dc8c3fb433f6fe59b72f13070c7a1b53fedc804c379c")
        self.assertEqual(FIXED["old_budget"]["ZIP"], 0)
        self.assertFalse(FIXED["old_budget"]["reusable"])

    def test_02_exact_update_context(self):
        env = {"GITHUB_REPOSITORY": FIXED["repository"], "GITHUB_REF": FIXED["control_ref"],
               "GITHUB_EVENT_NAME": "push", "GITHUB_RUN_ATTEMPT": "1", "GITHUB_RUN_ID": "101", "GITHUB_SHA": "a"*40}
        event = {"before": FIXED["expected_parent"], "after": "a"*40, "ref": FIXED["control_ref"],
                 "created": False, "deleted": False, "forced": False, "sender": {"id": int(FIXED["actor_id"])}}
        self.assertEqual(C.context(FIXED, env, event), "a"*40)
        for name, value in (("before", "b"*40), ("created", True), ("deleted", True), ("forced", True)):
            bad = dict(event, **{name: value})
            with self.subTest(name=name), self.assertRaises(C.Stop):
                C.context(FIXED, env, bad)
        for key, value in (("GITHUB_RUN_ATTEMPT", "2"), ("GITHUB_REF", "refs/heads/main")):
            with self.subTest(key=key), self.assertRaises(C.Stop):
                C.context(FIXED, dict(env, **{key: value}), event)

    def test_03_distinct_controls_and_strict_fences(self):
        docs, binding = fixture_controls()
        self.assertEqual(C.control_decision(FIXED, EXPECTED, binding, docs, NOW)["target"], FIXED)
        for key, value in (("old_budget_reopened", True), ("opaque_same_repository_artifact_backup", False),
                           ("assembly_fence", 22), ("assembly_fence", 24),
                           ("transport_fence", 24), ("transport_fence", 26),
                           ("expires_at", iso(NOW)), ("issued_at", iso(NOW+1))):
            bad = copy.deepcopy(docs)
            bad["authority"][key] = value
            with self.subTest(key=key, value=value), self.assertRaises(C.Stop):
                C.control_decision(FIXED, EXPECTED, binding, bad, NOW)
        bad = copy.deepcopy(docs)
        bad["authority"]["new_budget"]["original_LOG"] = 1
        with self.assertRaises(C.Stop):
            C.control_decision(FIXED, EXPECTED, binding, bad, NOW)
        bad = copy.deepcopy(docs)
        bad["assembly-original"]["task"]["agentNumber"] = 302
        with self.assertRaises(C.Stop):
            C.control_decision(FIXED, EXPECTED, binding, bad, NOW)

    def test_04_owned_regular_files_and_secret_boundary(self):
        with tempfile.TemporaryDirectory() as t:
            root = Path(t)
            self.assertEqual(C.write_once(root, "owned.bin", b"abc"), C.identity(b"abc"))
            self.assertEqual(C.read_regular(root/"owned.bin", 3), b"abc")
            with self.assertRaises(C.Stop):
                C.read_regular(root/"owned.bin", 2)
            with self.assertRaises(FileExistsError):
                C.write_once(root, "owned.bin", b"abc")
            (root/"link").symlink_to(root/"owned.bin")
            with self.assertRaises(C.Stop):
                C.read_regular(root/"link", 3)
            with self.assertRaises(C.Stop):
                C.write_once(root, "../outside", b"x")
        for body in (b"fixture-private-token", b"https://x.invalid/?sig=private"):
            with self.assertRaises(C.Stop):
                C.no_secrets(body, "fixture-private-token")
        C.no_secrets(b"public bounded receipt", "fixture-private-token")
        namespace = {"base64":base64, "hashlib":hashlib, "os":os, "re":re, "stat":stat}
        exec(compile(PREFLIGHT_EMITTER_SOURCE, "<owned-inline-emitter>", "exec"), namespace)
        emit = namespace["prefix_failure_frame"]
        secret = "owned-fixture-private-token"
        with tempfile.TemporaryDirectory() as t:
            root = Path(t) / "p196-prefix-syntax-tail-recovery"
            self.assertEqual(emit(root,"syntax.stderr",secret)["status"],"ABSENT")
            root.mkdir()
            payload = b"owned failure \xff\n"
            (root/"syntax.stderr").write_bytes(payload)
            frame = emit(root,"syntax.stderr",secret)
            self.assertEqual(frame["status"],"COMPLETE")
            self.assertEqual(frame["identity"],C.identity(payload))
            self.assertEqual(base64.b64decode(frame["complete_body"],validate=True),payload)
            self.assertEqual(emit(root,"tests.stderr",secret)["status"],"ABSENT")
            (root/"syntax.exit").symlink_to(root/"syntax.stderr")
            self.assertEqual(emit(root,"syntax.exit",secret)["status"],"REJECTED")
            (root/"tests.exit").write_bytes(secret.encode())
            self.assertEqual(emit(root,"tests.exit",secret)["status"],"REJECTED")
            (root/"authorize.stderr").write_bytes(b"x"*262144)
            self.assertEqual(emit(root,"authorize.stderr",secret)["status"],"COMPLETE")
            (root/"authorize.exit").write_bytes(b"x"*262145)
            rejected = emit(root,"authorize.exit",secret)
            self.assertEqual(rejected["status"],"REJECTED")
            self.assertIsNone(rejected["complete_body"])
            self.assertEqual(emit(root,"../outside",secret)["status"],"REJECTED")
            self.assertEqual(emit(root,"syntax.stderr","")["status"],"REJECTED")

    def test_05_only_three_members_extracted(self):
        raw = archive(required([("unselected.bin", b"opaque-unused-body"), ("folder/", b"")]))
        selected, directory = C.zip_directory(raw, fixture_fixed(raw))
        self.assertEqual(set(selected), set(FIXED["required_members"]))
        self.assertEqual(directory["selected_count"], 3)
        self.assertEqual(directory["unselected_payloads_extracted"], 0)
        self.assertFalse(directory["unselected_crc_or_body_verified"])
        self.assertTrue(all(not r["whole_payload_verified"] for r in directory["entries"] if not r["selected"]))
        self.assertEqual(sum(len(v) for v in selected.values()), sum(len(b) for _, b in required()))

    def test_06_paths_types_encryption_and_methods(self):
        for name in ("../x", "/x", "a\\b", "C:/x", "a//b", "a/./b", "syntax.stderr"):
            raw = archive(required([(name, b"x")]))
            with self.subTest(name=name), self.assertRaises(C.Stop):
                C.zip_directory(raw, fixture_fixed(raw))
        link = zipfile.ZipInfo("link")
        link.create_system = 3
        link.external_attr = (stat.S_IFLNK | 0o777) << 16
        raw = archive(required([(link, b"target")]))
        with self.assertRaises(C.Stop):
            C.zip_directory(raw, fixture_fixed(raw))
        for encrypted, method in ((True, 0), (False, 12)):
            raw = bytearray(archive(required()))
            central = raw.index(b"PK\x01\x02")
            if encrypted:
                struct.pack_into("<H", raw, central + 8, 1)
            else:
                struct.pack_into("<H", raw, central + 10, method)
            raw = bytes(raw)
            with self.assertRaises(C.Stop):
                C.zip_directory(raw, fixture_fixed(raw))

    def test_07_central_preparse_bounds(self):
        raw = archive(required())
        for field, value in ((8, 513), (10, 513), (12, 2097153), (16, 0xffffffff)):
            bad = bytearray(raw)
            struct.pack_into("<H" if field in (8,10) else "<L", bad, len(bad)-22+field, value)
            bad = bytes(bad)
            with self.subTest(field=field), self.assertRaises(C.Stop):
                C.zip_directory(bad, fixture_fixed(bad))
        bad = bytearray(raw)
        central = bad.index(b"PK\x01\x02")
        struct.pack_into("<H", bad, central+28, 65535)
        bad = bytes(bad)
        with self.assertRaises(C.Stop):
            C.zip_directory(bad, fixture_fixed(bad))
        with self.assertRaises(C.Stop):
            C.zip_directory(raw+b"unbound-trailer", fixture_fixed(raw+b"unbound-trailer"))
        forced = io.BytesIO()
        with zipfile.ZipFile(forced, "w", compression=zipfile.ZIP_STORED) as z:
            for name, body in required():
                with z.open(name, "w", force_zip64=True) as member:
                    member.write(body)
        forced = forced.getvalue()
        self.assertEqual(struct.unpack_from("<2L", forced, 18), (0xffffffff, 0xffffffff))
        filename_bytes = struct.unpack_from("<H", forced, 26)[0]
        self.assertEqual(struct.unpack_from("<H", forced, 30 + filename_bytes)[0], 1)
        self.assertNotIn(b"PK\x06\x06", forced)
        recovered, directory = C.zip_directory(forced, fixture_fixed(forced))
        self.assertEqual(recovered, dict(required()))
        self.assertEqual(directory["selected_count"], 3)
        self.assertFalse(directory["unselected_crc_or_body_verified"])

    def test_08_exact_archive_and_selected_cap(self):
        for n, accepted in ((262144, True), (262145, False)):
            rows = required()
            rows[0] = (rows[0][0], b"x"*n)
            raw = archive(rows)
            if accepted:
                bodies, _ = C.zip_directory(raw, fixture_fixed(raw))
                self.assertEqual(len(bodies[rows[0][0]]), n)
            else:
                with self.assertRaises(C.Stop):
                    C.zip_directory(raw, fixture_fixed(raw))
        raw = archive(required())
        wrong = fixture_fixed(raw)
        wrong["artifact"]["sha256"] = "0"*64
        with self.assertRaises(C.Stop):
            C.zip_directory(raw, wrong)
        wrong = fixture_fixed(raw)
        wrong["artifact"]["bytes"] += 1
        with self.assertRaises(C.Stop):
            C.zip_directory(raw, wrong)

    def test_09_crc_scope_is_explicit(self):
        raw = archive(required([("unused.bin", b"opaque-unused-body")]))
        altered = raw.replace(b"opaque-unused-body", b"OPAQUE-unused-body", 1)
        bodies, directory = C.zip_directory(altered, fixture_fixed(altered))
        self.assertEqual(len(bodies), 3)
        self.assertFalse(directory["unselected_crc_or_body_verified"])
        altered = raw.replace(b"owned-syntax.stderr", b"OWNED-syntax.stderr", 1)
        with self.assertRaises(zipfile.BadZipFile):
            C.zip_directory(altered, fixture_fixed(altered))

    def test_10_opaque_parts_exact_roundtrip(self):
        raw = b"\x00\xff"*1048576 + b"end"
        fixed = fixture_fixed(raw)
        fixed["limits"]["zip_part_count"] = 3
        bodies, manifest = C.zip_parts(raw, fixed)
        recovered = bytearray()
        for row in manifest["parts"]:
            stored = bodies[row["name"]]
            self.assertTrue(stored.endswith(b"\n"))
            self.assertEqual(C.identity(stored), row["stored"])
            decoded = base64.b64decode(stored[:-1], validate=True)
            self.assertEqual(base64.b64encode(decoded)+b"\n", stored)
            self.assertEqual(C.identity(decoded), row["decoded"])
            self.assertEqual(row["offset"], len(recovered))
            recovered.extend(decoded)
        self.assertEqual(bytes(recovered), raw)
        self.assertEqual(manifest["whole"], C.identity(raw))
        self.assertEqual(len(bodies["original.zip.part-0001.b64"]), 1398105)
        self.assertEqual((10419+1048575)//1048576, 1)
        self.assertEqual(10419 - 0*1048576, 10419)
        wrong = copy.deepcopy(fixed)
        wrong["limits"]["published_body_bytes"] = 1398104
        with self.assertRaises(C.Stop):
            C.zip_parts(raw, wrong)
        wrong = copy.deepcopy(fixed)
        wrong["limits"]["zip_part_count"] = 4
        with self.assertRaises(C.Stop):
            C.zip_parts(raw, wrong)

    def test_11_exact_late_joins_and_failure_rejection(self):
        receipt = {"schema": FIXED["original_data"]["failure_receipt_schema"], "command": "tests",
                   "returncode": 1, "syntax_returncode": 0, "observed_at": "2026-12-28T12:47:00+00:00"}
        bodies = {"syntax.stderr": b"", "tests.stderr": b"owned failure\n", "test-exit.json": C.encode(receipt)}
        result = C.validate_late(bodies, FIXED)
        self.assertEqual(result["recorded_returncode"], 1)
        self.assertTrue(result["recorded_tests_were_invoked"])
        self.assertEqual(result["provider_step_conclusion"], "failure")
        self.assertIsNone(result["failure_cause"])
        for key, value in (("schema","wrong"),("command","native"),("returncode",True),("returncode",256)):
            bad = dict(bodies, **{"test-exit.json":C.encode(dict(receipt, **{key:value}))})
            with self.subTest(key=key), self.assertRaises(C.Stop):
                C.validate_late(bad, FIXED)
        syntax_failed = dict(receipt, syntax_returncode=1)
        bad = dict(bodies, **{"test-exit.json":C.encode(syntax_failed)})
        with self.assertRaises(C.Stop):
            C.validate_late(bad, FIXED)
        good = dict(bad, **{"tests.stderr":b""})
        self.assertFalse(C.validate_late(good, FIXED)["recorded_tests_were_invoked"])
        both_zero = dict(bodies, **{"test-exit.json":C.encode(dict(receipt, returncode=0))})
        observed = C.validate_late(both_zero, FIXED)
        self.assertTrue(observed["recorded_commands_successful"])
        self.assertEqual(observed["provider_step_conclusion"], "failure")
        self.assertIsNone(observed["failure_cause"])

    def test_12_fixed_fresh_provider_join(self):
        f = FIXED
        run = {"id":f["producer"]["run_id"],"run_attempt":1,"head_sha":f["producer"]["head_sha"],"status":"completed","conclusion":"failure"}
        job = {"id":f["producer"]["job_id"],"run_id":f["producer"]["run_id"],"run_attempt":1,
               "head_sha":f["producer"]["head_sha"],"status":"completed","conclusion":"failure","name":"diagnostic",
               "steps":[{"number":i,"status":"completed","conclusion":"failure" if i==5 else "skipped" if 6<=i<=14 else "success"} for i in [1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,30,31]]}
        a=f["artifact"]
        artifact={"id":a["id"],"name":a["name"],"size_in_bytes":a["bytes"],"digest":"sha256:"+a["sha256"],
                  "expired":False,"created_at":a["created_at"],"expires_at":a["expires_at"],
                  "workflow_run":{"id":f["producer"]["run_id"],"head_sha":f["producer"]["head_sha"]}}
        with tempfile.TemporaryDirectory() as t:
            c=fixture_courier(Path(t))
            with mock.patch.object(c,"request",side_effect=[run,job,artifact]) as calls:
                self.assertEqual(set(c.fresh_metadata()),{"run","job","artifact"})
                self.assertEqual(calls.call_count,3)
            bad=copy.deepcopy(artifact);bad["id"]+=1
            with mock.patch.object(c,"request",side_effect=[run,job,bad]), self.assertRaises(C.Stop):
                c.fresh_metadata()

    def test_13_http_scope_limits_and_no_retry(self):
        with tempfile.TemporaryDirectory() as t:
            c=fixture_courier(Path(t),replies=[TimeoutError("owned fixture")])
            path="/actions/runs/"+str(FIXED["producer"]["run_id"])
            with self.assertRaises(TimeoutError):
                c.request("timeout","GET",path)
            self.assertEqual(len(c.opener.calls),1)
            self.assertEqual(c.requests[0]["error_type"],"TimeoutError")
            with self.assertRaises(C.Stop):
                c.request("original-forbidden","GET","/actions/jobs/1/logs")
            with self.assertRaises(C.Stop):
                c.request("ref-forbidden","PATCH","/git/refs/heads/main",{"sha":"a"*40,"force":False})
            c.requests=[{}]*94;c.zip_gets=c.delivery_gets=1
            with self.assertRaises(C.Stop):
                c.request("bound","GET",path)
            self.assertEqual(len(c.opener.calls),1)

    def test_14_one_download_two_explicit_requests(self):
        raw=b"owned opaque archive bytes"
        fixed=fixture_fixed(raw)
        replies=[Response(code=302,headers={"Location":"https://owned.blob.core.windows.net/fixture?sig=private"}),
                 Response(raw,200,{"Content-Length":str(len(raw))})]
        with tempfile.TemporaryDirectory() as t:
            c=fixture_courier(Path(t),fixed,replies);c.claim="b"*40
            with mock.patch.object(C.signal,"setitimer") as alarm:
                self.assertEqual(C.bounded_download(c),raw)
                self.assertEqual(alarm.call_count,2)
                self.assertEqual(alarm.call_args_list[0].args[1],120)
            self.assertEqual((c.zip_gets,c.delivery_gets,len(c.opener.calls)),(1,1,2))
            first,second=[r for r,_ in c.opener.calls]
            self.assertIsNotNone(first.get_header("Authorization"))
            self.assertIsNone(second.get_header("Authorization"))
            self.assertEqual((Path(t)/"original.zip").read_bytes(),raw)
            self.assertNotIn(b"sig=private",b"".join(x.read_bytes() for x in Path(t).iterdir()))
            with self.assertRaises(C.Stop):
                c.download()
            self.assertEqual(len(c.opener.calls),2)
        with tempfile.TemporaryDirectory() as t:
            c=fixture_courier(Path(t),fixed,[Response(code=302,headers={"Location":"https://wrong.invalid/x"})]);c.claim="b"*40
            with self.assertRaises(C.Stop):
                c.download()
            self.assertEqual((c.zip_gets,c.delivery_gets,len(c.opener.calls)),(1,0,1))

    def test_15_actual_publication_method_with_owned_store(self):
        with tempfile.TemporaryDirectory() as t:
            c=fixture_courier(Path(t));objects={}
            def request(label,method,path,payload=None,allow404=False):
                if method=="POST" and path=="/git/blobs":
                    raw=base64.b64decode(payload["content"],validate=True);sha=C.identity(raw)["git_blob"]
                    objects[sha]={"sha":sha,"size":len(raw),"content":base64.b64encode(raw).decode()};return {"sha":sha}
                if method=="POST" and path=="/git/trees":
                    sha=C.git_tree(payload["tree"]);objects[sha]={"sha":sha,"tree":payload["tree"],"truncated":False};return {"sha":sha}
                if method=="POST" and path=="/git/commits":
                    sha="c"*40;objects[sha]={"sha":sha,"tree":{"sha":payload["tree"]},"parents":[{"sha":s} for s in payload["parents"]]};return {"sha":sha}
                if method=="GET":
                    return objects[path.rsplit("/",1)[1]]
                raise AssertionError("unexpected fake route")
            bodies={"owned-%02d.json"%i:b"{}" for i in range(33)}
            with mock.patch.object(c,"request",side_effect=request):
                commit,tree=c.objects(bodies,["b"*40],"owned synthetic publication")
                self.assertEqual(commit,"c"*40)
                self.assertEqual(len(objects[tree]["tree"]),33)
                self.assertEqual(objects[commit]["parents"],[{"sha":"b"*40}])
                with self.assertRaises(C.Stop):
                    c.objects(dict(bodies,extra=b"x"),[],"overflow")
            with self.assertRaises(C.Stop):
                C.git_tree([{"path":"../bad","mode":"100644","type":"blob","sha":"a"*40}])
        # A failed member parse still produces durable complete opaque archive parts,
        # with a failed result; no request or publication is performed by this fixture.
        raw=b"owned non-ZIP compressed fixture"
        fixed=fixture_fixed(raw);fixed["limits"]["zip_part_count"]=1
        fixed["durable_git_outputs"]=[n for n in fixed["durable_git_outputs"] if not n.startswith("original.zip.part-") or n.endswith("0001.b64")]
        fixed["opaque_failure_git_outputs"]=[n for n in fixed["opaque_failure_git_outputs"] if not n.startswith("original.zip.part-") or n.endswith("0001.b64")]
        with tempfile.TemporaryDirectory() as t:
            c=fixture_courier(Path(t),fixed);c.claim="b"*40;c.zip_identity=C.identity(raw)
            c.zip_gets=c.delivery_gets=1
            C.write_once(c.root,"claim.json",b"{}")
            C.write_once(c.root,"original-request.json",b"{}")
            bodies,valid,error=C.prepare_delivery(c,raw,{"fixture_only":True})
            self.assertFalse(valid)
            self.assertEqual(error,"ZIP_EOCD")
            self.assertEqual(set(bodies),set(fixed["opaque_failure_git_outputs"]))
            self.assertEqual(base64.b64decode(bodies["original.zip.part-0001.b64"][:-1],validate=True),raw)
            self.assertEqual(len(c.opener.calls),0)

    def test_16_real_authenticate_and_deadline(self):
        docs,binding=fixture_controls()
        with tempfile.TemporaryDirectory() as t:
            root=Path(t);controls=root/"controls";controls.mkdir()
            for name in MANIFEST["files"]:
                (controls/name).write_bytes((HERE/name).read_bytes())
            (controls/"source-manifest.json").write_bytes(MANIFEST_RAW)
            for name,doc in docs.items():
                (controls/(name+".json")).write_bytes(C.encode(doc))
            (controls/"binding.json").write_bytes(C.encode(binding))
            event={"before":FIXED["expected_parent"],"after":"a"*40,"ref":FIXED["control_ref"],
                   "created":False,"deleted":False,"forced":False,"sender":{"id":int(FIXED["actor_id"])}}
            eventpath=root/"event.json";eventpath.write_bytes(C.encode(event))
            env={"P196_MANIFEST_PIN":json.dumps(EXPECTED),"P196_BINDING_PIN":json.dumps(C.identity(C.encode(binding))),
                 "GITHUB_REPOSITORY":FIXED["repository"],"GITHUB_REF":FIXED["control_ref"],"GITHUB_EVENT_NAME":"push",
                 "GITHUB_RUN_ATTEMPT":"1","GITHUB_RUN_ID":"101","GITHUB_SHA":"a"*40,"GITHUB_EVENT_PATH":str(eventpath)}
            with mock.patch.object(C,"HERE",controls),mock.patch.dict(os.environ,env,clear=True),mock.patch.object(C.time,"time",return_value=NOW):
                self.assertEqual(C.authenticate()[2],"a"*40)
                (controls/"extra").write_bytes(b"")
                with self.assertRaises(C.Stop):
                    C.authenticate()
                (controls/"extra").unlink()
            with mock.patch.object(C,"DEADLINE",0),mock.patch.object(C.time,"monotonic",return_value=1),self.assertRaises(C.Stop):
                C.remaining()
            with self.assertRaises(C.Stop):
                C.interrupt(15,None)

if __name__ == "__main__":
    suite=unittest.defaultTestLoader.loadTestsFromTestCase(OwnedRecoveryTests)
    result=unittest.TextTestRunner(verbosity=2).run(suite)
    success=(result.wasSuccessful() and result.testsRun==16 and not result.skipped
             and not result.expectedFailures and not result.unexpectedSuccesses and not FORBIDDEN)
    print(json.dumps({"schema":C.SCHEMA+".synthetic-tests.v1","successful":success,"tests_run":result.testsRun,
        "failures":len(result.failures),"errors":len(result.errors),"skipped":len(result.skipped),
        "expected_failures":len(result.expectedFailures),"unexpected_successes":len(result.unexpectedSuccesses),
        "forbidden_attempts":FORBIDDEN,"source_manifest":EXPECTED,
        "fixture_boundary":"owned regular temporary files, synthetic approvals and explicitly stubbed opener/request only; in-process audit hook is not an OS sandbox",
        "original_requests":0,"native_invocations":0},sort_keys=True))
    raise SystemExit(0 if success else 1)
