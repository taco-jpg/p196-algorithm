#!/usr/bin/env python3
"""Read one fixed failed-publisher artifact as data; never execute archive content."""
import argparse
import base64
import contextlib
import datetime
import hashlib
import io
import json
import os
from pathlib import Path
import re
import resource
import signal
import ssl
import stat
import sys
import time
import unittest
from unittest import mock
import urllib.error
import urllib.parse
import urllib.request
import zipfile
import zlib

PLAN = json.loads("{\"repository\":\"taco-jpg/p196-algorithm\",\"repository_id\":1417407400,\"actor_id\":128518157,\"control_branch\":\"maintenance/subject-layout-diagnostic-reader301-52559601687-18160058218-control2\",\"claim_ref\":\"refs/heads/p196-custody/assembly-diagnostic-52559601687-18160058218-once\",\"control_parent\":\"682d49d01b369983335b0ed353319161e884b9f0\",\"producer\":{\"run\":52559601687,\"attempt\":1,\"job\":162623006715,\"job_name\":\"publish\",\"controller\":\"4c4281665e5ddc0f6f6b8d7e407785995bda066b\",\"tree\":\"f3af20111ac8b1df5157df3122c99a8229d2604e\",\"branch\":\"maintenance/subject-layout-ref-publisher301\",\"conclusion\":\"failure\",\"steps\":[{\"name\":\"Set up job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":1},{\"name\":\"Materialize exact reviewed files\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":2},{\"name\":\"Admit, run fourteen isolated fixtures, and attempt one nonforce update\",\"status\":\"completed\",\"conclusion\":\"failure\",\"number\":3},{\"name\":\"Publish admitted bounded HTTP evidence\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":4},{\"name\":\"Complete job\",\"status\":\"completed\",\"conclusion\":\"success\",\"number\":5}]},\"artifact\":{\"id\":18160058218,\"name\":\"owned-assembly-ref-diagnostic-52559601687-1\",\"bytes\":78521,\"sha256\":\"c9afeb79447ff8fed22ba0fedc4993ec4af3783e2f0ddd54a3d64b20add98f2b\",\"created_at\":\"2026-12-29T16:05:54Z\",\"expires_at\":\"2027-01-05T16:05:53Z\"},\"original_helper\":{\"bytes\":35152,\"sha256\":\"23efbe80b0fff4a05739083eb63fcdd8c8957d666434ae09122ececb66073b05\",\"git_blob\":\"b4418fb2d5ab1add3bb5d534022398489706b9eb\"},\"original_control\":{\"bytes\":9005,\"sha256\":\"57d8795c4b4fd7ad93ae71d590c4fcb56e63a9d0f0141e588f578cac22df1f8f\",\"git_blob\":\"1058a5bd83c810f16f8427c7655afeddcfb11c31\"},\"original_plan\":{\"repository\":\"taco-jpg/p196-algorithm\",\"repository_id\":1417407400,\"actor_id\":128518157,\"control_branch\":\"maintenance/subject-layout-ref-publisher301\",\"control_parent\":\"682d49d01b369983335b0ed353319161e884b9f0\",\"target_ref\":\"refs/heads/maintenance/subject-layout-assembly275\",\"expected_before\":\"50e559037ac17fb49343a0d35ec6447c672e143e\",\"target_commit\":\"78147e95f45fe5cc15e26f446ab09c424e88172b\",\"target_tree\":\"73eda3b9ef4df08b368119cf554453ee7198faaf\",\"target_parents\":[\"50e559037ac17fb49343a0d35ec6447c672e143e\",\"1e1d05bc35b5827abe40bb4c1e04b8230c880ba2\"],\"parent_trees\":[\"d3fc0fddd57766e50db7229f806087be825c9bd8\",\"5d799fb807a208ab629f0ee6691975a51c5e85c8\"],\"action\":\"one-nonforce-owned-assembly-ref-update\"},\"ownership\":{\"owner_agent\":830,\"assembly_fence\":33,\"transport_fence\":35,\"organization_fence\":39},\"action\":\"one-original-artifact-data-only-custody\",\"caps\":{\"original_zip_gets\":1,\"signed_delivery_gets\":1,\"original_log_gets\":0,\"metadata_gets\":3,\"claim_creates\":1,\"claim_gets\":2,\"blob_posts\":30,\"blob_readbacks\":30,\"tree_posts\":1,\"tree_readbacks\":1,\"automatic_retries\":0,\"zip_bytes\":78521,\"entries\":32,\"expanded_bytes\":12582912,\"member_bytes\":2097152,\"output_bytes\":14680064,\"cpu_seconds\":60,\"as_bytes\":536870912,\"stack_bytes\":67108864,\"work_wall_seconds\":150,\"total_wall_seconds\":240,\"workflow_minutes\":6,\"fixture_seconds\":10}}")
WORKFLOW_PATH = ".github/workflows/assembly-diagnostic-reader.yml"
API_ROOT = "https://api.github.com/repos/" + PLAN["repository"]
ZIP_ENDPOINT = API_ROOT + "/actions/artifacts/" + str(PLAN["artifact"]["id"]) + "/zip"
METADATA = (
    ("run", API_ROOT + "/actions/runs/" + str(PLAN["producer"]["run"])),
    ("job", API_ROOT + "/actions/jobs/" + str(PLAN["producer"]["job"])),
    ("artifact", API_ROOT + "/actions/artifacts/" + str(PLAN["artifact"]["id"])),
)
LABELS = ("target-commit", "target-tree", "first-parent", "second-parent",
          "before-ref", "patch-ref", "final-ref")
ALLOWED = {"fixtures.stderr", "fixtures.stdout", "fixtures.json", "control.json",
           "helper.py", "result.json", "inventory.json"}
ALLOWED.update(label + suffix for label in LABELS for suffix in (".body", ".json"))
SECRET_PATTERN = re.compile(
    rb"(?:\bgh[pousr]_[A-Za-z0-9]{20,}|\bgithub_pat_[A-Za-z0-9_]{20,}|[?&](?:sig|X-Amz-Signature)=[^&\s\"'<>]+)", re.I)
DELIVERY_SUFFIXES = (".blob.core.windows.net", ".actions.githubusercontent.com")
FIXTURE_NAMES = (
    "test_01_whole_member_crc_and_identity", "test_02_bad_crc_rejected",
    "test_03_duplicate_and_traversal_rejected", "test_04_symlink_rejected",
    "test_05_member_and_total_bounds", "test_06_secret_not_exported",
    "test_07_signed_delivery_scope", "test_08_inventory_exact_census",
    "test_09_duplicate_json_and_nonfinite_rejected", "test_10_budget_and_claim_fail_closed",
)

class Stop(Exception):
    pass

def need(ok, code):
    if not ok:
        raise Stop(code)

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") +
                                    b"\0" + raw).hexdigest()}

def strict_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            need(key not in result, "DUPLICATE_JSON_KEY")
            result[key] = value
        return result
    def constant(_):
        raise Stop("NONFINITE_JSON")
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=constant)

def encoded(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=True, separators=(",", ":")) + "\n").encode("utf-8")

def valid_pin(value):
    return (type(value) is dict and set(value) == {"bytes", "sha256", "git_blob"}
            and type(value["bytes"]) is int and 0 < value["bytes"] <= 4194304
            and type(value["sha256"]) is str
            and re.fullmatch(r"[0-9a-f]{64}", value["sha256"]) is not None
            and type(value["git_blob"]) is str
            and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]) is not None)

def selected_document(record, schema):
    need(type(record) is dict and set(record) == {"identity", "raw"}, "DOCUMENT_RECORD")
    need(type(record["raw"]) is str and valid_pin(record["identity"]), "DOCUMENT_PIN")
    raw = record["raw"].encode("utf-8")
    need(identity(raw) == record["identity"], "DOCUMENT_IDENTITY")
    doc = strict_json(raw)
    need(doc.get("schema") == schema and doc.get("issuer_agent") == 830,
         "DOCUMENT_SCHEMA_OR_ISSUER")
    return doc

def instant(text):
    need(type(text) is str and re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", text) is not None,
         "UTC_TIMESTAMP")
    return datetime.datetime.strptime(text, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=datetime.timezone.utc)

def authority_live(grant, now):
    start, finish = instant(grant["issued_at_utc"]), instant(grant["expires_at_utc"])
    need(0 < (finish-start).total_seconds() <= 900, "GRANT_DURATION")
    need(start <= now < finish, "GRANT_NOT_CURRENT")

def read_regular(path, cap):
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        before = os.fstat(fd)
        need(stat.S_ISREG(before.st_mode) and before.st_nlink == 1 and before.st_size <= cap,
             "REGULAR_SINGLE_LINK_INPUT")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            raw = stream.read(cap + 1)
        after = os.fstat(fd)
        need(len(raw) == before.st_size <= cap and
             (before.st_dev, before.st_ino, before.st_size, before.st_mtime_ns) ==
             (after.st_dev, after.st_ino, after.st_size, after.st_mtime_ns), "STABLE_INPUT")
        return raw
    finally:
        os.close(fd)

def no_secrets(raw, token):
    need(not SECRET_PATTERN.search(raw) and (not token or token.encode("utf-8") not in raw),
         "SECRET_BYTES_NOT_EXPORTABLE")

def delivery_url(url):
    need(type(url) is str and len(url) <= 16384 and
         not any(ord(c) < 32 or ord(c) == 127 for c in url), "DELIVERY_URL")
    p = urllib.parse.urlsplit(url)
    need(p.scheme == "https" and p.port in (None, 443) and p.username is None and
         p.password is None and not p.fragment and p.hostname is not None and
         re.fullmatch("[a-z0-9.-]+", p.hostname) is not None and
         any(p.hostname.endswith(s) for s in DELIVERY_SUFFIXES), "DELIVERY_HOST")

def validate_controls(control, event, env, program_raw, now):
    need(type(control) is dict and control.get("schema") == "p196.publisher-reader.control.v1" and
         control.get("disabled") is False and control.get("plan") == PLAN and
         control.get("helper_identity") == identity(program_raw), "CONTROL_BINDING")
    source = selected_document(control.get("Root_SOURCE"), "p196.publisher-reader.source-approval.v1")
    selected = selected_document(control.get("Root_INPUT"), "p196.publisher-reader.input-approval.v1")
    grant = selected_document(control.get("Root_AUTHORITY"), "p196.publisher-reader.authority.v1")
    need(source.get("decision") == "APPROVED_CURRENT_SOURCE" and source.get("plan") == PLAN and
         source.get("helper_identity") == control["helper_identity"] and valid_pin(source.get("source_packet")),
         "SOURCE_APPROVAL")
    need(selected.get("decision") == "APPROVED_CURRENT_INPUT" and selected.get("plan") == PLAN and
         selected.get("Root_SOURCE_identity") == control["Root_SOURCE"]["identity"] and
         type(selected.get("metadata_pins")) is dict and
         set(selected["metadata_pins"]) == {"run", "job", "artifact"} and
         all(valid_pin(x) for x in selected["metadata_pins"].values()), "INPUT_APPROVAL")
    need(grant.get("decision") == "AUTHORIZE_ONCE" and grant.get("plan") == PLAN and
         grant.get("Root_SOURCE_identity") == control["Root_SOURCE"]["identity"] and
         grant.get("Root_INPUT_identity") == control["Root_INPUT"]["identity"] and
         grant.get("caps") == PLAN["caps"] and grant.get("max_activations") == 1 and
         grant.get("exclusive_original_request_owner") is True and
         grant.get("claim_ref") == PLAN["claim_ref"] and grant.get("automatic_retry") is False and
         grant.get("target_ref_updates") == 0 and grant.get("force") is False, "AUTHORITY_SCOPE")
    ownership = grant.get("ownership")
    need(type(ownership) is dict and ownership == selected.get("ownership") and
         all(ownership.get(k) == v for k, v in PLAN["ownership"].items()) and
         type(ownership.get("receipt_identities")) is list and len(ownership["receipt_identities"]) == 3 and
         all(valid_pin(x) for x in ownership["receipt_identities"]), "OWNERSHIP_BINDING")
    authority_live(grant, now)
    sha = env.get("GITHUB_SHA", "")
    need(re.fullmatch(r"[0-9a-f]{40}", sha) is not None and
         env.get("GITHUB_EVENT_NAME") == "push" and env.get("GITHUB_RUN_ATTEMPT") == "1" and
         env.get("GITHUB_REF") == "refs/heads/" + PLAN["control_branch"] and
         env.get("GITHUB_REPOSITORY") == PLAN["repository"] and
         env.get("GITHUB_REPOSITORY_ID") == str(PLAN["repository_id"]) and
         env.get("GITHUB_ACTOR_ID") == str(PLAN["actor_id"]) and
         env.get("GITHUB_WORKFLOW_SHA") == sha and
         env.get("GITHUB_WORKFLOW_REF") == PLAN["repository"] + "/" + WORKFLOW_PATH +
             "@refs/heads/" + PLAN["control_branch"], "ENVIRONMENT_SCOPE")
    need(event.get("created") is False and event.get("deleted") is False and event.get("forced") is False and
         event.get("before") == PLAN["control_parent"] and event.get("after") == sha and
         event.get("ref") == env["GITHUB_REF"] and
         event.get("repository", {}).get("id") == PLAN["repository_id"] and
         event.get("repository", {}).get("full_name") == PLAN["repository"] and
         event.get("sender", {}).get("id") == PLAN["actor_id"], "EVENT_SCOPE")
    return grant

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, msg, headers, newurl):
        return None

class API:
    def __init__(self, token, grant, started):
        self.token, self.grant, self.started = token, grant, started
        self.opener = urllib.request.build_opener(
            urllib.request.HTTPSHandler(context=ssl.create_default_context()), NoRedirect())
        self.counts = {k: 0 for k in ("metadata", "claim_get", "claim_create", "zip", "delivery",
                                     "blob_post", "blob_get", "tree_post", "tree_get")}
        self.used, self.records = set(), []
        self.claimed = False
        self.publishing = False

    def remaining(self):
        authority_live(self.grant, datetime.datetime.now(datetime.timezone.utc))
        cap = PLAN["caps"]["total_wall_seconds"] if self.publishing else PLAN["caps"]["work_wall_seconds"]
        left = cap - (time.monotonic() - self.started)
        need(left > 0, "READER_DEADLINE")
        return left

    def reserve(self, label, kind):
        limits = {"metadata": 3, "claim_get": 2, "claim_create": 1, "zip": 1, "delivery": 1,
                  "blob_post": 30, "blob_get": 30, "tree_post": 1, "tree_get": 1}
        need(label not in self.used and kind in limits and self.counts[kind] < limits[kind],
             "REQUEST_BUDGET_OR_DUPLICATE")
        if kind in ("zip", "delivery"):
            need(self.claimed, "NO_DURABLE_EXCLUSIVE_CLAIM")
        self.used.add(label)
        self.counts[kind] += 1

    def request(self, label, kind, method, url, payload=None, authenticated=True, cap=3145728):
        self.remaining()
        expected = {
            "metadata": method == "GET" and url in dict(METADATA).values(),
            "claim_get": method == "GET" and url == API_ROOT + "/git/ref/" + PLAN["claim_ref"][5:],
            "claim_create": method == "POST" and url == API_ROOT + "/git/refs" and
                payload == {"ref": PLAN["claim_ref"], "sha": os.environ["GITHUB_SHA"]},
            "zip": method == "GET" and url == ZIP_ENDPOINT,
            "delivery": method == "GET" and not authenticated and payload is None,
            "blob_post": method == "POST" and url == API_ROOT + "/git/blobs" and type(payload) is dict and
                set(payload) == {"content", "encoding"} and payload["encoding"] == "base64",
            "blob_get": method == "GET" and re.fullmatch(re.escape(API_ROOT) + r"/git/blobs/[0-9a-f]{40}", url) is not None,
            "tree_post": method == "POST" and url == API_ROOT + "/git/trees" and type(payload) is dict and set(payload) == {"tree"},
            "tree_get": method == "GET" and re.fullmatch(re.escape(API_ROOT) + r"/git/trees/[0-9a-f]{40}", url) is not None,
        }
        need(expected.get(kind) is True and authenticated == (kind != "delivery"), "ENDPOINT_SCOPE")
        if not authenticated:
            delivery_url(url)
        self.reserve(label, kind)
        headers = {"Accept": "application/vnd.github+json" if authenticated else "application/octet-stream",
                   "Accept-Encoding": "identity", "User-Agent": "p196-publisher-artifact-reader"}
        if authenticated:
            headers["Authorization"] = "Bearer " + self.token
            headers["X-GitHub-Api-Version"] = "2026-03-10"
        body = encoded(payload) if payload is not None else None
        if body is not None:
            headers["Content-Type"] = "application/json"
        request = urllib.request.Request(url, data=body, headers=headers, method=method)
        record = {"label": label, "kind": kind, "method": method,
                  "endpoint": url if authenticated else "PRIVATE_SIGNED_DELIVERY_URL_NOT_RETAINED",
                  "attempt": 1, "http_status": None, "complete": False, "request_id": None}
        self.records.append(record)
        try:
            try:
                response = self.opener.open(request, timeout=min(20, self.remaining()))
            except urllib.error.HTTPError as error:
                response = error
            try:
                record["http_status"] = response.code
                rid = response.headers.get("X-GitHub-Request-Id")
                need(rid is None or (len(rid) <= 256 and re.fullmatch("[A-Za-z0-9:-]+", rid) is not None),
                     "REQUEST_ID_FORMAT")
                record["request_id"] = rid
                need(response.headers.get("Content-Encoding", "identity") == "identity", "RESPONSE_ENCODING")
                if kind == "zip":
                    need(response.code == 302, "ORIGINAL_ZIP_HTTP_STATUS")
                    location = response.headers.get("Location")
                    delivery_url(location)
                    record["complete"] = True
                    return response.code, b"", location
                length = response.headers.get("Content-Length")
                need(length is None or (length.isdecimal() and int(length) <= cap), "RESPONSE_DECLARED_LIMIT")
                chunks, total = [], 0
                while True:
                    self.remaining()
                    chunk = response.read(min(65536, cap - total + 1))
                    if not chunk:
                        break
                    total += len(chunk)
                    need(total <= cap, "RESPONSE_BODY_LIMIT")
                    chunks.append(chunk)
                data = b"".join(chunks)
                record.update({"complete": True, "body_identity": identity(data)})
                return response.code, data, None
            finally:
                response.close()
        except BaseException as exc:
            record["error"] = str(exc) if isinstance(exc, Stop) else type(exc).__name__
            raise

    def json_call(self, label, kind, method, url, payload=None, status=200, cap=3145728):
        code, raw, _ = self.request(label, kind, method, url, payload, cap=cap)
        need(code == status, "HTTP_STATUS_" + label)
        no_secrets(raw, self.token)
        return strict_json(raw), raw

    def claim(self):
        endpoint = API_ROOT + "/git/ref/" + PLAN["claim_ref"][5:]
        code, raw, _ = self.request("claim-absence", "claim_get", "GET", endpoint, cap=131072)
        need(code == 404, "CLAIM_ALREADY_PRESENT_OR_UNKNOWN")
        value, _ = self.json_call("claim-create", "claim_create", "POST", API_ROOT + "/git/refs",
                                  {"ref": PLAN["claim_ref"], "sha": os.environ["GITHUB_SHA"]}, 201, 131072)
        need(value.get("ref") == PLAN["claim_ref"] and value.get("object", {}).get("type") == "commit" and
             value["object"].get("sha") == os.environ["GITHUB_SHA"], "CLAIM_CREATE_IDENTITY")
        value, _ = self.json_call("claim-readback", "claim_get", "GET", endpoint, cap=131072)
        need(value.get("ref") == PLAN["claim_ref"] and value.get("object", {}).get("type") == "commit" and
             value["object"].get("sha") == os.environ["GITHUB_SHA"], "CLAIM_READBACK")
        self.claimed = True

    def fresh_metadata(self, outputs):
        values = {}
        for label, url in METADATA:
            value, raw = self.json_call("metadata-" + label, "metadata", "GET", url, cap=131072)
            outputs["metadata/" + label + ".json"] = raw
            values[label] = value
        run, job, artifact = (values[k] for k in ("run", "job", "artifact"))
        p, a = PLAN["producer"], PLAN["artifact"]
        need(run.get("id") == p["run"] and run.get("run_attempt") == p["attempt"] and
             run.get("head_sha") == p["controller"] and run.get("head_branch") == p["branch"] and
             run.get("status") == "completed" and run.get("conclusion") == "failure" and
             run.get("repository", {}).get("full_name") == PLAN["repository"], "FRESH_RUN")
        need(job.get("id") == p["job"] and job.get("run_id") == p["run"] and
             job.get("head_sha") == p["controller"] and job.get("name") == p["job_name"] and
             job.get("status") == "completed" and job.get("conclusion") == "failure", "FRESH_JOB")
        steps = job.get("steps")
        need(type(steps) is list and len(steps) == len(p["steps"]), "FRESH_STEPS")
        for observed, expected in zip(steps, p["steps"]):
            need(all(observed.get(k) == v for k, v in expected.items()), "FRESH_STEP")
        wr = artifact.get("workflow_run", {})
        need(artifact.get("id") == a["id"] and artifact.get("name") == a["name"] and
             artifact.get("size_in_bytes") == a["bytes"] and artifact.get("expired") is False and
             artifact.get("digest") == "sha256:" + a["sha256"] and
             artifact.get("created_at") == a["created_at"] and artifact.get("expires_at") == a["expires_at"] and
             wr.get("id") == p["run"] and wr.get("head_sha") == p["controller"] and
             wr.get("head_branch") == p["branch"] and wr.get("repository_id") == PLAN["repository_id"] and
             wr.get("head_repository_id") == PLAN["repository_id"], "FRESH_ARTIFACT")

    def download(self):
        need(self.claimed and self.counts["zip"] == 0 and self.counts["delivery"] == 0, "ONE_ORIGINAL")
        _, _, location = self.request("original-zip", "zip", "GET", ZIP_ENDPOINT)
        try:
            code, raw, _ = self.request("signed-delivery", "delivery", "GET", location,
                                       authenticated=False, cap=PLAN["artifact"]["bytes"])
        finally:
            location = None
        need(code == 200 and len(raw) == PLAN["artifact"]["bytes"] and
             hashlib.sha256(raw).hexdigest() == PLAN["artifact"]["sha256"], "WHOLE_ORIGINAL_ZIP")
        return raw

    def blob(self, label, raw):
        no_secrets(raw, self.token)
        pin = identity(raw)
        print("reader_blob_expected=" + json.dumps({"path": label, "identity": pin}, separators=(",", ":")), flush=True)
        value, _ = self.json_call("blob-post-" + label, "blob_post", "POST", API_ROOT + "/git/blobs",
            {"content": base64.b64encode(raw).decode("ascii"), "encoding": "base64"}, 201, 131072)
        need(value.get("sha") == pin["git_blob"], "BLOB_POST_IDENTITY")
        value, _ = self.json_call("blob-get-" + label, "blob_get", "GET",
                                  API_ROOT + "/git/blobs/" + pin["git_blob"])
        need(value.get("sha") == pin["git_blob"] and value.get("encoding") == "base64" and
             value.get("size") == pin["bytes"] and type(value.get("content")) is str, "BLOB_READBACK_FIELDS")
        saved = base64.b64decode("".join(value["content"].split()), validate=True)
        need(saved == raw and identity(saved) == pin, "WHOLE_BLOB_READBACK")
        print("reader_blob_complete=" + json.dumps({"path": label, "identity": pin}, separators=(",", ":")), flush=True)
        return pin

def scan_zip(raw, token):
    rows, members, names = [], {}, set()
    with zipfile.ZipFile(io.BytesIO(raw), "r") as archive:
        infos = archive.infolist()
        need(0 < len(infos) <= PLAN["caps"]["entries"], "ZIP_ENTRY_LIMIT")
        total = 0
        for info in infos:
            name = info.orig_filename
            need(name == info.filename and name in ALLOWED and "/" not in name and "\\" not in name and
                 "\0" not in name and name not in names, "ZIP_NAME_OR_DUPLICATE")
            names.add(name)
            mode = (info.external_attr >> 16) & 0xffff
            need(stat.S_IFMT(mode) in (0, stat.S_IFREG) and not info.is_dir(), "ZIP_SPECIAL_OR_DIRECTORY")
            need(not info.flag_bits & 1 and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                 "ZIP_ENCRYPTION_OR_METHOD")
            need(0 <= info.file_size <= PLAN["caps"]["member_bytes"] and
                 0 <= info.compress_size <= len(raw), "ZIP_MEMBER_LIMIT")
            total += info.file_size
            need(total <= PLAN["caps"]["expanded_bytes"], "ZIP_EXPANDED_LIMIT")
            data, crc = bytearray(), 0
            with archive.open(info, "r") as stream:
                while True:
                    chunk = stream.read(min(65536, info.file_size - len(data) + 1))
                    if not chunk:
                        break
                    need(len(data) + len(chunk) <= info.file_size, "ZIP_ACTUAL_MEMBER_LIMIT")
                    data.extend(chunk)
                    crc = zlib.crc32(chunk, crc)
            body = bytes(data)
            need(len(body) == info.file_size and crc & 0xffffffff == info.CRC, "ZIP_CRC_OR_SIZE")
            no_secrets(body, token)
            body.decode("utf-8")
            members[name] = body
            rows.append({"path": name, "identity": identity(body), "crc32": "%08x" % info.CRC,
                         "compressed_bytes": info.compress_size, "declared_bytes": info.file_size,
                         "header_offset": info.header_offset, "mode": format(mode, "06o"),
                         "external_attr": info.external_attr, "flags": info.flag_bits,
                         "compression": info.compress_type, "create_system": info.create_system,
                         "date_time": list(info.date_time),
                         "extra_base64": base64.b64encode(info.extra).decode("ascii"),
                         "comment_base64": base64.b64encode(info.comment).decode("ascii")})
        no_secrets(raw, token)
        return members, {"schema": "p196.publisher-reader.member-inventory.v1",
                         "original_zip": identity(raw), "regular_members": len(rows),
                         "actual_expanded_bytes": total, "members": rows,
                         "archive_comment_base64": base64.b64encode(archive.comment).decode("ascii"),
                         "all_members_complete_crc_hash": True, "member_execution": False}

def check_original(members):
    need("inventory.json" in members and "result.json" in members, "ORIGINAL_REQUIRED_RECORDS")
    inv = strict_json(members["inventory.json"])
    need(inv.get("schema") == "p196.assembly-ref-evidence-inventory.v1" and
         inv.get("enumeration_excludes_only_self") is True and
         inv.get("max_files") == 32 and inv.get("max_bytes") == 12582912 and
         inv.get("native_execution") is False and inv.get("original_ZIP_requests") == 0 and
         inv.get("original_LOG_requests") == 0, "ORIGINAL_INVENTORY_SCOPE")
    entries = inv.get("entries")
    need(type(entries) is list and len(entries) == len(members)-1 and
         inv.get("files_before_self") == len(entries), "ORIGINAL_CENSUS")
    seen, total = set(), 0
    for entry in entries:
        need(type(entry) is dict and set(entry) == {"path", "identity"} and
             entry["path"] in members and entry["path"] != "inventory.json" and
             entry["path"] not in seen and identity(members[entry["path"]]) == entry["identity"],
             "ORIGINAL_ENTRY_IDENTITY")
        seen.add(entry["path"])
        total += len(members[entry["path"]])
    need(seen == set(members)-{"inventory.json"} and total == inv.get("bytes_before_self"),
         "ORIGINAL_COMPLETE_INVENTORY")
    result = strict_json(members["result.json"])
    need(result.get("schema") == "p196.assembly-ref-diagnostic-result.v1" and
         result.get("plan") == PLAN["original_plan"], "ORIGINAL_RESULT_SCOPE")
    if "helper.py" in members:
        need(identity(members["helper.py"]) == PLAN["original_helper"], "ORIGINAL_HELPER")
    if "control.json" in members:
        need(identity(members["control.json"]) == PLAN["original_control"], "ORIGINAL_CONTROL")
    return {"original_status": result.get("status"), "original_error": result.get("error"),
            "confirmed_success": result.get("confirmed_success"), "patch_attempted": result.get("patch_attempted"),
            "original_result_is_preserved_not_reinterpreted": True}

def tree_sha(rows):
    chunks = []
    for row in sorted(rows, key=lambda x: x["path"].encode("utf-8")):
        chunks.append(b"100644 " + row["path"].encode("ascii") + b"\0" + bytes.fromhex(row["sha"]))
    raw = b"".join(chunks)
    return hashlib.sha1(b"tree " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()

def publish_outputs(api, outputs, capture):
    api.publishing = True
    capture["api_before_publication"] = list(api.records)
    capture["counts_before_publication"] = dict(api.counts)
    outputs["reader/capture.json"] = encoded(capture)
    need(len(outputs) + 1 <= PLAN["caps"]["blob_posts"] and
         sum(len(x) for x in outputs.values()) <= PLAN["caps"]["output_bytes"], "OUTPUT_BOUND")
    rows = []
    for index, (path, raw) in enumerate(sorted(outputs.items())):
        pin = api.blob(path, raw)
        rows.append({"path": path, "storage_path": "%02d.body" % index, "identity": pin,
                     "whole_readback": True})
    manifest = {"schema": "p196.publisher-reader.custody.v1", "plan": PLAN,
                "reader_controller": os.environ["GITHUB_SHA"],
                "reader_run": os.environ["GITHUB_RUN_ID"], "reader_attempt": 1,
                "exclusive_claim_ref": PLAN["claim_ref"], "claim_complete": api.claimed,
                "original_zip_requests": api.counts["zip"], "signed_delivery_requests": api.counts["delivery"],
                "original_log_requests": 0, "source_unchanged": capture["source_unchanged"],
                "data_status": capture["status"], "outputs": rows, "all_listed_outputs_whole_readback": True,
                "publication_state": "THIS_MANIFEST_NOT_YET_PUBLISHED_AT_SERIALIZATION",
                "member_execution": False, "native_acceptance": False, "canonical_change": False}
    raw = encoded(manifest)
    need(sum(len(x) for x in outputs.values()) + len(raw) <= PLAN["caps"]["output_bytes"], "CUSTODY_TOTAL")
    pin = api.blob("custody.json", raw)
    tree = [{"path": r["storage_path"], "mode": "100644", "type": "blob", "sha": r["identity"]["git_blob"]}
            for r in rows]
    tree.append({"path": "custody.json", "mode": "100644", "type": "blob", "sha": pin["git_blob"]})
    expected = tree_sha(tree)
    value, _ = api.json_call("tree-post", "tree_post", "POST", API_ROOT + "/git/trees", {"tree": tree}, 201, 131072)
    need(value.get("sha") == expected, "TREE_POST_IDENTITY")
    value, _ = api.json_call("tree-get", "tree_get", "GET", API_ROOT + "/git/trees/" + expected, cap=131072)
    observed = [{"path": x["path"], "mode": x["mode"], "type": x["type"], "sha": x["sha"]} for x in value.get("tree", [])]
    need(value.get("sha") == expected and value.get("truncated") is False and
         sorted(observed, key=lambda x:x["path"]) == sorted(tree, key=lambda x:x["path"]) and
         tree_sha(observed) == expected, "WHOLE_TREE_READBACK")
    print("reader_custody_complete=" + json.dumps({"manifest": pin, "tree": expected,
          "outputs": len(rows), "counts": api.counts, "data_status": capture["status"]},
          separators=(",", ":")), flush=True)
    return pin

def fixture_zip(items):
    output = io.BytesIO()
    with zipfile.ZipFile(output, "w", compression=zipfile.ZIP_STORED) as archive:
        for name, body in items:
            archive.writestr(name, body)
    return output.getvalue()

class ReaderTests(unittest.TestCase):
    def test_01_whole_member_crc_and_identity(self):
        members, inventory = scan_zip(fixture_zip([("result.json", b"{}")]), "")
        self.assertEqual(members, {"result.json": b"{}"})
        self.assertEqual(inventory["members"][0]["identity"], identity(b"{}"))
        self.assertTrue(inventory["all_members_complete_crc_hash"])
    def test_02_bad_crc_rejected(self):
        raw = bytearray(fixture_zip([("result.json", b"unique-payload")]))
        at = bytes(raw).index(b"unique-payload")
        raw[at] ^= 1
        with self.assertRaises((Stop, zipfile.BadZipFile)):
            scan_zip(bytes(raw), "")
    def test_03_duplicate_and_traversal_rejected(self):
        for items in ([("result.json", b"{}"), ("result.json", b"{}")],
                      [("../result.json", b"{}")], [("/result.json", b"{}")]):
            with self.subTest(items=items), self.assertRaises(Stop):
                scan_zip(fixture_zip(items), "")
    def test_04_symlink_rejected(self):
        stream = io.BytesIO()
        with zipfile.ZipFile(stream, "w") as archive:
            item = zipfile.ZipInfo("result.json")
            item.create_system = 3
            item.external_attr = (stat.S_IFLNK | 0o777) << 16
            archive.writestr(item, b"target")
        with self.assertRaises(Stop):
            scan_zip(stream.getvalue(), "")
    def test_05_member_and_total_bounds(self):
        with self.assertRaisesRegex(Stop, "ZIP_MEMBER_LIMIT"):
            scan_zip(fixture_zip([("result.json", b"x" * (2097152 + 1))]), "")
        items = [(name, b"x" * 2097152) for name in sorted(ALLOWED)[:7]]
        with self.assertRaisesRegex(Stop, "ZIP_EXPANDED_LIMIT"):
            scan_zip(fixture_zip(items), "")
    def test_06_secret_not_exported(self):
        with self.assertRaisesRegex(Stop, "SECRET_BYTES_NOT_EXPORTABLE"):
            scan_zip(fixture_zip([("result.json", b"fixture-secret")]), "fixture-secret")
        with self.assertRaises(Stop):
            no_secrets(b"https://x.blob.core.windows.net/a?sig=abc", "")
    def test_07_signed_delivery_scope(self):
        delivery_url("https://a.blob.core.windows.net/x?sig=fixture")
        for url in ("http://a.blob.core.windows.net/x", "https://evil.invalid/x",
                    "https://user@a.blob.core.windows.net/x", "https://a.blob.core.windows.net:444/x"):
            with self.subTest(url=url), self.assertRaises(Stop):
                delivery_url(url)
    def test_08_inventory_exact_census(self):
        members = {"result.json": encoded({"schema": "p196.assembly-ref-diagnostic-result.v1",
                    "plan": PLAN["original_plan"], "status": "PATCH_NOT_CONFIRMED"})}
        inv = {"schema": "p196.assembly-ref-evidence-inventory.v1",
               "enumeration_excludes_only_self": True, "max_files": 32, "max_bytes": 12582912,
               "native_execution": False, "original_ZIP_requests": 0, "original_LOG_requests": 0,
               "files_before_self": 1, "bytes_before_self": len(members["result.json"]),
               "entries": [{"path": "result.json", "identity": identity(members["result.json"])}]}
        members["inventory.json"] = encoded(inv)
        self.assertEqual(check_original(members)["original_status"], "PATCH_NOT_CONFIRMED")
        inv["entries"][0]["identity"]["bytes"] += 1
        members["inventory.json"] = encoded(inv)
        with self.assertRaisesRegex(Stop, "ORIGINAL_ENTRY_IDENTITY"):
            check_original(members)
    def test_09_duplicate_json_and_nonfinite_rejected(self):
        for raw in (b'{"x":1,"x":2}', b'{"x":NaN}'):
            with self.assertRaises(Stop):
                strict_json(raw)
    def test_10_budget_and_claim_fail_closed(self):
        api = object.__new__(API)
        api.used, api.counts, api.claimed = set(), {"zip": 0, "delivery": 0, "claim_create": 0}, False
        with self.assertRaisesRegex(Stop, "NO_DURABLE_EXCLUSIVE_CLAIM"):
            api.reserve("zip", "zip")
        self.assertEqual(api.counts["zip"], 0)
        api.claimed = True
        api.reserve("zip", "zip")
        with self.assertRaisesRegex(Stop, "REQUEST_BUDGET_OR_DUPLICATE"):
            api.reserve("zip-again", "zip")
        api.reserve("claim", "claim_create")
        with self.assertRaisesRegex(Stop, "REQUEST_BUDGET_OR_DUPLICATE"):
            api.reserve("claim-again", "claim_create")
        # Actual claim-body races: no network or Git operation occurs.
        for occupied, create_ok, readback_ok in ((True, False, False),
                                                 (False, False, False),
                                                 (False, True, False),
                                                 (False, True, True)):
            owner = object.__new__(API)
            owner.claimed = False
            owner.request = lambda *a, **k: (200 if occupied else 404, b"{}", None)
            def fake_json(label, *a, **k):
                if label == "claim-create" and not create_ok:
                    raise Stop("HTTP_STATUS_claim-create")
                sha = "a" * 40 if label == "claim-create" or readback_ok else "b" * 40
                return {"ref": PLAN["claim_ref"], "object": {"type": "commit", "sha": sha}}, b"{}"
            owner.json_call = fake_json
            with mock.patch.dict(os.environ, {"GITHUB_SHA": "a" * 40}):
                if not occupied and create_ok and readback_ok:
                    owner.claim()
                    self.assertTrue(owner.claimed)
                else:
                    with self.assertRaises(Stop):
                        owner.claim()
                    self.assertFalse(owner.claimed)

def run_fixtures():
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(ReaderTests)
    names = [test._testMethodName for test in suite]
    need(names == list(FIXTURE_NAMES), "FIXTURE_NAME_SET")
    stream, stdout = io.StringIO(), io.StringIO()
    started = time.monotonic()
    with mock.patch.object(urllib.request.OpenerDirector, "open",
                           side_effect=AssertionError("FIXTURE_NETWORK_FORBIDDEN")):
        with contextlib.redirect_stdout(stdout), contextlib.redirect_stderr(stream):
            result = unittest.TextTestRunner(stream=stream, verbosity=2).run(suite)
    elapsed = time.monotonic() - started
    out, err = stdout.getvalue().encode("utf-8"), stream.getvalue().encode("utf-8")
    need(len(out) <= 65536 and len(err) <= 65536 and elapsed <= PLAN["caps"]["fixture_seconds"],
         "FIXTURE_CAPTURE_OR_TIME_BOUND")
    receipt = {"method_names": names, "tests_run": result.testsRun, "errors": len(result.errors),
               "failures": len(result.failures), "skips": len(result.skipped),
               "expected_failures": len(result.expectedFailures), "unexpected_successes": len(result.unexpectedSuccesses),
               "elapsed_seconds": elapsed, "stdout": out.decode("utf-8"), "stderr": err.decode("utf-8"),
               "stdout_identity": identity(out), "stderr_identity": identity(err), "network_permitted": False}
    receipt["passed"] = (result.testsRun == 10 and result.wasSuccessful() and not result.skipped and
                         not result.expectedFailures and not result.unexpectedSuccesses)
    return receipt

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--control", required=True)
    parser.add_argument("--event", required=True)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CPU, (60, 65))
    resource.setrlimit(resource.RLIMIT_AS, (536870912, 536870912))
    resource.setrlimit(resource.RLIMIT_STACK, (67108864, 67108864))
    resource.setrlimit(resource.RLIMIT_FSIZE, (2097152, 2097152))
    resource.setrlimit(resource.RLIMIT_NOFILE, (64, 64))
    def interrupted(signum, _frame):
        raise Stop("PROCESS_SIGNAL_" + str(signum))
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    signal.signal(signal.SIGALRM, interrupted)
    signal.setitimer(signal.ITIMER_REAL, PLAN["caps"]["total_wall_seconds"])
    started = time.monotonic()
    token = os.environ.pop("READER_TOKEN", "")
    api, original, safe_zip = None, None, None
    outputs = {}
    capture = {"schema": "p196.publisher-reader.capture.v1", "status": "NOT_ADMITTED",
               "member_execution": False, "native_acceptance": False, "canonical_change": False,
               "original_log_requests": 0, "source_unchanged": False, "limits": PLAN["caps"]}
    try:
        need(token and len(token) <= 1024, "TOKEN_REQUIRED")
        program = read_regular(__file__, 131072)
        control_raw = read_regular(args.control, 262144)
        control = strict_json(control_raw)
        event = strict_json(read_regular(args.event, 2097152))
        grant = validate_controls(control, event, os.environ, program,
                                   datetime.datetime.now(datetime.timezone.utc))
        api = API(token, grant, started)
        outputs["reader/control.json"] = control_raw
        capture["helper_identity"], capture["control_identity"] = identity(program), identity(control_raw)
        fixture = run_fixtures()
        outputs["reader/fixtures.json"] = encoded(fixture)
        need(fixture["passed"], "READER_FIXTURES_FAILED")
        api.claim()
        api.fresh_metadata(outputs)
        need(read_regular(__file__, 131072) == program and
             read_regular(args.control, 262144) == control_raw, "SOURCE_CHANGED_BEFORE_ORIGINAL")
        original = api.download()
        members, inventory = scan_zip(original, token)
        safe_zip = original
        outputs["archive/original.zip.base64"] = base64.b64encode(original) + b"\n"
        for name, raw in members.items():
            outputs["original/" + name] = raw
        outputs["reader/member-inventory.json"] = encoded(inventory)
        capture["original_evidence"] = check_original(members)
        capture["status"] = "COMPLETE_ORIGINAL_ARTIFACT_DATA_ONLY"
    except BaseException as exc:
        capture["error"] = str(exc) if isinstance(exc, Stop) else type(exc).__name__
        capture["status"] = "DATA_CUSTODY_FAILED"
    finally:
        if api is not None:
            try:
                capture["source_unchanged"] = (read_regular(__file__, 131072) == program and
                                               read_regular(args.control, 262144) == control_raw)
                need(capture["source_unchanged"], "SOURCE_CHANGED_AFTER_WORK")
                publish_outputs(api, outputs, capture)
            except BaseException as exc:
                code = str(exc) if isinstance(exc, Stop) else type(exc).__name__
                print("reader_publication_failed=" + code, flush=True)
                if safe_zip is not None:
                    encoded_zip = base64.b64encode(safe_zip).decode("ascii")
                    print("reader_fallback_zip_begin=" + json.dumps({"identity": identity(safe_zip),
                          "base64_characters": len(encoded_zip), "chunk_characters": 3072,
                          "complete_sanitized_archive": True}, separators=(",", ":")), flush=True)
                    for offset in range(0, len(encoded_zip), 3072):
                        print("reader_fallback_zip_chunk=" + json.dumps({"offset": offset,
                              "base64": encoded_zip[offset:offset+3072]}, separators=(",", ":")), flush=True)
                    print("reader_fallback_zip_end=" + identity(safe_zip)["sha256"], flush=True)
                capture["status"] = "DATA_PUBLICATION_FAILED"
            api.token = ""
        signal.setitimer(signal.ITIMER_REAL, 0)
    print("reader_final_status=" + capture["status"], flush=True)
    return 0 if capture["status"] == "COMPLETE_ORIGINAL_ARTIFACT_DATA_ONLY" else 1

if __name__ == "__main__":
    raise SystemExit(main())
