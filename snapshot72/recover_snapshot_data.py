#!/usr/bin/env python3
"""Once-only original snapshot acquisition and creation-only DATA custody.

The retained original ZIP is always-uploaded on publication failure. This
program neither calls the guarded native consumer nor issues Root snapshot DATA.
"""
from __future__ import annotations
import argparse
import base64
import datetime
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import signal
import stat
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

sys.path.insert(0, str(Path(__file__).resolve().parent))
from inspect_snapshot_data import D, inspect_data
from snapshot_zip import extract_exact, represent_zip, file_identity

HERE = Path(__file__).resolve().parent
CONFIG_RAW = D.read_file(HERE / "configuration.json", 1024 * 1024)
CONFIG = D.parse(CONFIG_RAW)
LIMITS = CONFIG["limits"]
TARGET = CONFIG["original"]
API = "https://api.github.com/repos/" + CONFIG["repository"]
ARTIFACT_URL = API + "/actions/artifacts/" + str(TARGET["artifact_id"])
ZIP_URL = ARTIFACT_URL + "/zip"
BLOB_URL, TREE_URL, COMMIT_URL, REF_URL = (API + "/git/" + n for n in ("blobs", "trees", "commits", "refs"))
DOWNLOAD_SUFFIXES = (".blob.core.windows.net", ".actions.githubusercontent.com")
SCHEMA = "p196.strong-snapshot-original-recovery"
CHUNK = 1024 * 1024


def need(value, label):
    if not value:
        raise ValueError(label)


def same(a, b):
    return D.canonical(a) == D.canonical(b)


def timestamp(value):
    need(type(value) is str and re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}Z", value),
         "EXACT_UTC_TIMESTAMP")
    return datetime.datetime.strptime(value, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=datetime.timezone.utc).timestamp()


def sha(value):
    need(type(value) is str and re.fullmatch(r"[0-9a-f]{40}", value) and value != "0" * 40, "EXACT_GIT_SHA")
    return value


def tuple_scope(value):
    need(type(value) is dict and set(value) == {"commit", "tree"}, "EXACT_COMMIT_TREE")
    for v in value.values():
        sha(v)
    return value


def source_scope(source_raw, source_pin, root):
    need(D.identity(source_raw) == source_pin, "WHOLE_CURRENT_ROOT_SOURCE")
    source = D.parse(source_raw)
    need(source.get("schema") == SCHEMA + ".Root-SOURCE.v1"
         and source.get("status") == "ROOT_REVIEWED_DATA_ONLY_RECOVERY_SOURCE"
         and source.get("owner_agent_id") == "879"
         and same(source.get("configuration"), D.identity(CONFIG_RAW))
         and same(source.get("original"), TARGET)
         and source.get("native_acceptance") is False
         and source.get("current_ownership") is None, "CURRENT_ROOT_SOURCE_SCOPE")
    D.pin(source["SOURCE"], 16 * 1024 * 1024)
    expected = source["files"]
    need(type(expected) is dict and 8 <= len(expected) <= 40
         and set(expected) == {str(p.relative_to(root)).replace(os.sep, "/")
                              for p in root.rglob("*") if p.is_file() and
                              p.name not in ("Root-SOURCE.json", "Root-INPUT.json")}, "EXACT_BUNDLE_FILE_DOMAIN")
    for name, pin in expected.items():
        D.safe_path(name)
        D.pin(pin, 16 * 1024 * 1024)
        need(D.identity(D.read_file(root / name, 16 * 1024 * 1024)) == pin, "WHOLE_PROGRAM_OR_FIXED_INPUT")
    return source


def input_scope(raw, expected, source_pin, now):
    need(D.identity(raw) == expected, "WHOLE_CURRENT_ROOT_INPUT")
    x = D.parse(raw)
    need(x.get("schema") == SCHEMA + ".Root-INPUT.v1"
         and x.get("status") == "ROOT_AUTHORIZED_SINGLE_DATA_RECOVERY_AND_NEW_REF"
         and x.get("owner_agent_id") == "879"
         and same(x.get("source_approval"), source_pin)
         and same(x.get("configuration"), D.identity(CONFIG_RAW))
         and same(x.get("original"), TARGET)
         and x.get("current_ownership") is None
         and x.get("native_input_authority") is None and x.get("native_acceptance") is False,
         "ROOT_INPUT_DATA_ONLY_SCOPE")
    tuple_scope(x["activation_parent"])
    need(x.get("activation_ref") == "refs/heads/main"
         and type(x.get("actor_id")) is str and re.fullmatch(r"[1-9][0-9]{0,19}", x["actor_id"])
         and type(x.get("actor")) is str and re.fullmatch(r"[A-Za-z0-9-]{1,80}", x["actor"]),
         "ROOT_SELECTED_ACTIVATION")
    grant = x.get("acquisition")
    need(type(grant) is dict and grant.get("schema") == SCHEMA + ".acquisition-authority.v1"
         and grant.get("artifact_metadata_gets") == 1
         and type(grant.get("artifact_metadata_gets")) is int
         and type(grant.get("original_ZIP_gets")) is int and grant["original_ZIP_gets"] == 1
         and type(grant.get("signed_storage_gets")) is int and grant["signed_storage_gets"] == 1
         and grant.get("automatic_retry") is False
         and grant.get("original_prior_requests") == 0
         and type(grant.get("original_prior_requests")) is int
         and grant.get("native_execution") is False,
         "EXACT_ONCE_ACQUISITION_AUTHORITY")
    begin, end = timestamp(grant["not_before"]), timestamp(grant["expires"])
    need(begin <= now < end and 0 < end - begin <= 4 * 3600, "FINITE_CURRENT_ACQUISITION_WINDOW")
    pub = x.get("publication")
    need(type(pub) is dict and pub.get("schema") == SCHEMA + ".publication-authority.v1"
         and pub.get("expected_ref") is None
         and pub.get("mode") == "CREATE_NEW_REF_ONLY"
         and type(pub.get("ref")) is str
         and re.fullmatch(r"refs/heads/organization/strong-snapshot-data-[a-z0-9][a-z0-9-]{0,100}", pub["ref"])
         and type(pub.get("ordered_parents")) is list and len(pub["ordered_parents"]) == 1,
         "ONE_NEW_ROOT_SELECTED_CUSTODY_REF")
    tuple_scope(pub["ordered_parents"][0])
    actor = pub.get("author")
    need(type(actor) is dict and set(actor) == {"name", "email", "date"}
         and re.fullmatch(r"[A-Za-z0-9 ._-]{1,100}", actor["name"])
         and re.fullmatch(r"[A-Za-z0-9._+-]{1,80}@[A-Za-z0-9.-]{1,100}", actor["email"]),
         "EXACT_CUSTODY_COMMIT_AUTHOR")
    timestamp(actor["date"])
    need(type(pub.get("message")) is str and 1 <= len(pub["message"]) <= 1000
         and pub["message"].isascii() and "\0" not in pub["message"]
         and "18310324554" in pub["message"] and "DATA" in pub["message"], "EXACT_DATA_COMMIT_MESSAGE")
    return x


def event_scope(x, event, env):
    need(env.get("GITHUB_EVENT_NAME") == "push" and env.get("GITHUB_RUN_ATTEMPT") == "1"
         and env.get("GITHUB_REF") == x["activation_ref"] and env.get("GITHUB_JOB") == "recover"
         and env.get("GITHUB_REPOSITORY") == CONFIG["repository"]
         and env.get("GITHUB_REPOSITORY_ID") == str(CONFIG["repository_id"])
         and env.get("GITHUB_REPOSITORY_OWNER_ID") == str(CONFIG["repository_owner_id"])
         and env.get("GITHUB_ACTOR") == x["actor"] and env.get("GITHUB_ACTOR_ID") == x["actor_id"]
         and env.get("GITHUB_WORKFLOW") == CONFIG["workflow_name"]
         and env.get("GITHUB_WORKFLOW_SHA") == env.get("GITHUB_SHA")
         and env.get("GITHUB_WORKFLOW_REF") == CONFIG["repository"] + "/" + CONFIG["workflow_path"] + "@" + x["activation_ref"],
         "CURRENT_REVIEWED_WORKFLOW_EVENT")
    head = sha(env.get("GITHUB_SHA"))
    run = env.get("GITHUB_RUN_ID")
    need(type(run) is str and re.fullmatch(r"[1-9][0-9]{0,19}", run)
         and run != str(TARGET["run_id"]) and head != TARGET["head"]
         and head != x["activation_parent"]["commit"], "DISTINCT_CURRENT_RECOVERY_ATTEMPT")
    need(event.get("before") == x["activation_parent"]["commit"]
         and event.get("after") == head and event.get("ref") == x["activation_ref"]
         and event.get("deleted") is False and event.get("forced") is False
         and event.get("created") is False
         and event.get("repository", {}).get("full_name") == CONFIG["repository"]
         and event.get("repository", {}).get("id") == CONFIG["repository_id"]
         and event.get("sender", {}).get("id") == int(x["actor_id"]), "EXACT_ACTIVATION_PARENT_EVENT")
    return {"run_id": int(run), "attempt": 1, "head": head, "job": "recover",
            "workflow": env["GITHUB_WORKFLOW"], "activation_parent": x["activation_parent"]}


def fixed_inputs(root):
    names = {"capture.json": "capture", "Root-failure-DATA.json": "accepted_failure_DATA",
             "independent-failure-DATA.json": "independent_failure_DATA",
             "original-native-authority.json": "historical_native_authority",
             "original-canonical.json": "canonical_failure"}
    out = {}
    for name, role in names.items():
        raw = D.read_file(root / name, 1024 * 1024)
        need(D.identity(raw) == CONFIG[role], "FIXED_ORIGINAL_RECORD_IDENTITY")
        out[name] = raw
    capture, failure = D.parse(out["capture.json"]), D.parse(out["Root-failure-DATA.json"])
    need(capture["artifact_name"] == TARGET["artifact_name"]
         and capture["producer"]["GITHUB_RUN_ID"] == str(TARGET["run_id"])
         and capture["producer"]["GITHUB_SHA"] == TARGET["head"]
         and capture["authority"] == CONFIG["historical_native_authority"]
         and capture["member_count"] == CONFIG["expected"]["members"]
         and capture["member_bytes"] == CONFIG["expected"]["member_bytes"]
         and len(capture["parts"]) == CONFIG["expected"]["parts"]
         and capture["compressed"] == CONFIG["expected"]["compressed"]
         and capture["snapshot_index"] == CONFIG["expected"]["index"]
         and capture["snapshot_manifest"] == CONFIG["expected"]["manifest"],
         "EXACT_FIXED_CAPTURE")
    need(failure.get("schema") == "p196.root-native-failure-original-DATA-custody.v1"
         and failure.get("status") == "ACCEPTED_COMPLETE_FAILED_ATTEMPT_DATA_ONLY"
         and failure["saved_build"]["capture"] == CONFIG["capture"]
         and failure["saved_build"]["artifact_id"] == TARGET["artifact_id"]
         and failure["native_failure"]["phase"] == CONFIG["canonical_failure"]
         and failure.get("current_native_acceptance") is False
         and failure.get("full_replay_acceptance") is False, "ACCEPTED_FAILED_ORIGINAL_PROVENANCE")
    return out, capture


def verify_artifact(value):
    run = value.get("workflow_run", {})
    need(type(value.get("id")) is int and value["id"] == TARGET["artifact_id"]
         and value.get("name") == TARGET["artifact_name"]
         and type(value.get("size_in_bytes")) is int and value["size_in_bytes"] == TARGET["archive"]["bytes"]
         and value.get("expired") is False and value.get("digest") == "sha256:" + TARGET["archive"]["sha256"]
         and value.get("url") == ARTIFACT_URL and value.get("archive_download_url") == ZIP_URL
         and run.get("id") == TARGET["run_id"] and type(run.get("id")) is int
         and run.get("head_sha") == TARGET["head"] and run.get("head_branch") == "main"
         and run.get("repository_id") == CONFIG["repository_id"]
         and run.get("head_repository_id") == CONFIG["repository_id"], "EXACT_ORIGINAL_ARTIFACT_METADATA")
    return value


def delivery_url(value):
    need(type(value) is str and 0 < len(value) <= 16384 and not any(ord(c) < 33 for c in value),
         "BOUNDED_SIGNED_URL")
    p = urllib.parse.urlsplit(value)
    need(p.scheme == "https" and p.port in (None, 443) and not p.username and not p.password
         and not p.fragment and p.hostname and re.fullmatch(r"[a-z0-9.-]+", p.hostname)
         and any(p.hostname.endswith(s) and p.hostname != s[1:] for s in DOWNLOAD_SUFFIXES),
         "APPROVED_SIGNED_STORAGE_ORIGIN")
    return value


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


class SecretScan:
    def __init__(self, token):
        self.needles = (token.encode("utf-8"), base64.b64encode(token.encode("utf-8")))
        self.tail = b""

    def update(self, block):
        whole = self.tail + block
        need(all(x not in whole for x in self.needles), "CREDENTIAL_NOT_IN_EVIDENCE")
        self.tail = whole[-max(map(len, self.needles)):]


def safe_error(exc):
    value = str(exc) if isinstance(exc, ValueError) else ""
    return value if re.fullmatch(r"[A-Z][A-Z0-9_]{0,120}", value) else type(exc).__name__.upper() + "_FAILURE"


def tree_sha(rows):
    ordered = sorted(rows, key=lambda r: (r["path"] + ("/" if r["type"] == "tree" else "")).encode("utf-8"))
    raw = b"".join((("40000" if r["type"] == "tree" else r["mode"]) + " " + r["path"]).encode("utf-8")
                   + b"\0" + bytes.fromhex(r["sha"]) for r in ordered)
    return hashlib.sha1(b"tree " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def tree_rows(provider, expected, expected_sha):
    need(provider.get("sha") == expected_sha and provider.get("truncated") is False,
         "COMPLETE_TREE_PROVIDER")
    rows = provider.get("tree")
    need(type(rows) is list and len(rows) == len(expected), "EXACT_TREE_LENGTH")
    actual = [{k: r[k] for k in ("path", "mode", "type", "sha")} for r in rows]
    need(sorted(actual, key=lambda r: r["path"]) == sorted(expected, key=lambda r: r["path"])
         and tree_sha(actual) == expected_sha, "WHOLE_TYPED_TREE_FORWARD_INVERSE")
    sizes = {r["path"]: r.get("size") for r in rows if r["type"] == "blob"}
    return sizes


def check_reports(old_raw, new_raw, helper_pin, tests_pin):
    old = D.validate_cases(D.parse(old_raw))
    new = D.parse(new_raw)
    need(new.get("schema") == SCHEMA + ".owned-tests.v1" and new.get("status") == "PASS"
         and new.get("expected") == 40 and new.get("run") == 40 and new.get("failed") == 0
         and new.get("skipped") == 0 and new.get("exact_case_domain") is True
         and new.get("original_endpoint_requests") == 0 and new.get("network_requests") == 0
         and new.get("native_execution") is False and new.get("native_acceptance") is False
         and same(new.get("helper"), helper_pin) and same(new.get("tests"), tests_pin),
         "ALL_CURRENT_40_RECEIVER_CASES")
    need(all(type(new.get(k)) is int for k in ("expected", "run", "failed", "skipped", "original_endpoint_requests", "network_requests")),
         "INTEGER_CURRENT_CASE_COUNTS")
    cases = new.get("cases")
    need(type(cases) is list and len(cases) == 40
         and all(type(r) is dict and set(r) == {"name", "status"} and r["status"] == "PASS"
                 and re.fullmatch(r"test[0-9]{2}_[a-z0-9_]+", r["name"]) for r in cases)
         and sorted(int(r["name"][4:6]) for r in cases) == list(range(1, 41)),
         "EXACT_40_CASE_DOMAIN")
    return {"old_reader": D.identity(old_raw), "current_receiver": D.identity(new_raw),
            "old_cases": 32, "new_cases": 40, "total": 72, "native_acceptance": False}


class Network:
    def __init__(self, token, output, control, opener=None, clock=time.monotonic, sleeper=time.sleep):
        need(type(token) is str and 20 <= len(token) <= 4096 and not any(ord(c) < 33 for c in token),
             "BOUNDED_CREDENTIAL")
        self.token, self.output, self.control = token, Path(output), control
        self.clock, self.sleeper = clock, sleeper
        self.started = clock()
        self.deadline = self.started + LIMITS["wall_seconds"]
        self.opener = opener or urllib.request.build_opener(NoRedirect())
        self.counts = {k: 0 for k in ("requests", "sent_bytes", "received_bytes", "artifact_metadata",
                                    "zip_redirect", "storage", "parent_commit", "parent_tree", "ref_absence",
                                    "blob_posts", "blob_gets", "tree_posts", "tree_gets", "commit_posts",
                                    "commit_gets", "ref_posts", "ref_readback")}
        self.journal_path = self.output / "http-journal.jsonl"
        self.last_post = None
        self.allowed_blobs, self.allowed_trees, self.allowed_commits = set(), set(), set()
        self.dispatched = set()

    def remaining(self):
        left = self.deadline - self.clock()
        need(left > 0, "RECOVERY_WALL_BOUND")
        need(time.time() < timestamp(self.control["acquisition"]["expires"]), "ACQUISITION_GRANT_EXPIRED")
        return left

    def journal(self, row):
        raw = D.canonical(row)
        SecretScan(self.token).update(raw)
        fd = os.open(self.journal_path, os.O_WRONLY | os.O_CREAT | os.O_APPEND | os.O_NOFOLLOW, 0o600)
        try:
            with os.fdopen(fd, "ab", closefd=False) as dst:
                dst.write(raw)
                dst.flush()
                os.fsync(dst.fileno())
        finally:
            os.close(fd)

    def once(self, method, url, category, data=None):
        self.remaining()
        pub = self.control["publication"]
        parent = pub["ordered_parents"][0]
        ref_read = API + "/git/ref/" + pub["ref"][5:]
        suffix = url.rsplit("/", 1)[-1] if type(url) is str else ""
        permitted = {
            "artifact_metadata": method == "GET" and url == ARTIFACT_URL,
            "zip_redirect": method == "GET" and url == ZIP_URL,
            "storage": method == "GET" and delivery_url(url) == url if category == "storage" else False,
            "parent_commit": method == "GET" and url == COMMIT_URL + "/" + parent["commit"],
            "parent_tree": method == "GET" and url == TREE_URL + "/" + parent["tree"],
            "ref_absence": method == "GET" and url == ref_read,
            "blob_posts": method == "POST" and url == BLOB_URL,
            "blob_gets": method == "GET" and url == BLOB_URL + "/" + suffix and suffix in self.allowed_blobs,
            "tree_posts": method == "POST" and url == TREE_URL,
            "tree_gets": method == "GET" and url == TREE_URL + "/" + suffix and suffix in self.allowed_trees,
            "commit_posts": method == "POST" and url == COMMIT_URL,
            "commit_gets": method == "GET" and url == COMMIT_URL + "/" + suffix and suffix in self.allowed_commits,
            "ref_posts": method == "POST" and url == REF_URL,
            "ref_readback": method == "GET" and url == ref_read,
        }
        need(category in permitted and permitted[category]
             and (method == "GET" and data is None or method == "POST" and type(data) is bytes),
             "EXACT_REQUEST_SCOPE")
        need(self.counts[category] < LIMITS[category] and self.counts["requests"] < LIMITS["requests"],
             "FINITE_REQUEST_COUNTS")
        # A request identity is consumed before dispatch, even if its response is lost.
        key = (category, method, hashlib.sha256((url if category != "storage" else "signed-storage").encode()).hexdigest(),
               hashlib.sha256(data or b"").hexdigest())
        need(key not in self.dispatched, "NO_AUTOMATIC_REQUEST_RETRY")
        if data is not None:
            need(len(data) <= LIMITS["request_body_bytes"]
                 and self.counts["sent_bytes"] + len(data) <= LIMITS["sent_bytes"], "REQUEST_BYTE_LIMIT")
            if self.last_post is not None:
                delay = LIMITS["post_spacing_milliseconds"] / 1000 - (self.clock() - self.last_post)
                if delay > 0:
                    need(delay < self.remaining(), "POST_PACING_BOUND")
                    self.sleeper(delay)
            self.last_post = self.clock()
        authenticated = category != "storage"
        headers = {"User-Agent": "p196-strong-snapshot-data-only-v1", "Accept-Encoding": "identity"}
        if authenticated:
            headers.update({"Authorization": "Bearer " + self.token, "Accept": "application/vnd.github+json",
                            "X-GitHub-Api-Version": "2022-11-28"})
        if data is not None:
            headers["Content-Type"] = "application/json"
        self.dispatched.add(key)
        self.counts[category] += 1
        self.counts["requests"] += 1
        self.counts["sent_bytes"] += len(data or b"")
        row = {"sequence": self.counts["requests"], "category": category, "method": method,
               "authenticated": authenticated, "outcome": "DISPATCHED_RESPONSE_UNKNOWN", "status": None}
        self.journal(row)
        try:
            response = self.opener.open(urllib.request.Request(url, data=data, headers=headers, method=method),
                                        timeout=min(LIMITS["request_seconds"], self.remaining()))
        except urllib.error.HTTPError as exc:
            response = exc
        row.update(status=int(response.code), outcome="RESPONSE_RECEIVED")
        self.journal(row)
        return response, row

    def blocks(self, response, maximum):
        declared = response.headers.get("Content-Length")
        need(response.headers.get("Content-Encoding", "identity").lower() in ("", "identity"),
             "IDENTITY_HTTP_ENCODING")
        need(declared is None or re.fullmatch(r"[0-9]{1,20}", declared) and int(declared) <= maximum,
             "BOUNDED_HTTP_DECLARED_LENGTH")
        scanner, count = SecretScan(self.token), 0
        while True:
            self.remaining()
            block = response.read(min(CHUNK, maximum + 1 - count))
            if not block:
                break
            count += len(block)
            self.counts["received_bytes"] += len(block)
            need(count <= maximum and self.counts["received_bytes"] <= LIMITS["received_bytes"],
                 "HTTP_STREAM_BYTE_LIMIT")
            scanner.update(block)
            yield block
        need(declared is None or count == int(declared), "COMPLETE_DECLARED_HTTP_BODY")

    def body(self, response, row, expected, maximum):
        cap = maximum if response.code == expected else LIMITS["error_bytes"]
        raw = b"".join(self.blocks(response, cap))
        row.update(body=D.identity(raw), outcome="COMPLETE_RESPONSE_BODY")
        self.journal(row)
        need(response.code == expected, "HTTP_STATUS_REJECTED")
        return raw

    def json(self, method, url, category, expected, value=None, cap=None):
        response, row = self.once(method, url, category, None if value is None else D.canonical(value))
        try:
            raw = self.body(response, row, expected, cap or LIMITS["api_response_bytes"])
            return D.parse(raw), raw
        finally:
            response.close()

    def archive(self):
        response, row = self.once("GET", ZIP_URL, "zip_redirect")
        try:
            need(response.code == 302, "SINGLE_SIGNED_REDIRECT_REQUIRED")
            signed = delivery_url(response.headers.get("Location"))
            self.body(response, row, 302, LIMITS["error_bytes"])
        finally:
            response.close()
        response, row = self.once("GET", signed, "storage")
        try:
            need(response.code == 200, "ORIGINAL_STORAGE_STATUS")
            sha256, git, size = hashlib.sha256(), hashlib.sha1(
                b"blob " + str(TARGET["archive"]["bytes"]).encode() + b"\0"), 0
            path = self.output / "original.zip"
            fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            try:
                with os.fdopen(fd, "wb", closefd=False) as dst:
                    for block in self.blocks(response, TARGET["archive"]["bytes"]):
                        dst.write(block)
                        sha256.update(block)
                        git.update(block)
                        size += len(block)
                    dst.flush()
                    os.fsync(dst.fileno())
            finally:
                os.close(fd)
            measured = {"bytes": size, "sha256": sha256.hexdigest(), "git_blob": git.hexdigest()}
            need(size == TARGET["archive"]["bytes"] and measured["sha256"] == TARGET["archive"]["sha256"]
                 and file_identity(path) == measured, "WHOLE_ORIGINAL_ZIP_DISK_CUSTODY")
            row.update(body=measured, outcome="COMPLETE_ORIGINAL_ZIP_RETAINED")
            self.journal(row)
            D.write_new(self.output / "original-zip-receipt.json", D.canonical({
                "schema": SCHEMA + ".original-zip.v1", "artifact": TARGET, "identity": measured,
                "fsynced_before_any_Git_POST": self.counts["blob_posts"] == 0,
                "fallback_path": "original.zip", "native_acceptance": False}))
            return path, measured
        finally:
            response.close()


def preflight(network):
    pub = network.control["publication"]
    parent = pub["ordered_parents"][0]
    value, raw = network.json("GET", COMMIT_URL + "/" + parent["commit"], "parent_commit", 200,
                              cap=LIMITS["metadata_bytes"])
    need(value.get("sha") == parent["commit"] and value.get("tree", {}).get("sha") == parent["tree"],
         "EXACT_ADVERTISED_CUSTODY_PARENT")
    D.write_new(network.output / "parent-commit.json", raw)
    value, raw = network.json("GET", TREE_URL + "/" + parent["tree"], "parent_tree", 200,
                              cap=LIMITS["metadata_bytes"])
    rows = value.get("tree")
    need(type(rows) is list and len(rows) <= 1024
         and all(type(r.get("path")) is str and "/" not in r["path"]
                 and r.get("type") in ("blob", "tree", "commit")
                 and r.get("mode") in ("100644", "100755", "040000", "160000")
                 for r in rows), "COMPLETE_PARENT_ROOT_DOMAIN")
    need(value.get("sha") == parent["tree"] and value.get("truncated") is False
         and tree_sha(rows) == parent["tree"], "RAW_PARENT_TREE_IDENTITY")
    D.write_new(network.output / "parent-tree.json", raw)
    url = API + "/git/ref/" + pub["ref"][5:]
    _, raw = network.json("GET", url, "ref_absence", 404, cap=LIMITS["metadata_bytes"])
    D.write_new(network.output / "new-ref-absence.json", raw)
    return {"parent": parent, "new_ref": pub["ref"], "expected_ref": None,
            "fresh_parent_and_absence": True, "before_original_acquisition": True}


def disk_census(root):
    total, files = 0, 0
    for path in sorted(Path(root).rglob("*")):
        info = path.lstat()
        need(not stat.S_ISLNK(info.st_mode), "NO_EVIDENCE_SYMLINK")
        if stat.S_ISDIR(info.st_mode):
            continue
        need(stat.S_ISREG(info.st_mode) and 0 <= info.st_size <= LIMITS["file_bytes"],
             "BOUNDED_EVIDENCE_REGULAR_FILE")
        files += 1
        total += info.st_size
        need(files <= 1024 and total <= LIMITS["disk_bytes"], "TOTAL_EVIDENCE_DISK_BOUND")
    return {"files": files, "bytes": total}


class Publisher:
    def __init__(self, network, work):
        self.net, self.work = network, Path(work)
        self.actual_blobs, self.actual_trees = {}, []
        self.actual_commit, self.actual_ref = None, None

    def blob(self, path, expected):
        raw = D.read_file(path, LIMITS["blob_bytes"])
        need(D.identity(raw) == expected, "COMPLETE_PREPUBLICATION_BLOB")
        SecretScan(self.net.token).update(raw)
        self.net.allowed_blobs.add(expected["git_blob"])
        value, _ = self.net.json("POST", BLOB_URL, "blob_posts", 201,
                                 {"content": base64.b64encode(raw).decode("ascii"), "encoding": "base64"})
        need(value.get("sha") == expected["git_blob"], "EXACT_CREATED_BLOB")
        del raw
        value, _ = self.net.json("GET", BLOB_URL + "/" + expected["git_blob"], "blob_gets", 200)
        need(value.get("sha") == expected["git_blob"] and value.get("size") == expected["bytes"]
             and type(value.get("size")) is int and value.get("encoding") == "base64"
             and type(value.get("content")) is str, "COMPLETE_BLOB_READBACK_FIELDS")
        content = value["content"].replace("\n", "").replace("\r", "")
        raw = base64.b64decode(content.encode("ascii"), validate=True)
        need(D.identity(raw) == expected, "WHOLE_CREATED_BLOB_READBACK")
        self.actual_blobs[expected["git_blob"]] = expected
        self.net.journal({"phase": "whole_Git_blob_readback", "identity": expected})
        return expected["git_blob"]

    def tree(self, path, rows, sizes):
        expected = tree_sha(rows)
        self.net.allowed_trees.add(expected)
        value, _ = self.net.json("POST", TREE_URL, "tree_posts", 201, {"tree": rows})
        need(value.get("sha") == expected, "EXACT_CREATED_TREE")
        value, raw = self.net.json("GET", TREE_URL + "/" + expected, "tree_gets", 200,
                                   cap=LIMITS["metadata_bytes"])
        actual_sizes = tree_rows(value, rows, expected)
        need(actual_sizes == sizes, "ALL_ACTUAL_TYPED_LEAF_SIZES")
        receipt = {"path": path, "tree": expected, "expected_rows": rows,
                   "complete_provider": value, "raw_provider": D.identity(raw), "whole_inverse": True}
        D.write_new(self.net.output / ("tree-%02d.json" % len(self.actual_trees)), D.canonical(receipt))
        self.actual_trees.append(receipt)
        return expected

    def publish(self, files, catalog):
        need(catalog.get("original_zip_complete_before_mutations") is True
             and catalog.get("inner_inspection_complete") is True
             and catalog.get("Root_snapshot_DATA") is None
             and catalog.get("native_acceptance") is False, "COMPLETE_DATA_ONLY_BEFORE_PUBLICATION")
        need(type(files) is dict and 1 <= len(files) < LIMITS["wire_files"], "FINITE_CUSTODY_FILE_DOMAIN")
        identities = {}
        total = 0
        for name, path in sorted(files.items()):
            D.safe_path(name)
            need(name.isascii() and all(re.fullmatch(r"[A-Za-z0-9._-]+", x) for x in name.split("/")),
                 "CANONICAL_CUSTODY_PATH")
            measured = file_identity(path, LIMITS["blob_bytes"])
            identities[name] = measured
            total += measured["bytes"]
        need(total <= LIMITS["payload_bytes"], "COMPLETE_CUSTODY_PAYLOAD_BOUND")
        catalog = dict(catalog, files=identities, listed_file_count=len(files), listed_file_bytes=total)
        raw = D.canonical(catalog)
        need(len(raw) <= LIMITS["blob_bytes"], "BOUNDED_CATALOG")
        catalog_path = self.work / "catalog.json"
        D.write_new(catalog_path, raw)
        files = dict(files, **{"catalog.json": catalog_path})
        identities["catalog.json"] = D.identity(raw)
        unique = {}
        for name, expected in identities.items():
            if expected["git_blob"] in unique:
                need(unique[expected["git_blob"]][1] == expected, "UNIQUE_BLOB_TYPED_IDENTITY")
            else:
                unique[expected["git_blob"]] = (files[name], expected)
        need(len(unique) <= LIMITS["blob_posts"] and len(unique) <= LIMITS["blob_gets"],
             "EXACT_UNIQUE_BLOB_REQUEST_FIT")
        directories = {""}
        for name in files:
            parts = name.split("/")
            directories.update("/".join(parts[:i]) for i in range(1, len(parts)))
        need(len(directories) <= LIMITS["tree_posts"] and len(directories) <= LIMITS["tree_gets"],
             "EXACT_DIRECTORY_REQUEST_FIT")
        for path, expected in unique.values():
            self.blob(path, expected)
        trees = {}
        order = sorted(directories, key=lambda p: (-len(p.split("/")) if p else 0, p))
        for directory in order:
            prefix = directory + "/" if directory else ""
            rows, sizes = [], {}
            for name, expected in identities.items():
                if name.startswith(prefix) and "/" not in name[len(prefix):]:
                    leaf = name[len(prefix):]
                    rows.append({"path": leaf, "mode": "100644", "type": "blob", "sha": expected["git_blob"]})
                    sizes[leaf] = expected["bytes"]
            for child, tree in trees.items():
                if child.startswith(prefix) and child != directory and "/" not in child[len(prefix):]:
                    rows.append({"path": child[len(prefix):], "mode": "040000", "type": "tree", "sha": tree})
            need(rows and len({r["path"] for r in rows}) == len(rows), "COMPLETE_IMMEDIATE_TREE_DOMAIN")
            trees[directory] = self.tree(directory, rows, sizes)
        root = trees[""]
        pub = self.net.control["publication"]
        parent_shas = [x["commit"] for x in pub["ordered_parents"]]
        request = {"message": pub["message"], "tree": root, "parents": parent_shas,
                   "author": pub["author"], "committer": pub["author"]}
        value, _ = self.net.json("POST", COMMIT_URL, "commit_posts", 201, request,
                                 cap=LIMITS["metadata_bytes"])
        commit = sha(value.get("sha"))
        need(value.get("tree", {}).get("sha") == root
             and [x.get("sha") for x in value.get("parents", [])] == parent_shas
             and value.get("message") == pub["message"], "EXACT_CREATED_CUSTODY_COMMIT")
        self.net.allowed_commits.add(commit)
        actual, raw = self.net.json("GET", COMMIT_URL + "/" + commit, "commit_gets", 200,
                                    cap=LIMITS["metadata_bytes"])
        need(actual.get("sha") == commit and actual.get("tree", {}).get("sha") == root
             and [x.get("sha") for x in actual.get("parents", [])] == parent_shas
             and actual.get("author") == pub["author"] and actual.get("committer") == pub["author"]
             and actual.get("message") == pub["message"], "COMPLETE_CUSTODY_COMMIT_READBACK")
        self.actual_commit = {"commit": commit, "tree": root, "ordered_parents": parent_shas}
        D.write_new(self.net.output / "custody-commit-provider.json", raw)
        value, _ = self.net.json("POST", REF_URL, "ref_posts", 201, {"ref": pub["ref"], "sha": commit},
                                 cap=LIMITS["metadata_bytes"])
        need(value.get("ref") == pub["ref"] and value.get("object", {}).get("type") == "commit"
             and value["object"].get("sha") == commit, "NEW_REF_CREATE_ACKNOWLEDGMENT")
        value, raw = self.net.json("GET", API + "/git/ref/" + pub["ref"][5:], "ref_readback", 200,
                                   cap=LIMITS["metadata_bytes"])
        need(value.get("ref") == pub["ref"] and value.get("object", {}).get("type") == "commit"
             and value["object"].get("sha") == commit, "NEW_REF_FRESH_READBACK")
        self.actual_ref = pub["ref"]
        D.write_new(self.net.output / "custody-ref-provider.json", raw)
        result = {"schema": SCHEMA + ".publication.v1", "status": "COMPLETE_ORIGINAL_DATA_GIT_CUSTODY",
                  **self.actual_commit, "ref": pub["ref"], "expected_prior_ref": None,
                  "catalog": identities["catalog.json"], "all_files": identities,
                  "whole_blob_readbacks": self.actual_blobs,
                  "complete_directory_providers": self.actual_trees,
                  "original_retained_locally": "original.zip", "Root_snapshot_DATA": None,
                  "native_input_authority": None, "current_ownership": None,
                  "payload_execution": False, "native_acceptance": False}
        D.write_new(self.net.output / "publication.json", D.canonical(result))
        return result


def install_limits():
    resource.setrlimit(resource.RLIMIT_AS, (LIMITS["address_space_bytes"],) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (LIMITS["cpu_seconds"],) * 2)
    resource.setrlimit(resource.RLIMIT_FSIZE, (LIMITS["file_bytes"],) * 2)
    resource.setrlimit(resource.RLIMIT_NOFILE, (LIMITS["file_descriptors"],) * 2)
    signal.signal(signal.SIGALRM, lambda *_: (_ for _ in ()).throw(ValueError("RECOVERY_WALL_BOUND")))
    signal.alarm(LIMITS["wall_seconds"])



def run_inspection(directory, capture_path, capture_pin, canonical_pin, destination, evidence):
    destination, evidence = Path(destination), Path(evidence)
    argv = [sys.executable, "-I", "-B", str(HERE / "inspect_snapshot_data.py"),
            "--directory", str(directory), "--capture", str(capture_path),
            "--capture-pin", D.canonical(capture_pin).decode().strip(),
            "--canonical-pin", D.canonical(canonical_pin).decode().strip(),
            "--output", str(destination)]
    env = {"PATH": os.environ.get("PATH", "/usr/bin:/bin"), "LANG": "C.UTF-8",
           "PYTHONNOUSERSITE": "1", "PYTHONDONTWRITEBYTECODE": "1"}
    started = time.monotonic()
    status, returncode, process = "not-started", None, None
    stdout, stderr = evidence / "inspection.stdout", evidence / "inspection.stderr"
    try:
        with open(stdout, "xb") as out, open(stderr, "xb") as err:
            process = subprocess.Popen(argv, stdin=subprocess.DEVNULL, stdout=out, stderr=err,
                                       cwd=str(HERE), env=env, start_new_session=True, close_fds=True)
            try:
                returncode = process.wait(timeout=D.MAX_WALL + 15)
                status = "passed" if returncode == 0 else "failed"
            except subprocess.TimeoutExpired:
                os.killpg(process.pid, signal.SIGKILL)
                returncode = process.wait(timeout=10)
                status = "timed-out"
    finally:
        phase = {"schema": SCHEMA + ".inspection-phase.v1", "status": status, "returncode": returncode,
                 "argv": argv, "elapsed_seconds": time.monotonic() - started,
                 "child_limits": D.LIMITS, "parent_timeout_seconds": D.MAX_WALL + 15,
                 "child_environment_keys": sorted(env), "native_execution": False}
        D.write_new(evidence / "inspection-phase.json", D.canonical(phase))
    need(status == "passed" and returncode == 0, "COMPLETE_BOUNDED_DATA_INSPECTION_PROCESS")
    result = D.parse(D.read_file(destination / "result.json", 1024 * 1024))
    need(result.get("schema") == "p196.strong-snapshot-data-inspection.output.v1"
         and result.get("status") == "COMPLETE_DATA_ONLY_INSPECTION"
         and result.get("limits") == D.LIMITS and result.get("native_acceptance") is False
         and result.get("Root_snapshot_DATA") is None, "EXACT_INSPECTION_OUTPUT_BOUNDARY")
    receipt_raw = D.read_file(destination / "inspection.json", LIMITS["blob_bytes"])
    manifest = D.read_file(destination / "snapshot-manifest.json", LIMITS["blob_bytes"])
    need(D.identity(receipt_raw) == result["receipt"] and D.identity(manifest) == result["manifest"],
         "WHOLE_INSPECTION_OUTPUTS")
    receipt = D.parse(receipt_raw)
    need(receipt.get("capture") == capture_pin and receipt.get("canonical_failure") == canonical_pin
         and receipt.get("snapshot_manifest") == result["manifest"]
         and receipt.get("native_acceptance") is False and receipt.get("Root_snapshot_DATA") is None
         and receipt.get("private_restore") is False and receipt.get("compiler_policy") == D.STRONG_POLICY,
         "DATA_INSPECTION_EXACT_CALLER_JOIN")
    retained = {}
    rows = result.get("retained")
    need(type(rows) is dict and len(rows) == 9 and set(rows) == set(receipt["retained_originals"]),
         "COMPLETE_NINE_RETAINED_RECORDS")
    for ordinal, (name, row) in enumerate(sorted(rows.items())):
        need(row.get("file") == "retained-%02d.json" % ordinal
             and row.get("identity") == receipt["retained_originals"][name], "EXACT_RETAINED_RECORD_SELECTOR")
        raw = D.read_file(destination / row["file"], LIMITS["blob_bytes"])
        need(D.identity(raw) == row["identity"], "WHOLE_RETAINED_RECORD_OUTPUT")
        retained[name] = raw
    need({p.name for p in destination.iterdir()} ==
         {"inspection.json", "snapshot-manifest.json", "result.json"} | {r["file"] for r in rows.values()},
         "NO_EXTRA_INSPECTION_OUTPUT")
    return receipt, manifest, retained


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--source-pin", required=True)
    parser.add_argument("--input", type=Path, required=True)
    parser.add_argument("--input-pin", required=True)
    parser.add_argument("--old-cases", type=Path, required=True)
    parser.add_argument("--new-cases", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--work", type=Path, required=True)
    args = parser.parse_args()
    install_limits()
    need(not args.output.exists() and not args.work.exists(), "FRESH_RECOVERY_DIRECTORIES")
    args.output.mkdir(mode=0o700)
    args.work.mkdir(mode=0o700)
    D.parents_regular(args.output / "file")
    D.parents_regular(args.work / "file")
    network, publisher, publication, archive_identity, stage = None, None, None, None, "source-and-input"
    try:
        source_raw = D.read_file(args.source, 2 * 1024 * 1024)
        source_pin = D.parse(args.source_pin.encode())
        source = source_scope(source_raw, source_pin, HERE)
        input_raw = D.read_file(args.input, 1024 * 1024)
        input_pin = D.parse(args.input_pin.encode())
        control = input_scope(input_raw, input_pin, source_pin, time.time())
        context = event_scope(control, D.parse(D.read_file(Path(os.environ["GITHUB_EVENT_PATH"]), 2 * 1024 * 1024)),
                              dict(os.environ))
        originals, capture = fixed_inputs(HERE)
        old_raw = D.read_file(args.old_cases, 1024 * 1024)
        new_raw = D.read_file(args.new_cases, 1024 * 1024)
        case_receipt = check_reports(old_raw, new_raw, source["files"]["recover_snapshot_data.py"],
                                     source["files"]["test_snapshot_recovery.py"])
        need(D.parse(new_raw).get("producer") == {"run_id": str(context["run_id"]), "attempt": "1",
                                                 "head": context["head"]}, "CURRENT_SAME_JOB_CASE_REPORT")
        token = os.environ.pop("GH_TOKEN")
        network = Network(token, args.output, control)
        stage = "preflight-before-original-acquisition"
        before = preflight(network)
        stage = "one-original-metadata-request"
        value, raw = network.json("GET", ARTIFACT_URL, "artifact_metadata", 200, cap=LIMITS["metadata_bytes"])
        verify_artifact(value)
        D.write_new(args.output / "original-artifact-metadata.json", raw)
        stage = "one-original-ZIP-acquisition"
        archive, archive_identity = network.archive()
        need(network.counts["blob_posts"] == 0 and network.counts["tree_posts"] == 0
             and network.counts["commit_posts"] == 0 and network.counts["ref_posts"] == 0,
             "COMPLETE_ORIGINAL_BEFORE_ANY_GIT_MUTATION")
        stage = "complete-outer-ZIP-CRC-and-parts"
        outer = extract_exact(archive, args.work / "snapshot", capture, TARGET["archive"])
        D.write_new(args.output / "outer-inventory.json", D.canonical(outer))
        stage = "complete-inner-DATA-inspection"
        inspection, manifest_raw, retained = run_inspection(
            args.work / "snapshot", HERE / "capture.json", CONFIG["capture"], CONFIG["canonical_failure"],
            args.work / "inspection", args.output)
        need(inspection["member_count"] == CONFIG["expected"]["members"]
             and inspection["member_bytes"] == CONFIG["expected"]["member_bytes"], "ALL_ORIGINAL_MEMBERS_INSPECTED")
        stage = "exact-original-ZIP-inverse"
        layout, files = represent_zip(archive, args.work / "snapshot", args.work / "zip-representation", outer)
        records = args.work / "records"
        records.mkdir(mode=0o700)
        raw_records = {"inspection.json": D.canonical(inspection), "snapshot-manifest.json": manifest_raw,
                       "outer-inventory.json": D.canonical(outer),
                       "Root-SOURCE.json": source_raw, "Root-INPUT.json": input_raw,
                       "old-reader-cases.json": old_raw, "current-receiver-cases.json": new_raw,
                       "case-admission.json": D.canonical(case_receipt), "preflight.json": D.canonical(before)}
        raw_records.update(originals)
        for name, body in retained.items():
            raw_records["retained-" + name.replace("/", "--")] = body
        for name in ("configuration.json", "durable_build_progress.py", "inspect_snapshot_data.py",
                     "snapshot_zip.py", "recover_snapshot_data.py", "test_snapshot_recovery.py",
                     "test_durable_build_progress.py"):
            raw_records["source-" + name] = D.read_file(HERE / name, LIMITS["blob_bytes"])
        for name, body in sorted(raw_records.items()):
            D.write_new(records / name, body)
            files["records/" + name] = records / name
        del retained, raw_records
        work_census, output_census = disk_census(args.work), disk_census(args.output)
        need(work_census["bytes"] + output_census["bytes"] <= LIMITS["disk_bytes"],
             "AGGREGATE_RECOVERY_DISK_BOUND")
        need(file_identity(archive) == archive_identity, "ORIGINAL_ZIP_STILL_PRESENT_BEFORE_PUBLICATION")
        stage = "creation-only-Git-custody"
        publisher = Publisher(network, args.work)
        catalog = {"schema": SCHEMA + ".catalog.v1", "original": TARGET, "current_recovery": context,
                   "accepted_failure_DATA": CONFIG["accepted_failure_DATA"],
                   "capture": CONFIG["capture"], "original_zip": archive_identity,
                   "zip_layout": D.identity(D.read_file(args.work / "zip-representation" / "zip-layout.json", 1024 * 1024)),
                   "representation": layout["representation"], "snapshot_index": capture["snapshot_index"],
                   "snapshot_manifest": capture["snapshot_manifest"], "compressed": capture["compressed"],
                   "parts": capture["parts"], "member_count": capture["member_count"], "member_bytes": capture["member_bytes"],
                   "inspection": file_identity(records / "inspection.json", LIMITS["blob_bytes"]),
                   "original_zip_complete_before_mutations": True, "inner_inspection_complete": True,
                   "all_outer_CRC_verified": True, "exact_original_ZIP_inverse": True,
                   "Root_snapshot_DATA": None, "native_input_authority": None, "current_ownership": None,
                   "payload_execution": False, "private_restore": False, "native_acceptance": False}
        publication = publisher.publish(files, catalog)
        stage = "complete-data-only-custody"
        outcome, code = "PASS_DATA_CUSTODY_ONLY", 0
    except BaseException as exc:
        outcome, code = safe_error(exc), 1
    finally:
        signal.alarm(0)
        D.DEADLINE = None
        terminal = {"schema": SCHEMA + ".terminal.v1", "status": outcome, "exit_code": code,
                    "stage": stage, "original": TARGET, "original_ZIP": archive_identity,
                    "original_ZIP_retained_path": "original.zip",
                    "counts": network.counts if network else None,
                    "current_custody": None if publisher is None else {
                        "whole_blob_readbacks": publisher.actual_blobs,
                        "tree_count": len(publisher.actual_trees), "commit": publisher.actual_commit,
                        "new_ref": publisher.actual_ref},
                    "complete_publication": publication is not None,
                    "fallback": "always-upload complete original.zip and these evidence files; no automatic reacquisition",
                    "Root_snapshot_DATA": None, "native_input_authority": None,
                    "current_ownership": None, "payload_execution": False, "private_restore": False,
                    "native_acceptance": False}
        D.write_new(args.output / "terminal.json", D.canonical(terminal))
        print(json.dumps({"status": outcome, "stage": stage, "terminal": D.identity(D.canonical(terminal)),
                          "complete_publication": publication is not None}, sort_keys=True), flush=True)
    return code


if __name__ == "__main__":
    raise SystemExit(main())
