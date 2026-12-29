#!/usr/bin/env python3
"""One admitted nonforce update of one fixed owned review ref; no retry."""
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
import tempfile
import time
import unittest
from unittest import mock
import urllib.error
import urllib.request

PLAN = json.loads("{\"repository\":\"taco-jpg/p196-algorithm\",\"repository_id\":1417407400,\"actor_id\":128518157,\"control_branch\":\"maintenance/subject-layout-ref-publisher301\",\"control_parent\":\"682d49d01b369983335b0ed353319161e884b9f0\",\"target_ref\":\"refs/heads/maintenance/subject-layout-assembly275\",\"expected_before\":\"50e559037ac17fb49343a0d35ec6447c672e143e\",\"target_commit\":\"78147e95f45fe5cc15e26f446ab09c424e88172b\",\"target_tree\":\"73eda3b9ef4df08b368119cf554453ee7198faaf\",\"target_parents\":[\"50e559037ac17fb49343a0d35ec6447c672e143e\",\"1e1d05bc35b5827abe40bb4c1e04b8230c880ba2\"],\"parent_trees\":[\"d3fc0fddd57766e50db7229f806087be825c9bd8\",\"5d799fb807a208ab629f0ee6691975a51c5e85c8\"],\"action\":\"one-nonforce-owned-assembly-ref-update\"}")
TREE_FIXTURE = json.loads("{\"sha\":\"73eda3b9ef4df08b368119cf554453ee7198faaf\",\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/73eda3b9ef4df08b368119cf554453ee7198faaf\",\"tree\":[{\"path\":\".gitattributes\",\"mode\":\"100644\",\"type\":\"blob\",\"sha\":\"f5bbd814e78f0b5b1a056a7f1dcbda6b0a670b63\",\"size\":390,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/f5bbd814e78f0b5b1a056a7f1dcbda6b0a670b63\"},{\"path\":\".github\",\"mode\":\"040000\",\"type\":\"tree\",\"sha\":\"34bcd9700db2baaf5aadd2a5e17cd62bd0985f71\",\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/34bcd9700db2baaf5aadd2a5e17cd62bd0985f71\"},{\"path\":\".gitignore\",\"mode\":\"100644\",\"type\":\"blob\",\"sha\":\"c8d994a297e27792d2ca0b602b4811f37620389f\",\"size\":37,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/c8d994a297e27792d2ca0b602b4811f37620389f\"},{\"path\":\"AGENTS.md\",\"mode\":\"100644\",\"type\":\"blob\",\"sha\":\"e592eaaa39c430cc2a705f5cf823cef16bd6695c\",\"size\":6353,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/e592eaaa39c430cc2a705f5cf823cef16bd6695c\"},{\"path\":\"README.md\",\"mode\":\"100644\",\"type\":\"blob\",\"sha\":\"c77e76cfef1269e3fe1e278333944cc6cedcc22b\",\"size\":9018,\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/blobs/c77e76cfef1269e3fe1e278333944cc6cedcc22b\"},{\"path\":\"calculation\",\"mode\":\"040000\",\"type\":\"tree\",\"sha\":\"7384ef80a6ac641e681192162190c274e1638ec5\",\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/7384ef80a6ac641e681192162190c274e1638ec5\"},{\"path\":\"docs\",\"mode\":\"040000\",\"type\":\"tree\",\"sha\":\"d26674a28765a733d01819401839bce4b2e81e82\",\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/d26674a28765a733d01819401839bce4b2e81e82\"},{\"path\":\"lean\",\"mode\":\"040000\",\"type\":\"tree\",\"sha\":\"1886e4e0d66bd729b89814275934d113693c9836\",\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/1886e4e0d66bd729b89814275934d113693c9836\"},{\"path\":\"reports\",\"mode\":\"040000\",\"type\":\"tree\",\"sha\":\"a09ceda588495ed135eb9dfe3029e3fee4761202\",\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/a09ceda588495ed135eb9dfe3029e3fee4761202\"},{\"path\":\"reproduction\",\"mode\":\"040000\",\"type\":\"tree\",\"sha\":\"2bdfda8d5ae01977d693eba42c8321f2e187a334\",\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/2bdfda8d5ae01977d693eba42c8321f2e187a334\"},{\"path\":\"research\",\"mode\":\"040000\",\"type\":\"tree\",\"sha\":\"f2ffc88092bef52925e87e5130e9f5825c579386\",\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/f2ffc88092bef52925e87e5130e9f5825c579386\"},{\"path\":\"results\",\"mode\":\"040000\",\"type\":\"tree\",\"sha\":\"09c2e7f82f33aee4b3d27935e714f7f9f5ce96b3\",\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/09c2e7f82f33aee4b3d27935e714f7f9f5ce96b3\"},{\"path\":\"tools\",\"mode\":\"040000\",\"type\":\"tree\",\"sha\":\"f07f3daabb365493a60c8b7515199dcd82c8056d\",\"url\":\"https://api.github.com/repos/taco-jpg/p196-algorithm/git/trees/f07f3daabb365493a60c8b7515199dcd82c8056d\"}],\"truncated\":false}")
MAX_BODY = 1048576
MAX_CALLS = 7
REQUEST_SECONDS = 30
MAX_EVIDENCE_BYTES = 12582912
MAX_EVIDENCE_FILES = 32
FIXTURE_SECONDS = 15
FIXTURE_STREAM_BYTES = 262144
WORKFLOW_PATH = ".github/workflows/subject-layout-ref-publisher.yml"
API_ORIGIN = "https://api.github.com"
PREFIX = "/repos/" + PLAN["repository"] + "/git/"
REF_PATH = PREFIX + "ref/" + PLAN["target_ref"].removeprefix("refs/")
PATCH_PATH = PREFIX + "refs/" + PLAN["target_ref"].removeprefix("refs/")
REQUESTS = {
    "target-commit": ("GET", PREFIX + "commits/" + PLAN["target_commit"]),
    "target-tree": ("GET", PREFIX + "trees/" + PLAN["target_tree"]),
    "first-parent": ("GET", PREFIX + "commits/" + PLAN["target_parents"][0]),
    "second-parent": ("GET", PREFIX + "commits/" + PLAN["target_parents"][1]),
    "before-ref": ("GET", REF_PATH),
    "patch-ref": ("PATCH", PATCH_PATH),
    "final-ref": ("GET", REF_PATH),
}
PATCH_BYTES = (json.dumps({"sha": PLAN["target_commit"], "force": False},
                         separators=(",", ":")) + "\n").encode("ascii")
FIXTURE_NAMES = (
    "test_01_success_one_patch_and_two_ref_reads",
    "test_02_stale_head_blocks_patch_and_keeps_final_read",
    "test_03_wrong_target_tree_blocks_patch",
    "test_04_wrong_parent_order_blocks_patch",
    "test_05_wrong_parent_tree_blocks_patch",
    "test_06_http_failure_is_not_retried",
    "test_07_transport_unknown_keeps_observed_target_separate",
    "test_08_final_read_failure_is_failure",
    "test_09_prepatch_failure_still_reads_final",
    "test_10_expiry_before_patch_blocks_patch",
    "test_11_duplicate_json_keys_reject",
    "test_12_body_limit_preserves_bounded_prefix",
    "test_13_redirect_and_secret_body_fail_closed",
    "test_14_duplicate_patch_is_rejected_before_open",
)

class Stop(RuntimeError):
    pass

def need(ok, code):
    if not ok:
        raise Stop(code)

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

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") +
                                    b"\0" + raw).hexdigest()}

def valid_pin(value):
    return (type(value) is dict and set(value) == {"bytes", "sha256", "git_blob"}
            and type(value["bytes"]) is int and 0 < value["bytes"] <= 4194304
            and type(value["sha256"]) is str
            and re.fullmatch(r"[0-9a-f]{64}", value["sha256"]) is not None
            and type(value["git_blob"]) is str
            and re.fullmatch(r"[0-9a-f]{40}", value["git_blob"]) is not None)

def read_regular(path, cap):
    path = Path(path)
    mode = path.lstat().st_mode
    need(stat.S_ISREG(mode) and not path.is_symlink(), "REGULAR_FILE_REQUIRED")
    with path.open("rb") as stream:
        raw = stream.read(cap + 1)
    need(len(raw) <= cap, "INPUT_FILE_LIMIT")
    return raw

def selected_document(record, schema):
    need(type(record) is dict and set(record) == {"identity", "raw"}, "DOCUMENT_RECORD")
    need(type(record["raw"]) is str and valid_pin(record["identity"]), "DOCUMENT_PIN")
    raw = record["raw"].encode("utf-8")
    need(identity(raw) == record["identity"], "DOCUMENT_IDENTITY")
    doc = strict_json(raw)
    need(doc.get("schema") == schema and doc.get("issuer_agent") == 301,
         "DOCUMENT_SCHEMA_OR_ISSUER")
    return doc

def instant(value):
    need(type(value) is str and re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", value),
         "UTC_FORMAT")
    return datetime.datetime.strptime(value, "%Y-%m-%dT%H:%M:%SZ").replace(
        tzinfo=datetime.timezone.utc)

def authority_live(grant, now):
    start, finish = instant(grant["issued_at_utc"]), instant(grant["expires_at_utc"])
    need(0 < (finish-start).total_seconds() <= 900, "GRANT_DURATION")
    need(start <= now < finish, "GRANT_NOT_CURRENT")

def validate_controls(control, event, env, program_raw, now):
    need(type(control) is dict and control.get("schema") == "p196.assembly-ref-control.v1",
         "CONTROL_SCHEMA")
    need(control.get("disabled") is False and control.get("plan") == PLAN,
         "DISABLED_OR_CHANGED_PLAN")
    need(control.get("helper_identity") == identity(program_raw), "HELPER_IDENTITY")
    source = selected_document(control.get("Root_SOURCE"), "p196.assembly-ref-source-approval.v1")
    selected = selected_document(control.get("Root_INPUT"), "p196.assembly-ref-input-approval.v1")
    grant = selected_document(control.get("Root_AUTHORITY"), "p196.assembly-ref-authority.v1")
    need(source.get("decision") == "APPROVED_CURRENT_SOURCE" and
         source.get("plan") == PLAN and source.get("helper_identity") == control["helper_identity"]
         and valid_pin(source.get("source_packet")), "SOURCE_APPROVAL_SCOPE")
    need(selected.get("decision") == "APPROVED_CURRENT_INPUT" and
         selected.get("plan") == PLAN and
         selected.get("Root_SOURCE_identity") == control["Root_SOURCE"]["identity"],
         "INPUT_APPROVAL_SCOPE")
    need(type(selected.get("target_metadata")) is dict and
         set(selected["target_metadata"]) == {"target-commit", "target-tree",
                                                "first-parent", "second-parent"} and
         all(valid_pin(x) for x in selected["target_metadata"].values()),
         "INPUT_METADATA_PINS")
    need(grant.get("decision") == "AUTHORIZE_ONCE" and grant.get("plan") == PLAN and
         grant.get("Root_SOURCE_identity") == control["Root_SOURCE"]["identity"] and
         grant.get("Root_INPUT_identity") == control["Root_INPUT"]["identity"] and
         grant.get("max_activations") == 1 and grant.get("max_patch_attempts") == 1 and
         grant.get("max_api_requests") == MAX_CALLS and grant.get("exclusive_writer") is True
         and grant.get("automatic_retry") is False and grant.get("force") is False,
         "AUTHORITY_SCOPE")
    ownership = grant.get("ownership")
    need(type(ownership) is dict and ownership.get("owner_agent") == 301 and
         ownership == selected.get("ownership") and
         all(type(ownership.get(k)) is int and ownership[k] > 0
             for k in ("assembly_fence", "transport_fence", "organization_fence")) and
         type(ownership.get("receipt_identities")) is list and
         len(ownership["receipt_identities"]) == 3 and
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
    need(event.get("created") is False and event.get("deleted") is False and
         event.get("forced") is False and event.get("before") == PLAN["control_parent"] and
         event.get("after") == sha and event.get("ref") == env["GITHUB_REF"] and
         event.get("repository", {}).get("id") == PLAN["repository_id"] and
         event.get("repository", {}).get("full_name") == PLAN["repository"] and
         event.get("sender", {}).get("id") == PLAN["actor_id"], "EVENT_SCOPE")
    return grant

def raw_tree_sha(rows):
    need(type(rows) is list and len(rows) <= 256, "ROOT_TREE_ENTRY_LIMIT")
    seen, chunks = set(), []
    for row in sorted(rows, key=lambda x: (x["path"] + ("/" if x["type"] == "tree" else "")).encode("utf-8")):
        name, mode, kind, sha = row["path"], row["mode"], row["type"], row["sha"]
        need(type(name) is str and name not in seen and name not in ("", ".", "..") and
             "/" not in name and "\\" not in name and "\0" not in name, "ROOT_TREE_NAME")
        seen.add(name)
        need((kind == "tree" and mode == "040000") or
             (kind == "blob" and mode in ("100644", "100755", "120000")),
             "ROOT_TREE_TYPE")
        need(re.fullmatch(r"[0-9a-f]{40}", sha) is not None, "ROOT_TREE_SHA")
        chunks.append(mode.lstrip("0").encode("ascii") + b" " + name.encode("utf-8") +
                      b"\0" + bytes.fromhex(sha))
    raw = b"".join(chunks)
    return hashlib.sha1(b"tree " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()

def check_ref(value, expected):
    need(value.get("ref") == PLAN["target_ref"] and
         value.get("object", {}).get("type") == "commit" and
         value["object"].get("sha") == expected, "REF_IDENTITY")

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

class API:
    def __init__(self, token, output):
        need(type(token) is str and token and "\r" not in token and "\n" not in token,
             "TOKEN_MISSING_OR_INVALID")
        self.token, self.output = token, Path(output)
        self.used, self.records, self.patch_attempted = set(), [], False
        self.opener = urllib.request.build_opener(
            urllib.request.ProxyHandler({}), NoRedirect(),
            urllib.request.HTTPSHandler(context=ssl.create_default_context()))
        self.opener.addheaders = []

    def json(self, label):
        need(label in REQUESTS and label not in self.used and len(self.used) < MAX_CALLS,
             "REQUEST_BUDGET_OR_DUPLICATE")
        self.used.add(label)
        method, path = REQUESTS[label]
        need(path.startswith(PREFIX) and "?" not in path and "#" not in path,
             "FIXED_API_PATH")
        if method == "PATCH":
            need(label == "patch-ref" and not self.patch_attempted, "PATCH_BUDGET")
            self.patch_attempted = True
        url = API_ORIGIN + path
        req = urllib.request.Request(url, data=PATCH_BYTES if method == "PATCH" else None,
            method=method, headers={"Accept": "application/vnd.github+json",
            "Accept-Encoding": "identity", "Authorization": "Bearer " + self.token,
            "Content-Type": "application/json", "X-GitHub-Api-Version": "2026-03-10",
            "User-Agent": "p196-owned-ref-diagnostic/1"})
        record = {"label": label, "method": method, "url": url,
                  "request_body": strict_json(PATCH_BYTES) if method == "PATCH" else None,
                  "http_status": None, "headers": {}, "request_id": None,
                  "body_complete": False, "body_identity": None, "error": None}
        raw, response, started = bytearray(), None, time.monotonic()
        def alarm(_sig, _frame):
            raise Stop("REQUEST_DEADLINE")
        previous_timer = signal.getitimer(signal.ITIMER_REAL)
        previous = signal.signal(signal.SIGALRM, alarm)
        active_limit = min(REQUEST_SECONDS, previous_timer[0]) if previous_timer[0] > 0 else REQUEST_SECONDS
        signal.setitimer(signal.ITIMER_REAL, active_limit)
        try:
            try:
                response = self.opener.open(req, timeout=REQUEST_SECONDS)
            except urllib.error.HTTPError as exc:
                response = exc
            record["http_status"] = int(response.code)
            record["headers"] = {name.lower(): value for name, value in response.headers.items()
                if name.lower() in ("content-type", "content-length", "content-encoding",
                                    "date", "x-github-request-id", "x-ratelimit-remaining",
                                    "retry-after", "location")}
            record["request_id"] = response.headers.get("X-GitHub-Request-Id")
            need(response.geturl() == url, "REDIRECTED_RESPONSE")
            while True:
                part = response.read(min(65536, MAX_BODY + 1 - len(raw)))
                if not part:
                    record["body_complete"] = True
                    break
                raw.extend(part)
                if len(raw) > MAX_BODY:
                    raise Stop("RESPONSE_BODY_LIMIT")
        except Exception as exc:
            record["error"] = str(exc) if isinstance(exc, Stop) else "TRANSPORT_" + type(exc).__name__
        finally:
            signal.setitimer(signal.ITIMER_REAL, 0)
            signal.signal(signal.SIGALRM, previous)
            if previous_timer[0] > 0:
                signal.setitimer(signal.ITIMER_REAL, max(0.0001, previous_timer[0] - (time.monotonic()-started)), previous_timer[1])
            if response is not None:
                try:
                    response.close()
                except Exception:
                    record["close_error"] = True
        record["elapsed_seconds"] = round(time.monotonic()-started, 6)
        record["received_bytes"] = len(raw)
        body = bytes(raw[:MAX_BODY])
        secret = self.token.encode("utf-8")
        header_text = json.dumps(record["headers"], ensure_ascii=True).encode("utf-8")
        if secret in body or secret in header_text:
            record["body_complete"] = False
            record["error"] = "BODY_OR_HEADER_WITHHELD_SECRET_MATCH"
            record["headers"] = {}
            record["request_id"] = None
            record["withheld_identity"] = identity(body)
        else:
            name = label + ".body"
            (self.output / name).write_bytes(body)
            record["body_file"] = name
            record["body_identity"] = identity(body)
        self.records.append(record)
        (self.output / (label + ".json")).write_text(
            json.dumps(record, sort_keys=True, indent=2) + "\n", encoding="utf-8")
        need(record["error"] is None and record["body_complete"], record["error"] or "INCOMPLETE_RESPONSE")
        need(record["http_status"] == 200, "HTTP_" + str(record["http_status"]))
        parsed = strict_json(body)
        need(type(parsed) is dict, "JSON_OBJECT_REQUIRED")
        return parsed

def run_transaction(api, grant, clock):
    error, final_error, final, patch = None, None, None, None
    try:
        target = api.json("target-commit")
        need(target.get("sha") == PLAN["target_commit"] and
             target.get("tree", {}).get("sha") == PLAN["target_tree"] and
             [x.get("sha") for x in target.get("parents", [])] == PLAN["target_parents"],
             "TARGET_COMMIT_TREE_OR_PARENTS")
        tree = api.json("target-tree")
        need(tree.get("sha") == PLAN["target_tree"] and tree.get("truncated") is False and
             raw_tree_sha(tree.get("tree")) == PLAN["target_tree"], "TARGET_RAW_TREE")
        for label, sha, expected_tree in zip(("first-parent", "second-parent"),
                                             PLAN["target_parents"], PLAN["parent_trees"]):
            parent = api.json(label)
            need(parent.get("sha") == sha and parent.get("tree", {}).get("sha") == expected_tree,
                 "TARGET_PARENT_IDENTITY")
        before = api.json("before-ref")
        check_ref(before, PLAN["expected_before"])
        authority_live(grant, clock())
        patch = api.json("patch-ref")
        check_ref(patch, PLAN["target_commit"])
    except Exception as exc:
        error = str(exc) if isinstance(exc, Stop) else "UNEXPECTED_" + type(exc).__name__
    finally:
        try:
            final = api.json("final-ref")
            need(final.get("ref") == PLAN["target_ref"] and
                 final.get("object", {}).get("type") == "commit" and
                 re.fullmatch(r"[0-9a-f]{40}", final["object"].get("sha", "")),
                 "FINAL_REF_SHAPE")
        except Exception as exc:
            final_error = str(exc) if isinstance(exc, Stop) else "UNEXPECTED_" + type(exc).__name__
    observed = (final.get("object", {}).get("sha") if type(final) is dict and
                type(final.get("object")) is dict else None)
    if error is None and final_error is None and observed == PLAN["target_commit"]:
        status = "CONFIRMED_NONFORCE_UPDATE"
    elif api.patch_attempted and observed == PLAN["target_commit"]:
        status = "TARGET_OBSERVED_WITH_UNCONFIRMED_PATCH_RESULT"
    elif not api.patch_attempted:
        status = "NO_PATCH_ATTEMPTED"
    else:
        status = "PATCH_NOT_CONFIRMED"
    return {"status": status, "error": error, "final_error": final_error,
            "patch_attempted": api.patch_attempted, "observed_final_head": observed,
            "confirmed_success": status == "CONFIRMED_NONFORCE_UPDATE",
            "automatic_retry": False, "force": False}

def fixture_ref(sha):
    return {"ref": PLAN["target_ref"], "object": {"type": "commit", "sha": sha}}

class FakeAPI:
    def __init__(self, overrides=None):
        self.calls, self.patch_attempted = [], False
        self.values = {
            "target-commit": {"sha": PLAN["target_commit"], "tree": {"sha": PLAN["target_tree"]},
                              "parents": [{"sha": x} for x in PLAN["target_parents"]]},
            "target-tree": TREE_FIXTURE,
            "first-parent": {"sha": PLAN["target_parents"][0], "tree": {"sha": PLAN["parent_trees"][0]}},
            "second-parent": {"sha": PLAN["target_parents"][1], "tree": {"sha": PLAN["parent_trees"][1]}},
            "before-ref": fixture_ref(PLAN["expected_before"]),
            "patch-ref": fixture_ref(PLAN["target_commit"]),
            "final-ref": fixture_ref(PLAN["target_commit"]),
        }
        self.values.update(overrides or {})
    def json(self, label):
        self.calls.append(label)
        if label == "patch-ref":
            self.patch_attempted = True
        value = self.values[label]
        if isinstance(value, Exception):
            raise value
        return value

TEST_NOW = datetime.datetime(2026, 1, 1, tzinfo=datetime.timezone.utc)
TEST_GRANT = {"issued_at_utc": "2026-01-01T00:00:00Z", "expires_at_utc": "2026-01-01T00:10:00Z"}

class StubResponse:
    def __init__(self, data, url, code=200):
        self.data, self.url, self.code, self.headers = data, url, code, {}
    def geturl(self):
        return self.url
    def read(self, n):
        part, self.data = self.data[:n], self.data[n:]
        return part
    def close(self):
        pass

class StubOpener:
    def __init__(self, body, redirect=False):
        self.body, self.redirect, self.calls = body, redirect, 0
    def open(self, request, timeout):
        self.calls += 1
        return StubResponse(self.body, "https://example.invalid/" if self.redirect else request.full_url)

class PublisherTests(unittest.TestCase):
    def run_case(self, changes=None, now=TEST_NOW):
        api = FakeAPI(changes)
        return api, run_transaction(api, TEST_GRANT, lambda: now)
    def test_01_success_one_patch_and_two_ref_reads(self):
        api, result = self.run_case()
        self.assertTrue(result["confirmed_success"])
        self.assertEqual(api.calls, list(REQUESTS))
    def test_02_stale_head_blocks_patch_and_keeps_final_read(self):
        api, result = self.run_case({"before-ref": fixture_ref("0"*40)})
        self.assertFalse(api.patch_attempted)
        self.assertEqual(api.calls[-1], "final-ref")
        self.assertEqual(result["error"], "REF_IDENTITY")
    def test_03_wrong_target_tree_blocks_patch(self):
        api, result = self.run_case({"target-tree": {"sha": "0"*40, "truncated": False, "tree": []}})
        self.assertFalse(api.patch_attempted)
        self.assertEqual(result["error"], "TARGET_RAW_TREE")
    def test_04_wrong_parent_order_blocks_patch(self):
        api, result = self.run_case({"target-commit": {"sha": PLAN["target_commit"],
            "tree": {"sha": PLAN["target_tree"]},
            "parents": [{"sha": x} for x in reversed(PLAN["target_parents"])]}})
        self.assertFalse(api.patch_attempted)
        self.assertEqual(result["error"], "TARGET_COMMIT_TREE_OR_PARENTS")
    def test_05_wrong_parent_tree_blocks_patch(self):
        api, result = self.run_case({"second-parent": {"sha": PLAN["target_parents"][1],
                                                     "tree": {"sha": "0"*40}}})
        self.assertFalse(api.patch_attempted)
        self.assertEqual(result["error"], "TARGET_PARENT_IDENTITY")
    def test_06_http_failure_is_not_retried(self):
        api, result = self.run_case({"patch-ref": Stop("HTTP_422"),
                                    "final-ref": fixture_ref(PLAN["expected_before"])})
        self.assertEqual(api.calls.count("patch-ref"), 1)
        self.assertEqual(result["status"], "PATCH_NOT_CONFIRMED")
        self.assertEqual(result["error"], "HTTP_422")
    def test_07_transport_unknown_keeps_observed_target_separate(self):
        api, result = self.run_case({"patch-ref": Stop("TRANSPORT_TimeoutError")})
        self.assertEqual(result["status"], "TARGET_OBSERVED_WITH_UNCONFIRMED_PATCH_RESULT")
        self.assertFalse(result["confirmed_success"])
        self.assertEqual(api.calls.count("patch-ref"), 1)
    def test_08_final_read_failure_is_failure(self):
        api, result = self.run_case({"final-ref": Stop("HTTP_503")})
        self.assertFalse(result["confirmed_success"])
        self.assertEqual(result["final_error"], "HTTP_503")
    def test_09_prepatch_failure_still_reads_final(self):
        api, result = self.run_case({"target-commit": Stop("HTTP_404")})
        self.assertEqual(api.calls, ["target-commit", "final-ref"])
        self.assertFalse(api.patch_attempted)
    def test_10_expiry_before_patch_blocks_patch(self):
        api, result = self.run_case(now=TEST_NOW + datetime.timedelta(minutes=10))
        self.assertFalse(api.patch_attempted)
        self.assertEqual(result["error"], "GRANT_NOT_CURRENT")
        self.assertEqual(api.calls[-1], "final-ref")
    def test_11_duplicate_json_keys_reject(self):
        with self.assertRaisesRegex(Stop, "DUPLICATE_JSON_KEY"):
            strict_json('{"sha":"a","sha":"b"}')
    def test_12_body_limit_preserves_bounded_prefix(self):
        with tempfile.TemporaryDirectory() as directory:
            api = API("fixture-token-absent-in-body", directory)
            api.opener = StubOpener(b"x" * (MAX_BODY + 1))
            with self.assertRaisesRegex(Stop, "RESPONSE_BODY_LIMIT"):
                api.json("target-commit")
            self.assertEqual((Path(directory)/"target-commit.body").stat().st_size, MAX_BODY)
            self.assertFalse(api.records[0]["body_complete"])
    def test_13_redirect_and_secret_body_fail_closed(self):
        with tempfile.TemporaryDirectory() as directory:
            api = API("fixture-secret-token", directory)
            api.opener = StubOpener(b"{}", redirect=True)
            with self.assertRaisesRegex(Stop, "REDIRECTED_RESPONSE"):
                api.json("target-commit")
            api = API("fixture-secret-token", directory)
            api.opener = StubOpener(b"fixture-secret-token")
            with self.assertRaisesRegex(Stop, "BODY_OR_HEADER_WITHHELD_SECRET_MATCH"):
                api.json("target-tree")
            self.assertFalse((Path(directory)/"target-tree.body").exists())
    def test_14_duplicate_patch_is_rejected_before_open(self):
        with tempfile.TemporaryDirectory() as directory:
            api = API("fixture-unused-token", directory)
            api.opener = StubOpener(json.dumps(fixture_ref(PLAN["target_commit"])).encode("utf-8"))
            api.json("patch-ref")
            with self.assertRaisesRegex(Stop, "REQUEST_BUDGET_OR_DUPLICATE"):
                api.json("patch-ref")
            self.assertEqual(api.opener.calls, 1)

class BoundedText(io.StringIO):
    def write(self, value):
        need(len((self.getvalue()+value).encode("utf-8")) <= FIXTURE_STREAM_BYTES,
             "FIXTURE_STREAM_LIMIT")
        return super().write(value)

def run_fixtures(output):
    suite = unittest.defaultTestLoader.loadTestsFromTestCase(PublisherTests)
    names = [test._testMethodName for test in suite]
    need(names == list(FIXTURE_NAMES), "FIXTURE_NAME_SET")
    capture = BoundedText()
    def alarm(_sig, _frame):
        raise Stop("FIXTURE_DEADLINE")
    previous = signal.signal(signal.SIGALRM, alarm)
    signal.setitimer(signal.ITIMER_REAL, FIXTURE_SECONDS)
    try:
        with mock.patch.object(urllib.request.OpenerDirector, "open",
                               side_effect=AssertionError("FIXTURE_NETWORK_FORBIDDEN")):
            with contextlib.redirect_stdout(capture):
                result = unittest.TextTestRunner(stream=capture, verbosity=2).run(suite)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        signal.signal(signal.SIGALRM, previous)
        (output/"fixtures.stderr").write_text(capture.getvalue(), encoding="utf-8")
        (output/"fixtures.stdout").write_bytes(b"")
    receipt = {"method_names": names, "tests_run": result.testsRun,
               "errors": len(result.errors), "failures": len(result.failures),
               "skips": len(result.skipped), "expected_failures": len(result.expectedFailures),
               "unexpected_successes": len(result.unexpectedSuccesses),
               "actual_network_calls_permitted": 0}
    (output/"fixtures.json").write_text(json.dumps(receipt, indent=2)+"\n", encoding="utf-8")
    need(result.testsRun == 14 and result.wasSuccessful() and not result.skipped and
         not result.expectedFailures and not result.unexpectedSuccesses, "FIXTURE_FAILURE")

def seal_evidence(output, token):
    allowed = {"fixtures.stderr", "fixtures.stdout", "fixtures.json", "control.json",
               "helper.py", "result.json"}
    allowed.update(label+suffix for label in REQUESTS for suffix in (".body", ".json"))
    entries, total = [], 0
    for path in sorted(output.iterdir()):
        need(path.name in allowed and path.is_file() and not path.is_symlink(), "OUTPUT_PATH")
        raw = read_regular(path, 2097152)
        need(not token or token.encode("utf-8") not in raw, "OUTPUT_SECRET")
        total += len(raw)
        entries.append({"path": path.name, "identity": identity(raw)})
    manifest = {"schema": "p196.assembly-ref-evidence-inventory.v1", "entries": entries,
                "enumeration_excludes_only_self": True, "files_before_self": len(entries),
                "bytes_before_self": total, "max_files": MAX_EVIDENCE_FILES,
                "max_bytes": MAX_EVIDENCE_BYTES, "native_execution": False,
                "original_ZIP_requests": 0, "original_LOG_requests": 0}
    raw = (json.dumps(manifest, indent=2)+"\n").encode("utf-8")
    need(len(entries)+1 <= MAX_EVIDENCE_FILES and total+len(raw) <= MAX_EVIDENCE_BYTES,
         "OUTPUT_AGGREGATE_LIMIT")
    (output/"inventory.json").write_bytes(raw)
    return identity(raw)

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--control", required=True)
    parser.add_argument("--event", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    resource.setrlimit(resource.RLIMIT_CPU, (45, 45))
    resource.setrlimit(resource.RLIMIT_AS, (536870912, 536870912))
    resource.setrlimit(resource.RLIMIT_FSIZE, (2097152, 2097152))
    resource.setrlimit(resource.RLIMIT_NOFILE, (64, 64))
    def interrupted(signum, _frame):
        raise Stop("PROCESS_SIGNAL_" + str(signum))
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    output = Path(args.output)
    need(not output.exists(), "OUTPUT_MUST_BE_NEW")
    output.mkdir(mode=0o700)
    token = os.environ.pop("REF_PUBLISH_TOKEN", "")
    result = {"schema": "p196.assembly-ref-diagnostic-result.v1", "status": "PREFLIGHT_FAILED",
              "plan": PLAN, "confirmed_success": False, "patch_attempted": False,
              "original_ZIP_requests": 0, "original_LOG_requests": 0,
              "native_execution": False, "API_records": [],
              "publication_admission": "complete inventory and evidence_ready output required"}
    api = None
    try:
        program = read_regular(__file__, 65536)
        raw_control = read_regular(args.control, 131072)
        event = strict_json(read_regular(args.event, 2097152))
        control = strict_json(raw_control)
        grant = validate_controls(control, event, os.environ, program,
                                   datetime.datetime.now(datetime.timezone.utc))
        (output/"control.json").write_bytes(raw_control)
        (output/"helper.py").write_bytes(program)
        run_fixtures(output)
        authority_live(grant, datetime.datetime.now(datetime.timezone.utc))
        api = API(token, output)
        result["status"] = "ADMITTED_NOT_COMPLETED"
        result.update(run_transaction(api, grant,
            lambda: datetime.datetime.now(datetime.timezone.utc)))
        result["API_records"] = api.records
        result["api_attempts"] = len(api.used)
        result["selected_source_approval"] = control["Root_SOURCE"]["identity"]
        result["selected_input_approval"] = control["Root_INPUT"]["identity"]
        result["selected_authority"] = control["Root_AUTHORITY"]["identity"]
        result["helper_identity"] = identity(program)
        result["control_identity"] = identity(raw_control)
    except BaseException as exc:
        result["error"] = str(exc) if isinstance(exc, Stop) else "UNEXPECTED_" + type(exc).__name__
        if api is not None:
            result["status"] = "INTERRUPTED_AFTER_ADMISSION"
            result["API_records"] = api.records
            result["api_attempts"] = len(api.used)
            result["patch_attempted"] = api.patch_attempted
    finally:
        if api is not None:
            api.token = ""
        (output/"result.json").write_text(json.dumps(result, indent=2)+"\n", encoding="utf-8")
    try:
        inventory_pin = seal_evidence(output, token)
    except BaseException:
        print("assembly_ref_status=EVIDENCE_NOT_ADMITTED")
        return 1
    output_path = os.environ.get("GITHUB_OUTPUT")
    if output_path:
        with open(output_path, "a", encoding="utf-8") as stream:
            stream.write("evidence_ready=true\n")
            stream.write("inventory_sha256="+inventory_pin["sha256"]+"\n")
    print("assembly_ref_status="+result["status"])
    return 0 if result["confirmed_success"] else 1

if __name__ == "__main__":
    code = main()
    raise SystemExit(code)
