#!/usr/bin/env python3
"""Fixed, one-attempt, three-tree repair. No commit or ref endpoints."""
import base64
import datetime
import hashlib
import http.client
import json
import os
from pathlib import Path
import re
import signal
import ssl
import sys
import time

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "maintenance/zero-gap426-tree-repair301-f22-r1"
BASE_COMMIT = "9fa4c9c927634f61023520a3d304f5bb95f6b647"
BASE_TREE = "4de0051f106a017b053851ee6e68b9cc3060860e"
EXPECTED_TREE = "8c8832aee78cc26e649a11b985f70170f5549e95"
ASSEMBLY_FENCE = 20
TRANSPORT_FENCE = 22
INPUT_PIN = {"bytes":13610,"sha256":"c498370ee04538327cbb76328f9f35cdd51fe3be3c11a3c08a9824dc2ddcd192","git_blob":"3028ac3436c1079630a1d37fea2ed5a8f892a7ba"}
WORKFLOW_PATH = ".github/workflows/fixed-tree-repair.yml"
PREFIX = "/repos/" + REPOSITORY + "/git/trees"
MAX_REQUESTS = 12
MAX_POSTS = 3
MAX_RESPONSE = 65536
MAX_REQUEST = 8192
MAX_EVIDENCE = 2097152
PROCESS_SECONDS = 180
SOCKET_SECONDS = 15
SHA = re.compile(r"[0-9a-f]{40}\Z")
SHA256 = re.compile(r"[0-9a-f]{64}\Z")
NODES = (
    ("research/orbit196", "6e45ad917ca2198d6bbd31bc2d5b6904eb41d658", "e8a63669501ea4ab1fddd44e862537ec240739c3"),
    ("research", "5c71efdf9a8644a43531d463e499c8cf238c6320", "76ead9cfa6862992a0c90a9782808f9187252369"),
    ("", BASE_TREE, EXPECTED_TREE),
)
PIN_ENV = ("MANIFEST", "ROOT_SOURCE", "AUTHORITY")


class Stop(Exception):
    pass


def require(condition, message):
    if not condition:
        raise Stop(message)


def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}


def valid_pin(pin):
    return (isinstance(pin, dict) and set(pin) == {"bytes", "sha256", "git_blob"}
            and type(pin["bytes"]) is int and 0 <= pin["bytes"] <= 1048576
            and isinstance(pin["sha256"], str) and SHA256.fullmatch(pin["sha256"])
            and isinstance(pin["git_blob"], str) and SHA.fullmatch(pin["git_blob"]))


def pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "duplicate JSON key")
        result[key] = value
    return result


def parse(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=pairs)


def encode(value):
    return (json.dumps(value, sort_keys=True, ensure_ascii=True, separators=(",", ":")) + "\n").encode("utf-8")


def read_regular(path, limit):
    require(not path.is_symlink() and path.is_file(), "regular file required: " + str(path))
    require(path.stat().st_size <= limit, "file bound: " + str(path))
    with path.open("rb") as stream:
        raw = stream.read(limit + 1)
    require(len(raw) <= limit, "read bound: " + str(path))
    return raw


def checked_file(path, expected, limit=1048576):
    require(valid_pin(expected), "invalid file pin")
    raw = read_regular(path, limit)
    require(identity(raw) == expected, "whole file identity mismatch: " + str(path))
    return raw


def env_pin(prefix):
    raw_bytes = os.environ.get(prefix + "_BYTES", "")
    require(re.fullmatch(r"[0-9]{1,7}", raw_bytes) is not None, "missing rendered byte count")
    value = {"git_blob": os.environ.get(prefix + "_GIT", ""), "bytes": int(raw_bytes),
             "sha256": os.environ.get(prefix + "_SHA256", "")}
    require(valid_pin(value), "missing rendered pin")
    return value


def entries(rows):
    require(isinstance(rows, list) and len(rows) <= 32, "tree entry bound")
    result, names = [], set()
    for row in rows:
        require(isinstance(row, dict), "tree entry type")
        path, mode, kind, sha = (row.get(k) for k in ("path", "mode", "type", "sha"))
        require(isinstance(path, str) and path and path.isascii()
                and "/" not in path and "\0" not in path and path not in (".", ".."), "tree basename")
        require(path not in names, "duplicate tree basename")
        names.add(path)
        require((mode, kind) in (("040000", "tree"), ("100644", "blob"), ("100755", "blob")), "tree mode/type")
        require(isinstance(sha, str) and SHA.fullmatch(sha), "tree child identity")
        result.append({"path": path, "mode": mode, "type": kind, "sha": sha})
    return sorted(result, key=lambda row: (row["path"] + ("/" if row["type"] == "tree" else "")).encode("utf-8"))


def tree_identity(rows):
    ordered = entries(rows)
    raw = b"".join((("40000" if row["mode"] == "040000" else row["mode"]) + " " + row["path"]).encode("utf-8")
                   + b"\0" + bytes.fromhex(row["sha"]) for row in ordered)
    return hashlib.sha1(b"tree " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()


def validate_input(value):
    require(value["schema"] == "p196.zero-gap426.fixed-tree-repair.input.v1", "input schema")
    require(value["repository"] == REPOSITORY and value["base"] == {
        "commit": BASE_COMMIT, "tree": BASE_TREE, "files": 25437}, "fixed base")
    require(value["expected"] == {"tree": EXPECTED_TREE, "files": 26020,
                                 "additions": 583, "modifications": 0, "deletions": 0}, "fixed result")
    require(len(value["nodes"]) == 3, "exact node count")
    allowed = (
        {"arbitrary-zero-reset": ("9f53ba803f2ecad5cc153f571247fa4614ad09e3", "d8da634e2b298dfc2e1908a5b55ad38a0e4743d2"),
         "nongrowth-windows": ("37c99d632f76e7f7f4fbd12c6342283810acee55", "ad1d35cc5d5da70a7321ca7cb48ba479e29d67e6")},
        {"orbit196": (NODES[0][1], NODES[0][2])},
        {"research": (NODES[1][1], NODES[1][2])})
    for index, (node, fixed) in enumerate(zip(value["nodes"], NODES)):
        require((node["path"], node["before"], node["after"]) == fixed, "fixed node subject")
        before, after = entries(node["before_entries"]), entries(node["after_entries"])
        require(tree_identity(before) == node["before"] and tree_identity(after) == node["after"], "input raw tree hash")
        b, a = ({x["path"]: x for x in rows} for rows in (before, after))
        require(set(b) == set(a), "immediate child preservation")
        changes = {}
        for name in b:
            require((b[name]["mode"], b[name]["type"]) == (a[name]["mode"], a[name]["type"]), "child type preservation")
            if b[name]["sha"] != a[name]["sha"]:
                changes[name] = (b[name]["sha"], a[name]["sha"])
        require(changes == allowed[index], "exact fixed overlay")
    return value


def iso_time(value):
    require(isinstance(value, str) and value.endswith("Z"), "UTC timestamp required")
    return datetime.datetime.fromisoformat(value[:-1] + "+00:00").timestamp()


def admit(directory):
    rendered = {name: env_pin(name) for name in PIN_ENV}
    manifest = parse(checked_file(directory / "source-manifest.json", rendered["MANIFEST"]))
    require(manifest["schema"] == "p196.zero-gap426.fixed-tree-repair.source.v1", "source manifest schema")
    require(manifest["repository"] == REPOSITORY and manifest["branch"] == BRANCH, "manifest fixed context")
    for name in ("repair.py", "test_repair.py", "input.json"):
        checked_file(directory / name, manifest["files"][name])
    require(manifest["files"]["input.json"] == INPUT_PIN, "compiled input pin")
    workflow = read_regular(directory.parent / WORKFLOW_PATH, 65536).decode("utf-8")
    for prefix in PIN_ENV:
        for field, suffix in (("git_blob", "GIT"), ("bytes", "BYTES"), ("sha256", "SHA256")):
            old = str(rendered[prefix][field])
            token = "__" + prefix + "_" + suffix + "__"
            line = "      " + prefix + "_" + suffix + ': "' + old + '"'
            replacement = "      " + prefix + "_" + suffix + ': "' + token + '"'
            require(workflow.count(line) == 1, "workflow rendered field multiplicity")
            workflow = workflow.replace(line, replacement, 1)
    require(identity(workflow.encode("utf-8")) == manifest["workflow_template"], "whole workflow inverse")
    subject = validate_input(parse(checked_file(directory / "input.json", INPUT_PIN)))
    source = parse(checked_file(directory / "root-source.json", rendered["ROOT_SOURCE"]))
    require(source["schema"] == "p196.zero-gap426.fixed-tree-repair.root-source.v1"
            and source["issuer"] == "agent301" and source["decision"] == "APPROVED_SOURCE_ONLY", "genuine source gate")
    require(source["manifest"] == rendered["MANIFEST"] and source["input"] == INPUT_PIN, "source subject")
    require(valid_pin(source["independent_review"]) and valid_pin(source["root_review"]), "complete source evidence pins")
    authority = parse(checked_file(directory / "authority.json", rendered["AUTHORITY"]))
    require(authority["schema"] == "p196.zero-gap426.fixed-tree-repair.authority.v1"
            and authority["issuer"] == "agent301" and authority["approved"] is True, "genuine finite authority")
    require(authority["repository"] == REPOSITORY and authority["control_branch"] == BRANCH
            and authority["controller_parent"] == BASE_COMMIT, "authority controller subject")
    require(authority["source"] == rendered["ROOT_SOURCE"] and authority["manifest"] == rendered["MANIFEST"]
            and authority["input"] == INPUT_PIN, "authority source binding")
    require(authority["assembly_fence"] == ASSEMBLY_FENCE and authority["transport_fence"] == TRANSPORT_FENCE,
            "current authority fences")
    require(authority["first_attempt_only"] is True and authority["event"] == "push"
            and authority["max_http_requests"] == MAX_REQUESTS and authority["max_posts"] == MAX_POSTS, "finite first attempt")
    require(authority["permitted_post_trees"] == [x[2] for x in NODES]
            and authority["commit_calls"] == 0 and authority["ref_calls"] == 0
            and authority["original_requests"] == 0 and authority["native_calls"] == 0, "authority endpoint fence")
    issued, expires, now = iso_time(authority["issued_at"]), iso_time(authority["expires_at"]), time.time()
    require(issued <= now < expires and 0 < expires - issued <= 3600 and expires - now >= PROCESS_SECONDS + 30,
            "authority time interval")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH,
            "workflow repository/ref")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push" and os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "workflow first push")
    controller = os.environ.get("GITHUB_SHA", "")
    require(SHA.fullmatch(controller) is not None, "actual controller SHA")
    event = parse(read_regular(Path(os.environ["GITHUB_EVENT_PATH"]), 1048576))
    require(event.get("created") is True and event.get("deleted") is False and event.get("forced") is False
            and event.get("after") == controller and event.get("ref") == "refs/heads/" + BRANCH
            and event.get("repository", {}).get("full_name") == REPOSITORY, "fresh fixed branch event")
    return subject, {"manifest": rendered["MANIFEST"], "source": rendered["ROOT_SOURCE"],
                     "authority": rendered["AUTHORITY"], "controller": controller,
                     "run_id": os.environ.get("GITHUB_RUN_ID"), "attempt": 1}


class Evidence:
    def __init__(self, directory):
        self.directory = directory
        self.directory.mkdir(parents=True, exist_ok=True)
        require(not self.directory.is_symlink(), "evidence directory symlink")
        self.names = set()

    def write(self, name, raw):
        require(re.fullmatch(r"[a-z0-9][a-z0-9_.-]{0,79}", name) is not None, "evidence basename")
        require(len(raw) <= MAX_RESPONSE + 1, "single evidence bound")
        path = self.directory / name
        require(not path.exists(), "evidence overwrite forbidden")
        with path.open("xb") as stream:
            stream.write(raw)
            stream.flush()
            os.fsync(stream.fileno())
        self.names.add(name)
        return identity(raw)

    def json(self, name, value):
        return self.write(name, encode(value))


class API:
    def __init__(self, token, evidence, expires_at, subject):
        require(isinstance(token, str) and token and "\n" not in token and "\r" not in token, "missing job token")
        self.token, self.evidence = token, evidence
        self.subject = validate_input(subject)
        self.deadline = time.monotonic() + PROCESS_SECONDS
        self.authority_expiry = expires_at
        self.calls = []
        self.posts = set()

    def request(self, method, path, raw=b"", subject=None):
        require(time.monotonic() < self.deadline and time.time() < self.authority_expiry, "HTTP global deadline")
        require(len(self.calls) < MAX_REQUESTS and len(raw) <= MAX_REQUEST, "HTTP request bound")
        allowed_get = {PREFIX + "/" + x for row in NODES for x in row[1:]}
        if method == "GET":
            require(path in allowed_get and raw == b"" and subject is None, "fixed GET endpoint")
        else:
            require(method == "POST" and path == PREFIX and subject in {x[2] for x in NODES}, "fixed POST endpoint")
            require(subject not in self.posts and len(self.posts) < MAX_POSTS, "single POST per object")
            node = next(node for node in self.subject["nodes"] if node["after"] == subject)
            require(raw == encode({"tree": entries(node["after_entries"])}), "exact fixed POST body")
            self.posts.add(subject)
        number = len(self.calls) + 1
        stem = "http-%02d" % number
        record = {"index": number, "method": method, "path": path, "subject": subject,
                  "request": identity(raw), "status": None, "response": None, "complete": False,
                  "started_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
                  "exception_type": None, "overflow": False, "no_retry": True}
        self.calls.append(record)
        self.evidence.write(stem + ".request.bin", raw)
        self.evidence.json(stem + ".started.json", record)
        connection = None
        response_path = self.evidence.directory / (stem + ".response.bin")
        body = bytearray()
        try:
            connection = http.client.HTTPSConnection("api.github.com", timeout=min(SOCKET_SECONDS, self.deadline - time.monotonic()),
                                                     context=ssl.create_default_context())
            headers = {"Accept": "application/vnd.github+json", "Accept-Encoding": "identity",
                       "Authorization": "Bearer " + self.token, "User-Agent": "p196-fixed-three-tree-repair",
                       "X-GitHub-Api-Version": "2022-11-28"}
            if method == "POST":
                headers["Content-Type"] = "application/json"
            connection.request(method, path, body=raw if method == "POST" else None, headers=headers)
            response = connection.getresponse()
            record["status"] = response.status
            allowed_headers = {"content-type", "content-length", "content-encoding", "date", "x-github-request-id",
                               "x-ratelimit-limit", "x-ratelimit-remaining", "x-ratelimit-reset", "retry-after"}
            record["headers"] = [[k, v] for k, v in response.getheaders() if k.lower() in allowed_headers]
            require(response.getheader("Content-Encoding", "identity") in ("", "identity"), "unexpected response encoding")
            while True:
                require(time.monotonic() < self.deadline, "HTTP read global deadline")
                chunk = response.read(min(16384, MAX_RESPONSE + 1 - len(body)))
                if not chunk:
                    record["complete"] = True
                    break
                body.extend(chunk)
                if len(body) > MAX_RESPONSE:
                    record["overflow"] = True
                    raise Stop("response bound exceeded; retained prefix is not complete")
            require(self.token.encode("utf-8") not in body, "credential echoed; response withheld")
            declared = response.getheader("Content-Length")
            if declared is not None:
                require(declared.isdigit() and int(declared) == len(body), "response length mismatch")
            require(record["status"] not in (301, 302, 303, 307, 308), "redirect forbidden")
            return record["status"], bytes(body)
        except BaseException as error:
            record["exception_type"] = type(error).__name__
            record["complete"] = False
            raise
        finally:
            if connection is not None:
                connection.close()
            retained = bytes(body)
            if self.token.encode("utf-8") in retained:
                retained = b""
                record["response_withheld"] = "credential echoed; no response body persisted"
                record["complete"] = False
            self.evidence.write(stem + ".response.bin", retained)
            record["retained_response"] = identity(retained)
            record["response"] = identity(bytes(body))
            self.evidence.json(stem + ".receipt.json", record)
            print(json.dumps({"request": number, "method": method, "status": record["status"],
                              "complete": record["complete"], "response": record["response"]}), flush=True)


def verify_response(raw, expected, wanted):
    result = parse(raw)
    require(isinstance(result, dict) and result.get("sha") == expected
            and result.get("truncated") is False, "complete tree response required")
    actual = entries(result.get("tree"))
    require(actual == entries(wanted) and tree_identity(actual) == expected, "actual whole raw tree differs")
    return {"tree": expected, "entries": len(actual), "raw_hash_verified": True, "response": identity(raw)}


def repair(subject, api):
    result = {"before": [], "after": [], "created": [], "skipped": []}
    for node in subject["nodes"]:
        status, raw = api.request("GET", PREFIX + "/" + node["before"])
        require(status == 200, "before-tree GET failed")
        result["before"].append(verify_response(raw, node["before"], node["before_entries"]))
    for node in subject["nodes"]:
        status, raw = api.request("GET", PREFIX + "/" + node["after"])
        if status == 200:
            result["after"].append(verify_response(raw, node["after"], node["after_entries"]))
            result["skipped"].append(node["after"])
        else:
            require(status == 404, "unexpected after-tree GET; no POST admitted")
            request = encode({"tree": entries(node["after_entries"])})
            status, raw = api.request("POST", PREFIX, request, node["after"])
            require(status == 201, "tree POST did not return 201; no retry")
            posted = parse(raw)
            require(isinstance(posted, dict) and posted.get("sha") == node["after"], "POST subject mismatch")
            result["created"].append(node["after"])
            status, raw = api.request("GET", PREFIX + "/" + node["after"])
            require(status == 200, "post-create GET failed; no retry")
            result["after"].append(verify_response(raw, node["after"], node["after_entries"]))
    require(len(result["before"]) == 3 and len(result["after"]) == 3, "complete three-node closure")
    return result


def main():
    expected = Path(os.environ["RUNNER_TEMP"]) / "fixed-tree-repair-evidence"
    require(os.environ.get("REPAIR_OUT") == str(expected), "fixed evidence location")
    evidence = Evidence(expected)
    report = {"schema": "p196.zero-gap426.fixed-tree-repair.result.v1", "status": "NOT_STARTED",
              "complete": False, "base_commit": BASE_COMMIT, "expected_tree": EXPECTED_TREE,
              "admission": None, "closure": None, "exception": None, "http": [],
              "commit_calls": 0, "ref_calls": 0, "native_calls": 0, "original_requests": 0}
    api = None
    def expired(signum, frame):
        raise Stop("hard repair-process deadline")
    signal.signal(signal.SIGALRM, expired)
    signal.alarm(PROCESS_SECONDS)
    exit_code = 1
    try:
        directory = Path(__file__).resolve().parent
        subject, admission = admit(directory)
        report["admission"] = admission
        authority = parse(read_regular(directory / "authority.json", 65536))
        api = API(os.environ.get("GITHUB_TOKEN"), evidence, iso_time(authority["expires_at"]), subject)
        report["status"] = "RUNNING_FIXED_TREE_CLOSURE"
        report["closure"] = repair(subject, api)
        report["status"] = "COMPLETE_THREE_EXACT_UNREFERENCED_TREES"
        report["complete"] = True
        exit_code = 0
    except BaseException as error:
        report["status"] = "FAILED_PRESERVED"
        report["complete"] = False
        report["exception"] = {"type": type(error).__name__, "message": str(error) if isinstance(error, Stop) else None}
    finally:
        signal.alarm(0)
        if api is not None:
            report["http"] = api.calls
        report["exit_code"] = exit_code
        evidence.json("result.json", report)
        print(json.dumps({"status": report["status"], "complete": report["complete"],
                          "exit_code": exit_code, "requests": len(report["http"])}), flush=True)
    return exit_code


if __name__ == "__main__":
    sys.exit(main())
