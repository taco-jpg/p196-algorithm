#!/usr/bin/env python3
"""Relay one fixed completed collector job log as inert Git blob data."""
import argparse
import base64
import codecs
import datetime
import hashlib
import json
import math
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import ssl
import stat
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

EXPECTED_INPUT_TEXT = "{\n  \"schema\": \"p196.collector-job-log-relay.input.v1\",\n  \"repository\": \"taco-jpg/p196-algorithm\",\n  \"repository_id\": 1417407400,\n  \"actor_id\": 128518157,\n  \"branch\": \"maintenance/subject-migration-final-full301-f23-f25-r1\",\n  \"workflow_path\": \".github/workflows/collector-job-log-relay.yml\",\n  \"control_parent\": \"551c96c8d69e9c728f904410ae3a24688c21a296\",\n  \"paths\": {\n    \"helper\": \"controls/collector_job_log_relay.py\",\n    \"input\": \"controls/collector_job_log_relay_input.json\",\n    \"grant\": \"controls/collector_job_log_relay_grant.json\"\n  },\n  \"target\": {\n    \"run_id\": 52638724878,\n    \"attempt\": 1,\n    \"job_id\": 162894889741,\n    \"controller\": \"551c96c8d69e9c728f904410ae3a24688c21a296\",\n    \"tree\": \"ee1635c13b73ebb7361f0994ddd7eeb8878e2d99\",\n    \"status\": \"completed\",\n    \"conclusion\": \"success\",\n    \"helper\": {\n      \"bytes\": 66939,\n      \"sha256\": \"56aa1d4ee04946598bf2fad5e88e39035ad04eafdd7761767edf2b1ca5309051\",\n      \"git_blob\": \"07fb0c9f9589facff6a162a993f3518045b72690\"\n    },\n    \"input\": {\n      \"bytes\": 6105,\n      \"sha256\": \"5f0bb67bdfd767a011a10c0088f06bf655c3e9ed2f945de0574e3ea4455abed8\",\n      \"git_blob\": \"c5dc1ed2c1370aa476322b68c9541b26b3526e32\"\n    },\n    \"grant\": {\n      \"bytes\": 2358,\n      \"sha256\": \"f91966f3021ad2fb4b6faa60f5e667a16545dcd9a8a57f4758a14f2ae7a4d6af\",\n      \"git_blob\": \"8f47ebe6f2cd6a33bf2fc981f6eee385a1708f41\"\n    },\n    \"workflow_path\": \".github/workflows/subject-migration-final.yml\",\n    \"job_name\": \"collect\",\n    \"expected_steps\": [\n      {\n        \"name\": \"Set up job\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\",\n        \"number\": 1\n      },\n      {\n        \"name\": \"Write exact control fragment 1 of 8\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\",\n        \"number\": 2\n      },\n      {\n        \"name\": \"Write exact control fragment 2 of 8\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\",\n        \"number\": 3\n      },\n      {\n        \"name\": \"Write exact control fragment 3 of 8\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\",\n        \"number\": 4\n      },\n      {\n        \"name\": \"Write exact control fragment 4 of 8\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\",\n        \"number\": 5\n      },\n      {\n        \"name\": \"Write exact control fragment 5 of 8\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\",\n        \"number\": 6\n      },\n      {\n        \"name\": \"Write exact control fragment 6 of 8\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\",\n        \"number\": 7\n      },\n      {\n        \"name\": \"Write exact control fragment 7 of 8\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\",\n        \"number\": 8\n      },\n      {\n        \"name\": \"Write exact control fragment 8 of 8\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\",\n        \"number\": 9\n      },\n      {\n        \"name\": \"Authenticate the complete rejoined control bundle before execution\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\",\n        \"number\": 10\n      },\n      {\n        \"name\": \"Check the finite synthetic data-reader boundaries\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\",\n        \"number\": 11\n      },\n      {\n        \"name\": \"Preserve the single exact ZIP and complete bounded diagnostics\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\",\n        \"number\": 12\n      },\n      {\n        \"name\": \"Preserve a bounded outer terminal receipt after every collector outcome\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\",\n        \"number\": 13\n      },\n      {\n        \"name\": \"Preserve the original ZIP and local status under the same access\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\",\n        \"number\": 14\n      },\n      {\n        \"name\": \"Complete job\",\n        \"status\": \"completed\",\n        \"conclusion\": \"success\",\n        \"number\": 15\n      }\n    ]\n  },\n  \"preserved_controls\": [\n    {\n      \"path\": \"failure_artifact_grant.json\",\n      \"mode\": \"100644\",\n      \"type\": \"blob\",\n      \"sha\": \"8f47ebe6f2cd6a33bf2fc981f6eee385a1708f41\",\n      \"size\": 2358\n    },\n    {\n      \"path\": \"failure_artifact_input.json\",\n      \"mode\": \"100644\",\n      \"type\": \"blob\",\n      \"sha\": \"c5dc1ed2c1370aa476322b68c9541b26b3526e32\",\n      \"size\": 6105\n    },\n    {\n      \"path\": \"failure_artifact_reader.py\",\n      \"mode\": \"100644\",\n      \"type\": \"blob\",\n      \"sha\": \"07fb0c9f9589facff6a162a993f3518045b72690\",\n      \"size\": 66939\n    }\n  ],\n  \"transfer_scope\": {\n    \"current_collector_job_log_requests\": 1,\n    \"signed_delivery_requests\": 1,\n    \"git_blob_POSTs\": 86,\n    \"original_FULL_LOG_requests\": 0,\n    \"original_ZIP_requests\": 0,\n    \"artifact_requests\": 0,\n    \"retries\": 0,\n    \"ref_writes\": 0,\n    \"tree_writes\": 0,\n    \"commit_writes\": 0,\n    \"cache_actions\": 0,\n    \"native_commands\": 0,\n    \"downloaded_content_execution\": false\n  },\n  \"limits\": {\n    \"log_bytes\": 33554432,\n    \"raw_chunk_bytes\": 393216,\n    \"encoded_chunk_bytes\": 524288,\n    \"chunks\": 86,\n    \"metadata_GETs\": 7,\n    \"metadata_response_bytes\": 65536,\n    \"metadata_total_bytes\": 262144,\n    \"POST_response_bytes\": 65536,\n    \"HTTP_header_bytes\": 32768,\n    \"HTTP_headers\": 64,\n    \"aggregate_body_transfer_bytes\": 100663296,\n    \"manifest_bytes\": 524288,\n    \"http_timeout_seconds\": 30,\n    \"delivery_seconds\": 90,\n    \"work_seconds\": 480,\n    \"total_seconds\": 540,\n    \"CPU_seconds\": 180,\n    \"address_space_bytes\": 1073741824,\n    \"stack_bytes\": 67108864,\n    \"output_file_bytes\": 33554432,\n    \"minimum_free_bytes\": 268435456,\n    \"application_log_bytes\": 1048576,\n    \"max_carrier_files\": 1,\n    \"frame_chunk_bytes\": 24576\n  },\n  \"previous_readonly_grant\": {\n    \"bytes\": 2358,\n    \"sha256\": \"f91966f3021ad2fb4b6faa60f5e667a16545dcd9a8a57f4758a14f2ae7a4d6af\",\n    \"git_blob\": \"8f47ebe6f2cd6a33bf2fc981f6eee385a1708f41\"\n  },\n  \"original_native_acceptance\": false,\n  \"current_authority\": null,\n  \"current_runtime\": null\n}\n"
INPUT = json.loads(EXPECTED_INPUT_TEXT)
INPUT_PIN = {"bytes":5976,"sha256":"e60384e90a8422a1b84e4f62bc029c61c03cbde71627f1cbe8b31d296a3db78c","git_blob":"70b580ea90fc12a4294dc9c6380f3e4716359721"}
REPOSITORY = INPUT["repository"]
API = "https://api.github.com/repos/" + REPOSITORY
BLOB_URL = API + "/git/blobs"
LOG_URL = API + "/actions/jobs/" + str(INPUT["target"]["job_id"]) + "/logs"
MARKER = "P196-COLLECTOR-LOG-RELAY-V1 "
SECRET_PATTERN = re.compile(rb"(?:\bgh[pousr]_[A-Za-z0-9]{20,}|\bgithub_pat_[A-Za-z0-9_]{20,}|[?&](?:sig|X-Amz-Signature)=[^&\s\"'<>]+)", re.I)
ALLOWED_DOWNLOAD_SUFFIXES = (".blob.core.windows.net", ".actions.githubusercontent.com")

class Stop(RuntimeError):
    pass

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, file, code, message, headers, newurl):
        return None


def require(condition, code):
    if not condition:
        raise Stop(code)


def identity(data):
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(data)).encode("ascii") + b"\0" + data).hexdigest()}


def encode(value):
    return (json.dumps(value, sort_keys=True, indent=2, ensure_ascii=True) + "\n").encode("utf-8")


def stable(st):
    return (st.st_dev, st.st_ino, st.st_mode, st.st_uid, st.st_gid,
            st.st_size, st.st_mtime_ns, st.st_ctime_ns)


def read_regular(path, limit):
    before = path.lstat()
    require(stat.S_ISREG(before.st_mode) and not path.is_symlink(), "READ_NOT_REGULAR")
    require(before.st_size <= limit, "READ_LIMIT")
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(stable(os.fstat(fd)) == stable(before), "READ_OPEN_CHANGED")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            data = stream.read(limit + 1)
        require(len(data) == before.st_size and len(data) <= limit, "READ_EXTENT")
        require(stable(os.fstat(fd)) == stable(before) == stable(path.lstat()), "READ_CHANGED")
        return data
    finally:
        os.close(fd)


def no_secrets(data, token):
    require(not token or token.encode("utf-8") not in data, "PRIVATE_TOKEN_DETECTED")
    require(not token or base64.b64encode(("x-access-token:" + token).encode("utf-8")) not in data, "PRIVATE_ENCODED_TOKEN_DETECTED")
    require(SECRET_PATTERN.search(data) is None, "PRIVATE_URL_OR_TOKEN_DETECTED")


def safe_error(error):
    if isinstance(error, Stop) and re.fullmatch("[A-Z0-9_]+", str(error)):
        return str(error)
    return type(error).__name__


def parse_json(data):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "JSON_DUPLICATE_KEY")
            result[key] = value
        return result
    def constant(value):
        raise Stop("JSON_NONFINITE")
    return json.loads(data.decode("utf-8"), object_pairs_hook=pairs, parse_constant=constant)


def timestamp(value):
    require(isinstance(value, str) and re.fullmatch(r"\d{4}-\d\d-\d\dT\d\d:\d\d:\d\dZ", value), "UTC_TIMESTAMP")
    return datetime.datetime.strptime(value, "%Y-%m-%dT%H:%M:%SZ").replace(tzinfo=datetime.timezone.utc).timestamp()


def pin_shape(value):
    return (isinstance(value, dict) and set(value) == {"git_blob", "bytes", "sha256"}
            and type(value["bytes"]) is int and 0 < value["bytes"] <= 16 * 1024**2
            and isinstance(value["git_blob"], str) and re.fullmatch("[0-9a-f]{40}", value["git_blob"])
            and isinstance(value["sha256"], str) and re.fullmatch("[0-9a-f]{64}", value["sha256"]))


def delivery_url(url):
    require(isinstance(url, str) and len(url) <= 16384, "DELIVERY_LOCATION_LENGTH")
    parsed = urllib.parse.urlsplit(url)
    require(parsed.scheme == "https" and parsed.port in (None, 443)
            and parsed.username is None and parsed.password is None and not parsed.fragment
            and parsed.hostname is not None and re.fullmatch("[a-z0-9.-]+", parsed.hostname)
            and any(parsed.hostname.endswith(suffix) for suffix in ALLOWED_DOWNLOAD_SUFFIXES)
            and not any(ord(c) < 32 or ord(c) == 127 for c in url), "DELIVERY_URL_SCOPE")
    return url


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("ascii")


def http_response_evidence(response, label, authenticated):
    request_id = response.headers.get("X-GitHub-Request-Id")
    if not isinstance(request_id, str) or re.fullmatch("[A-Za-z0-9:.-]{1,128}", request_id) is None:
        request_id = None
    encoding = response.headers.get("Content-Encoding")
    kind = ("absent" if encoding is None else
            encoding if encoding in ("identity", "gzip", "deflate", "br") else
            "empty" if encoding == "" else "other")
    return {"label": label, "status": response.code, "request_id": request_id,
            "authenticated_to_api_github_only": authenticated, "signed_url_retained": False,
            "content_encoding": {"kind": kind,
                "utf8_identity": identity(encoding.encode("utf-8")) if isinstance(encoding, str) else None}}


def metadata_rejection_evidence(response, remaining_bytes):
    # Rejected bytes are never metadata admission and are never echoed.
    rates = {}
    for header, key in (("X-RateLimit-Limit", "limit"),
                        ("X-RateLimit-Remaining", "remaining"),
                        ("X-RateLimit-Used", "used"),
                        ("X-RateLimit-Reset", "reset"),
                        ("Retry-After", "retry_after")):
        value = response.headers.get(header)
        rates[key] = (int(value) if isinstance(value, str)
                      and re.fullmatch("[0-9]{1,16}", value)
                      and int(value) <= 9007199254740991 else None)
    read_limit = min(4097, max(0, remaining_bytes))
    body = {"read_limit": read_limit, "identity": None, "complete": False,
            "classification": "TOTAL_BUDGET_EXHAUSTED"}
    if read_limit:
        try:
            raw = response.read(read_limit)
        except Exception:
            body["classification"] = "READ_FAILED"
        else:
            if type(raw) is not bytes or len(raw) > read_limit:
                body["classification"] = "INVALID_READ_RESULT"
            else:
                body["identity"] = identity(raw)
                body["complete"] = len(raw) < read_limit
                if not body["complete"] or len(raw) > 4096:
                    body["classification"] = "BOUNDED_PREFIX_ONLY"
                elif response.headers.get("Content-Encoding", "identity") != "identity":
                    body["classification"] = "ENCODED_BODY_NOT_PARSED"
                else:
                    try:
                        value = parse_json(raw)
                    except (Stop, ValueError, UnicodeError, RecursionError):
                        body["classification"] = "INVALID_JSON"
                    else:
                        message = value.get("message") if isinstance(value, dict) else None
                        body["classification"] = "JSON_WITHOUT_MESSAGE"
                        if isinstance(message, str):
                            message = message.lower()
                            body["classification"] = "OTHER_JSON_MESSAGE"
                            if message.startswith("api rate limit exceeded"):
                                body["classification"] = "PRIMARY_RATE_LIMIT_MESSAGE"
                            elif message.startswith("you have exceeded a secondary rate limit"):
                                body["classification"] = "SECONDARY_RATE_LIMIT_MESSAGE"
                            elif message == "resource not accessible by integration":
                                body["classification"] = "INTEGRATION_ACCESS_MESSAGE"
                            elif message == "resource not accessible by personal access token":
                                body["classification"] = "TOKEN_ACCESS_MESSAGE"
                            elif message == "bad credentials":
                                body["classification"] = "CREDENTIALS_REJECTED_MESSAGE"
                            elif message == "requires authentication":
                                body["classification"] = "AUTHENTICATION_REQUIRED_MESSAGE"
                            elif message == "not found":
                                body["classification"] = "NOT_FOUND_MESSAGE"
    return {"schema": "p196.full-failure-log-custody.metadata-rejection.v1",
            "rate_limits": rates, "body": body}


def signal_stop(number, frame):
    raise Stop("SIGNAL_" + str(number))



def configure_resources(for_tests=False):
    limits = INPUT["limits"]
    cpu_seconds = 45 if for_tests else limits["CPU_seconds"]
    resource.setrlimit(resource.RLIMIT_CPU, (cpu_seconds, cpu_seconds + 1))
    resource.setrlimit(resource.RLIMIT_AS, (limits["address_space_bytes"], limits["address_space_bytes"]))
    resource.setrlimit(resource.RLIMIT_STACK, (limits["stack_bytes"], limits["stack_bytes"]))
    resource.setrlimit(resource.RLIMIT_FSIZE, (limits["output_file_bytes"], limits["output_file_bytes"]))
    resource.setrlimit(resource.RLIMIT_NOFILE, (64, 64))
    signal.signal(signal.SIGTERM, signal_stop)
    signal.signal(signal.SIGALRM, signal_stop)
    signal.signal(signal.SIGXCPU, signal_stop)
    signal.alarm(45 if for_tests else limits["total_seconds"])



def read_owned(path, maximum):
    st = path.lstat()
    require(st.st_uid == os.getuid() and st.st_nlink == 1, "OWNED_SINGLE_LINK")
    return read_regular(path, maximum)


def chunk_plan(size):
    require(type(size) is int and 0 < size <= INPUT["limits"]["log_bytes"], "LOG_EXTENT")
    width = INPUT["limits"]["raw_chunk_bytes"]
    plan = [(i, offset, min(width, size - offset))
            for i, offset in enumerate(range(0, size, width))]
    require(len(plan) <= INPUT["limits"]["chunks"], "CHUNK_COUNT")
    return plan


def validate_target(run, job):
    target = INPUT["target"]
    require(run.get("id") == target["run_id"] and run.get("run_attempt") == 1
            and run.get("head_sha") == target["controller"]
            and run.get("status") == "completed" and run.get("conclusion") == "success"
            and run.get("event") == "push" and run.get("head_branch") == INPUT["branch"]
            and run.get("repository", {}).get("id") == INPUT["repository_id"]
            and run.get("repository", {}).get("full_name") == REPOSITORY,
            "EXACT_COMPLETED_COLLECTOR_RUN")
    require(run.get("path", "").split("@", 1)[0] == target["workflow_path"],
            "EXACT_COLLECTOR_WORKFLOW")
    require(job.get("id") == target["job_id"] and job.get("run_id") == target["run_id"]
            and job.get("head_sha") == target["controller"] and job.get("name") == target["job_name"]
            and job.get("status") == "completed" and job.get("conclusion") == "success",
            "EXACT_COMPLETED_COLLECTOR_JOB")
    require(isinstance(job.get("steps"), list)
            and [{k: step.get(k) for k in ("number", "name", "status", "conclusion")}
                 for step in job["steps"]] == target["expected_steps"], "EXACT_COMPLETE_COLLECTOR_STEPS")
    return {"run_id": run["id"], "attempt": 1, "job_id": job["id"],
            "controller": run["head_sha"], "run_status": run["status"],
            "run_conclusion": run["conclusion"], "job_status": job["status"],
            "job_conclusion": job["conclusion"]}


def context(event, env):
    head = env.get("GITHUB_SHA", "")
    require(re.fullmatch("[0-9a-f]{40}", head) is not None
            and head != INPUT["control_parent"], "RELAY_CONTROLLER")
    require(env.get("GITHUB_REPOSITORY") == REPOSITORY
            and env.get("GITHUB_EVENT_NAME") == "push"
            and env.get("GITHUB_REF") == "refs/heads/" + INPUT["branch"]
            and env.get("GITHUB_RUN_ATTEMPT") == "1"
            and env.get("GITHUB_JOB") == "relay"
            and env.get("GITHUB_ACTOR_ID") == str(INPUT["actor_id"]),
            "RELAY_WORKFLOW_CONTEXT")
    require(env.get("GITHUB_WORKFLOW_REF") == REPOSITORY + "/" + INPUT["workflow_path"]
            + "@refs/heads/" + INPUT["branch"], "RELAY_WORKFLOW_PATH")
    require(re.fullmatch("[1-9][0-9]{0,19}", env.get("GITHUB_RUN_ID", "")) is not None,
            "RELAY_RUN_ID")
    require(event.get("created") is False and event.get("deleted") is False
            and event.get("forced") is False and event.get("before") == INPUT["control_parent"]
            and event.get("after") == head and event.get("ref") == env["GITHUB_REF"]
            and event.get("repository", {}).get("id") == INPUT["repository_id"]
            and event.get("repository", {}).get("full_name") == REPOSITORY
            and event.get("sender", {}).get("id") == INPUT["actor_id"],
            "EXACT_RELAY_UPDATE_EVENT")
    return head, int(env["GITHUB_RUN_ID"])


def validate_grant(grant, helper_pin, now):
    require(grant.get("schema") == "p196.collector-job-log-relay.grant.v1"
            and grant.get("enabled") is True and grant.get("authorizer") == "/root",
            "GENUINE_RELAY_GRANT")
    require(grant.get("action") == "RELAY_ONE_FIXED_COLLECTOR_JOB_LOG_TO_IMMUTABLE_BLOBS"
            and grant.get("repository") == REPOSITORY
            and grant.get("branch") == INPUT["branch"]
            and grant.get("control_parent") == INPUT["control_parent"]
            and grant.get("input") == INPUT_PIN and grant.get("helper") == helper_pin,
            "GRANT_FIXED_SUBJECT")
    require(grant.get("target") == INPUT["target"]
            and grant.get("transfer_scope") == INPUT["transfer_scope"],
            "GRANT_FIXED_LOG_AND_BLOB_BUDGET")
    for key in ("source_packet", "Root_source_review", "independent_source_review", "Root_INPUT"):
        require(pin_shape(grant.get(key)), "GENUINE_RELAY_SOURCE_INPUT")
    ownership = grant.get("ownership", {})
    require(ownership.get("executor") == "879"
            and pin_shape(ownership.get("complete_current_receipts"))
            and all(type(ownership.get(k)) is int and ownership[k] > 0
                    for k in ("assembly_fence", "transport_fence", "organization_fence")),
            "GENUINE_RELAY_OWNERSHIP")
    start, end = timestamp(grant.get("issued_at")), timestamp(grant.get("expires_at"))
    require(start <= now < end and 0 < end - start <= 1800, "FINITE_RELAY_GRANT")
    require(isinstance(grant.get("nonce"), str)
            and re.fullmatch("[A-Za-z0-9_-]{20,96}", grant["nonce"]), "RELAY_NONCE")
    require(grant.get("one_activation_only") is True
            and grant.get("one_run_attempt_only") is True
            and grant.get("reset_old_grants") is False
            and grant.get("downloaded_content_execution") is False
            and grant.get("original_native_acceptance") is False,
            "RELAY_AUTHORITY_BOUNDARY")
    return end


def file_identity(path, maximum):
    st = path.lstat()
    require(stat.S_ISREG(st.st_mode) and st.st_uid == os.getuid()
            and st.st_nlink == 1 and 0 < st.st_size <= maximum, "LOG_FILE_SHAPE")
    a, b = hashlib.sha1(), hashlib.sha256()
    a.update(b"blob " + str(st.st_size).encode("ascii") + b"\0")
    count = 0
    fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
    try:
        require(stable(os.fstat(fd)) == stable(st), "LOG_HASH_OPEN")
        with os.fdopen(fd, "rb", closefd=False) as stream:
            while True:
                data = stream.read(65536)
                if not data:
                    break
                count += len(data)
                require(count <= maximum, "LOG_HASH_BOUND")
                a.update(data)
                b.update(data)
        require(count == st.st_size and stable(os.fstat(fd)) == stable(st)
                and stable(path.lstat()) == stable(st), "LOG_HASH_STABLE")
    finally:
        os.close(fd)
    return {"bytes": count, "git_blob": a.hexdigest(), "sha256": b.hexdigest()}


def content_length(response, maximum):
    length = response.headers.get("Content-Length")
    if length is None:
        return None
    require(isinstance(length, str) and re.fullmatch("[0-9]{1,10}", length)
            and int(length) <= maximum, "CONTENT_LENGTH_BOUND")
    return int(length)



class Relay:
    def __init__(self, root, grant_raw, helper_raw, env):
        self.root, self.env = root, env
        self.helper_pin = identity(helper_raw)
        self.grant_raw, self.grant = grant_raw, parse_json(grant_raw)
        self.expires = validate_grant(self.grant, self.helper_pin, time.time())
        self.head, self.run_id = context(parse_json(read_owned(
            Path(env["GITHUB_EVENT_PATH"]), INPUT["limits"]["metadata_total_bytes"])), env)
        self.token = os.environ.pop("GITHUB_TOKEN", "")
        require(20 <= len(self.token) <= 4096, "MISSING_JOB_TOKEN")
        require(shutil.disk_usage(root).free >= INPUT["limits"]["minimum_free_bytes"],
                "DISK_HEADROOM")
        self.started = time.monotonic()
        self.opener = urllib.request.build_opener(
            urllib.request.ProxyHandler({}), NoRedirect(),
            urllib.request.HTTPSHandler(context=ssl.create_default_context()))
        self.seen_gets, self.allowed_gets = set(), set()
        self.commit_url = API + "/git/commits/" + self.head
        self.ref_url = API + "/git/ref/heads/" + urllib.parse.quote(INPUT["branch"], safe="/")
        self.runs_url = API + "/actions/runs?head_sha=" + self.head + "&event=push&per_page=2"
        self.run_url = API + "/actions/runs/" + str(INPUT["target"]["run_id"])
        self.job_url = API + "/actions/jobs/" + str(INPUT["target"]["job_id"])
        self.allowed_gets.update((self.commit_url, self.ref_url, self.runs_url,
                                 self.run_url, self.job_url, LOG_URL))
        self.state = {"schema": "p196.collector-job-log-relay.manifest.v1",
            "status": "PREPARED_NO_REQUEST", "relay_controller": self.head,
            "relay_run_id": self.run_id, "relay_attempt": 1,
            "helper": self.helper_pin, "input": INPUT_PIN, "grant": identity(grant_raw),
            "target": INPUT["target"], "previous_readonly_grant": INPUT["previous_readonly_grant"],
            "permission": {"contents": "write", "actions": "read",
                           "only_repository_write_endpoint": "/repos/" + REPOSITORY + "/git/blobs",
                           "other_repository_mutations": 0},
            "counts": {"metadata_GETs": 0, "collector_LOG_GETs": 0,
                       "signed_delivery_GETs": 0, "git_blob_POSTs": 0,
                       "confirmed_blobs": 0, "original_FULL_LOG_GETs": 0,
                       "original_ZIP_GETs": 0, "artifact_GETs": 0, "retries": 0},
            "bytes": {"log_received": 0, "metadata_received": 0,
                      "POST_request": 0, "POST_response": 0, "aggregate_bodies": 0},
            "metadata": [], "target_observation": None, "whole_log": None,
            "chunks": [], "last_http": None, "error_code": None,
            "complete": False, "automatic_retry": False,
            "downloaded_content_executed": False, "native_commands": 0,
            "native_acceptance": False}
        self.checkpoint()

    def remaining(self):
        value = min(INPUT["limits"]["work_seconds"] - (time.monotonic() - self.started),
                    self.expires - time.time())
        require(value > 0, "FINITE_RELAY_DEADLINE")
        return value

    def arm(self, maximum=None):
        remaining = self.remaining()
        signal.setitimer(signal.ITIMER_REAL, min(remaining, maximum or remaining))

    def checkpoint(self):
        raw = encode(self.state)
        require(len(raw) <= INPUT["limits"]["manifest_bytes"], "MANIFEST_BOUND")
        no_secrets(raw, self.token)
        temporary, final = self.root / "manifest.next", self.root / "manifest.json"
        if final.exists():
            read_owned(final, INPUT["limits"]["manifest_bytes"])
        fd = os.open(temporary, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
        with os.fdopen(fd, "wb") as out:
            out.write(raw)
            out.flush()
            os.fsync(out.fileno())
        os.replace(temporary, final)
        dfd = os.open(self.root, os.O_RDONLY | os.O_DIRECTORY | os.O_NOFOLLOW)
        try:
            os.fsync(dfd)
        finally:
            os.close(dfd)

    def charge(self, count, bucket=None):
        require(type(count) is int and count >= 0, "TRANSFER_COUNT")
        total = self.state["bytes"]["aggregate_bodies"] + count
        require(total <= INPUT["limits"]["aggregate_body_transfer_bytes"], "AGGREGATE_TRANSFER_BOUND")
        self.state["bytes"]["aggregate_bodies"] = total
        if bucket:
            self.state["bytes"][bucket] += count

    def request(self, method, url, label, data=None, delivery=False):
        self.remaining()
        if delivery:
            require(method == "GET" and data is None, "SIGNED_DELIVERY_METHOD")
            delivery_url(url)
        else:
            require((method == "GET" and data is None and url in self.allowed_gets)
                    or (method == "POST" and url == BLOB_URL and type(data) is bytes),
                    "EXACT_ENDPOINT_ALLOWLIST")
            require(urllib.parse.urlsplit(url).scheme == "https"
                    and urllib.parse.urlsplit(url).netloc == "api.github.com",
                    "AUTHENTICATED_API_ORIGIN")
        if method == "GET":
            require(url not in self.seen_gets, "NO_GET_RETRY")
            self.seen_gets.add(url)
        headers = {"Accept": "application/octet-stream" if delivery else "application/vnd.github+json",
                   "Accept-Encoding": "identity", "User-Agent": "p196-fixed-collector-log-relay"}
        if not delivery:
            headers["Authorization"] = "Bearer " + self.token
            headers["X-GitHub-Api-Version"] = "2026-03-10"
        if method == "POST":
            headers["Content-Type"] = "application/json"
        self.state["last_http"] = {"label": label, "status": None,
                                  "outcome": "REQUEST_RESERVED_OR_UNKNOWN"}
        self.checkpoint()
        req = urllib.request.Request(url, data=data, headers=headers, method=method)
        try:
            response = self.opener.open(req, timeout=min(30, self.remaining()))
        except urllib.error.HTTPError as error:
            response = error
        try:
            require(len(response.headers.items()) <= INPUT["limits"]["HTTP_headers"]
                    and sum(len(str(k)) + len(str(v)) for k, v in response.headers.items())
                    <= INPUT["limits"]["HTTP_header_bytes"], "RESPONSE_HEADER_BOUND")
            self.state["last_http"] = http_response_evidence(response, label, not delivery)
            return response
        except BaseException:
            response.close()
            raise

    def reject_response(self, response):
        remaining = min(4097, INPUT["limits"]["aggregate_body_transfer_bytes"]
                        - self.state["bytes"]["aggregate_bodies"])
        diagnostic = metadata_rejection_evidence(response, remaining)
        body = diagnostic["body"]["identity"]
        if body is not None:
            self.charge(body["bytes"])
        self.state["last_http"]["rejected_response"] = diagnostic
        raise Stop("HTTP_REJECTED_NO_RETRY")

    def response_bytes(self, response, maximum, bucket=None):
        require(response.headers.get("Content-Encoding", "identity") == "identity",
                "RESPONSE_ENCODING")
        expected = content_length(response, maximum)
        parts, total = [], 0
        while expected is None or total < expected:
            self.remaining()
            require(total < maximum, "RESPONSE_EOF_UNPROVEN_AT_LIMIT")
            data = response.read(min(65536, maximum - total,
                                     expected - total if expected is not None else maximum))
            require(type(data) is bytes, "HTTP_READ_TYPE")
            self.charge(len(data), bucket)
            total += len(data)
            require(total <= maximum and (expected is None or total <= expected),
                    "RESPONSE_BODY_BOUND")
            if not data:
                break
            parts.append(data)
        require(expected is None or total == expected, "COMPLETE_RESPONSE_EXTENT")
        raw = b"".join(parts)
        no_secrets(raw, self.token)
        return raw

    def metadata_get(self, url, label):
        counts = self.state["counts"]
        require(counts["metadata_GETs"] < INPUT["limits"]["metadata_GETs"],
                "METADATA_GET_BOUND")
        counts["metadata_GETs"] += 1
        self.arm(30)
        response = None
        try:
            response = self.request("GET", url, label)
            if response.code != 200:
                self.reject_response(response)
            remaining = INPUT["limits"]["metadata_total_bytes"] - self.state["bytes"]["metadata_received"]
            raw = self.response_bytes(response, min(INPUT["limits"]["metadata_response_bytes"], remaining),
                                      "metadata_received")
            value = parse_json(raw)
            self.state["metadata"].append({"label": label, "identity": identity(raw),
                                          "complete_base64": base64.b64encode(raw).decode("ascii")})
            self.checkpoint()
            return value
        finally:
            if response is not None:
                response.close()
            self.arm()


    def authenticate(self):
        commit = self.metadata_get(self.commit_url, "relay-commit")
        require(commit.get("sha") == self.head
                and [p.get("sha") for p in commit.get("parents", [])] == [INPUT["control_parent"]],
                "RELAY_SOLE_EXPECTED_PARENT")
        root_sha = commit.get("tree", {}).get("sha", "")
        require(re.fullmatch("[0-9a-f]{40}", root_sha), "ROOT_SHA")
        root_url = API + "/git/trees/" + root_sha
        self.allowed_gets.add(root_url)
        root = self.metadata_get(root_url, "relay-root")
        require(root.get("sha") == root_sha and root.get("truncated") is False, "COMPLETE_ROOT")
        controls = [x for x in root.get("tree", []) if x.get("path") == "controls"]
        require(len(controls) == 1 and controls[0].get("type") == "tree"
                and controls[0].get("mode") == "040000", "CONTROLS_TREE")
        controls_url = API + "/git/trees/" + controls[0]["sha"]
        self.allowed_gets.add(controls_url)
        tree = self.metadata_get(controls_url, "relay-controls")
        require(tree.get("sha") == controls[0]["sha"] and tree.get("truncated") is False,
                "COMPLETE_CONTROLS")
        rows = tree.get("tree", [])
        wanted = INPUT["preserved_controls"] + [
            {"path": INPUT["paths"]["helper"].split("/")[-1], "mode": "100644", "type": "blob",
             "sha": self.helper_pin["git_blob"], "size": self.helper_pin["bytes"]},
            {"path": INPUT["paths"]["input"].split("/")[-1], "mode": "100644", "type": "blob",
             "sha": INPUT_PIN["git_blob"], "size": INPUT_PIN["bytes"]},
            {"path": INPUT["paths"]["grant"].split("/")[-1], "mode": "100644", "type": "blob",
             "sha": identity(self.grant_raw)["git_blob"], "size": len(self.grant_raw)}]
        normalize = lambda values: sorted(
            [{k: row.get(k) for k in ("path", "mode", "type", "sha", "size")} for row in values],
            key=lambda row: row["path"])
        require(normalize(rows) == normalize(wanted), "EXACT_CURRENT_AND_PRESERVED_CONTROLS")
        ref = self.metadata_get(self.ref_url, "relay-current-ref")
        require(ref.get("ref") == "refs/heads/" + INPUT["branch"]
                and ref.get("object", {}).get("type") == "commit"
                and ref.get("object", {}).get("sha") == self.head, "CURRENT_REMOTE_HEAD")
        runs = self.metadata_get(self.runs_url, "only-relay-run")
        require(runs.get("total_count") == 1 and len(runs.get("workflow_runs", [])) == 1,
                "ONE_RELAY_PUSH_RUN")
        current = runs["workflow_runs"][0]
        require(current.get("id") == self.run_id and current.get("head_sha") == self.head
                and current.get("run_attempt") == 1 and current.get("event") == "push"
                and current.get("path", "").split("@", 1)[0] == INPUT["workflow_path"],
                "CURRENT_RELAY_RUN")
        run = self.metadata_get(self.run_url, "target-complete-run")
        job = self.metadata_get(self.job_url, "target-complete-job")
        self.state["target_observation"] = validate_target(run, job)
        self.state["status"] = "TARGET_AUTHENTICATED_NO_LOG_REQUEST"
        self.checkpoint()

    def download(self):
        counts = self.state["counts"]
        require(counts["collector_LOG_GETs"] == 0 and self.state["target_observation"] is not None,
                "ONE_AUTHENTICATED_COLLECTOR_LOG")
        counts["collector_LOG_GETs"] = 1
        self.state["status"] = "COLLECTOR_LOG_REQUEST_RESERVED"
        self.arm(30)
        response = None
        try:
            response = self.request("GET", LOG_URL, "fixed-collector-job-log")
            if response.code == 302:
                url = delivery_url(response.headers.get("Location"))
                response.close()
                response = None
                require(counts["signed_delivery_GETs"] == 0, "ONE_SIGNED_DELIVERY")
                counts["signed_delivery_GETs"] = 1
                self.arm(INPUT["limits"]["delivery_seconds"])
                response = self.request("GET", url, "fixed-log-delivery", delivery=True)
            else:
                self.arm(INPUT["limits"]["delivery_seconds"])
            if response.code != 200:
                self.reject_response(response)
            require(response.headers.get("Content-Encoding", "identity") == "identity",
                    "LOG_ENCODING")
            length = content_length(response, INPUT["limits"]["log_bytes"])
            require(length is None or length > 0, "NONEMPTY_LOG_LENGTH")
            path = self.root / "collector.log"
            fd = os.open(path, os.O_WRONLY | os.O_CREAT | os.O_EXCL | os.O_NOFOLLOW, 0o600)
            decoder, carry, size = codecs.getincrementaldecoder("utf-8")("strict"), b"", 0
            with os.fdopen(fd, "wb") as out:
                while length is None or size < length:
                    self.remaining()
                    require(size < INPUT["limits"]["log_bytes"], "LOG_EOF_UNPROVEN_AT_LIMIT")
                    data = response.read(min(65536, INPUT["limits"]["log_bytes"] - size,
                                             length - size if length is not None else 65536))
                    require(type(data) is bytes, "LOG_READ_TYPE")
                    self.charge(len(data), "log_received")
                    size += len(data)
                    require(size <= INPUT["limits"]["log_bytes"]
                            and (length is None or size <= length), "LOG_BODY_BOUND")
                    if not data:
                        break
                    no_secrets(carry + data, self.token)
                    carry = (carry + data)[-8192:]
                    decoder.decode(data, final=False)
                    out.write(data)
                decoder.decode(b"", final=True)
                require(size > 0 and (length is None or size == length), "COMPLETE_LOG_EXTENT")
                out.flush()
                os.fsync(out.fileno())
            self.state["whole_log"] = file_identity(path, INPUT["limits"]["log_bytes"])
            self.state["status"] = "WHOLE_LOG_HELD_NO_PUBLICATION"
            self.checkpoint()
            return path
        finally:
            if response is not None:
                response.close()
            self.arm()

    def publish_chunk(self, index, offset, raw):
        self.remaining()
        require(type(raw) is bytes and 0 < len(raw) <= INPUT["limits"]["raw_chunk_bytes"],
                "RAW_CHUNK_BOUND")
        no_secrets(raw, self.token)
        encoded = base64.b64encode(raw)
        require(len(encoded) <= INPUT["limits"]["encoded_chunk_bytes"], "ENCODED_CHUNK_BOUND")
        raw_pin, encoded_pin = identity(raw), identity(encoded)
        counts = self.state["counts"]
        require(counts["git_blob_POSTs"] < 86 and index == len(self.state["chunks"]),
                "POST_COUNT_AND_ORDER")
        body = json.dumps({"encoding": "utf-8", "content": encoded.decode("ascii")},
                          separators=(",", ":"), ensure_ascii=True).encode("ascii")
        self.charge(len(body), "POST_request")
        counts["git_blob_POSTs"] += 1
        row = {"index": index, "offset": offset, "raw": raw_pin, "encoded": encoded_pin,
               "encoding": "ASCII_BASE64_TEXT", "returned_git_blob": None,
               "publication": "RESERVED_OR_UNKNOWN_NO_RETRY"}
        self.state["chunks"].append(row)
        self.state["status"] = "PUBLICATION_IN_PROGRESS"
        self.arm(30)
        response = None
        try:
            response = self.request("POST", BLOB_URL, "git-blob-" + str(index), data=body)
            if response.code != 201:
                self.reject_response(response)
            answer_raw = self.response_bytes(response, INPUT["limits"]["POST_response_bytes"],
                                             "POST_response")
            answer = parse_json(answer_raw)
            require(answer.get("sha") == encoded_pin["git_blob"]
                    and answer.get("url") == BLOB_URL + "/" + encoded_pin["git_blob"],
                    "EXACT_CREATED_ENCODED_GIT_BLOB")
            row["returned_git_blob"] = answer["sha"]
            row["publication"] = "CONFIRMED_201_EXACT_SHA"
            counts["confirmed_blobs"] += 1
            self.checkpoint()
        finally:
            if response is not None:
                response.close()
            self.arm()

    def publish(self, path):
        before = path.lstat()
        require(self.state["whole_log"] == file_identity(path, INPUT["limits"]["log_bytes"]),
                "WHOLE_LOG_BEFORE_PUBLICATION")
        fd = os.open(path, os.O_RDONLY | os.O_NOFOLLOW)
        try:
            require(stable(os.fstat(fd)) == stable(before), "PUBLICATION_OPEN_STABLE")
            with os.fdopen(fd, "rb", closefd=False) as stream:
                for index, offset, length in chunk_plan(before.st_size):
                    raw = stream.read(length)
                    require(len(raw) == length, "COMPLETE_RAW_CHUNK")
                    self.publish_chunk(index, offset, raw)
                require(stream.read(1) == b"", "NO_EXTRA_LOG_BYTES")
            require(stable(os.fstat(fd)) == stable(before) == stable(path.lstat()),
                    "LOG_UNCHANGED_DURING_PUBLICATION")
        finally:
            os.close(fd)
        require(self.state["counts"]["confirmed_blobs"] == len(chunk_plan(before.st_size))
                and sum(x["raw"]["bytes"] for x in self.state["chunks"]) == before.st_size,
                "COMPLETE_CHUNK_DOMAIN")
        self.state["status"] = "COMPLETE_FIXED_COLLECTOR_LOG_PUBLISHED_AS_IMMUTABLE_DATA"
        self.state["complete"] = True
        self.checkpoint()


def frame_lines(files, context_record):
    require(0 < len(files) <= INPUT["limits"]["max_carrier_files"], "OUTPUT_FILE_COUNT")
    identifiers, lines, manifests = set(), [], []
    def append(value):
        line = MARKER.encode("ascii") + canonical(value) + b"\n"
        require(len(line) <= 40000, "FRAME_LINE_BOUND")
        lines.append(line)
    append({"type": "BEGIN", "schema": "p196.collector-job-log-relay.frames.v1",
            "context": context_record, "files": len(files), "chunk_bytes": INPUT["limits"]["frame_chunk_bytes"]})
    for file_id, role, path, data in files:
        require(file_id not in identifiers and re.fullmatch("[a-z0-9-]{1,40}", file_id), "FILE_ID")
        identifiers.add(file_id)
        descriptor = {"id": file_id, "role": role, "path": path, "identity": identity(data),
                      "chunks": math.ceil(len(data) / INPUT["limits"]["frame_chunk_bytes"])}
        manifests.append(descriptor)
        append({"type": "FILE", **descriptor})
        for index, offset in enumerate(range(0, len(data), INPUT["limits"]["frame_chunk_bytes"])):
            part = data[offset:offset + INPUT["limits"]["frame_chunk_bytes"]]
            append({"type": "CHUNK", "id": file_id, "index": index, "offset": offset,
                    "bytes": len(part), "sha256": hashlib.sha256(part).hexdigest(),
                    "base64": base64.b64encode(part).decode("ascii")})
        append({"type": "FILE_END", "id": file_id, "identity": identity(data), "chunks": descriptor["chunks"]})
    prior = b"".join(lines)
    append({"type": "END", "files": manifests, "prior_frames": len(lines),
            "prior_bytes": len(prior), "prior_sha256": hashlib.sha256(prior).hexdigest(),
            "complete": True, "native_acceptance": False})
    require(sum(map(len, lines)) <= INPUT["limits"]["application_log_bytes"] - 8192, "TOTAL_FRAMED_LOG_BOUND")
    return lines


def synthetic_tests(helper_raw):
    import io
    import socket
    import subprocess
    import tempfile
    forbidden = []
    def deny(*args, **kwargs):
        forbidden.append("FORBIDDEN_SIDE_EFFECT")
        raise Stop("FIXTURE_FORBIDDEN_SIDE_EFFECT")
    original = (socket.socket, socket.create_connection, subprocess.Popen,
                os.system, urllib.request.OpenerDirector.open)
    socket.socket = socket.create_connection = subprocess.Popen = os.system = deny
    urllib.request.OpenerDirector.open = deny
    tests = []
    def check(name, operation):
        try:
            operation()
            tests.append({"name": name, "pass": True})
        except BaseException as error:
            tests.append({"name": name, "pass": False, "error_code": safe_error(error)})
    def rejects(operation):
        try:
            operation()
        except (Stop, ValueError, UnicodeError):
            return
        raise Stop("EXPECTED_REJECTION")
    class Response:
        def __init__(self, data=b"{}", code=200, headers=None):
            self.data, self.code, self.position, self.closed = data, code, 0, False
            self.headers = {"Content-Length": str(len(data))}
            self.headers.update(headers or {})
        def read(self, maximum):
            value = self.data[self.position:self.position + maximum]
            self.position += len(value)
            return value
        def close(self):
            self.closed = True
    class Opener:
        def __init__(self, response=None, error=None):
            self.response, self.error, self.calls = response or Response(), error, []
        def open(self, request, timeout):
            self.calls.append(request)
            if self.error:
                raise self.error
            return self.response
    def session(opener=None):
        item = Relay.__new__(Relay)
        item.token = "SYNTHETIC_NONSECRET_TOKEN_123456789"
        item.remaining = lambda: 100.0
        item.arm = lambda maximum=None: None
        item.checkpoint = lambda: None
        item.allowed_gets, item.seen_gets = {LOG_URL}, set()
        item.opener = opener or Opener()
        item.state = {"counts": {"metadata_GETs": 0, "collector_LOG_GETs": 0,
            "signed_delivery_GETs": 0, "git_blob_POSTs": 0, "confirmed_blobs": 0},
            "bytes": {"log_received": 0, "metadata_received": 0,
                      "POST_request": 0, "POST_response": 0, "aggregate_bodies": 0},
            "metadata": [], "chunks": [], "last_http": None, "status": "FIXTURE",
            "target_observation": None}
        return item
    def valid_target():
        target = INPUT["target"]
        run = {"id": target["run_id"], "run_attempt": 1, "head_sha": target["controller"],
               "status": "completed", "conclusion": "success", "event": "push",
               "head_branch": INPUT["branch"],
               "repository": {"id": INPUT["repository_id"], "full_name": REPOSITORY},
               "path": target["workflow_path"]}
        job = {"id": target["job_id"], "run_id": target["run_id"], "run_attempt": 1,
               "head_sha": target["controller"], "status": "completed", "conclusion": "success",
               "name": target["job_name"], "steps": target["expected_steps"]}
        return run, job
    try:
        def partition_reassembly():
            data = bytes(range(251)) * 1700
            parts = [(i, offset, data[offset:offset + count])
                     for i, offset, count in chunk_plan(len(data))]
            require(b"".join(base64.b64decode(base64.b64encode(x), validate=True)
                             for _, _, x in parts) == data, "ROUNDTRIP")
            require(all(offset == i * 393216 and len(x) <= 393216
                        for i, offset, x in parts), "OFFSETS")
        check("partition_reassembly", partition_reassembly)
        def exact_boundaries():
            require(chunk_plan(393216) == [(0, 0, 393216)], "EXACT_CHUNK")
            require(chunk_plan(393217) == [(0, 0, 393216), (1, 393216, 1)], "NEXT_CHUNK")
            plan = chunk_plan(33554432)
            require(len(plan) == 86 and plan[-1] == (85, 33423360, 131072), "MAXIMUM_PLAN")
            rejects(lambda: chunk_plan(33554433))
            rejects(lambda: chunk_plan(0))
        check("partition_limits", exact_boundaries)
        def endpoint_allowlist():
            s = session()
            for method, url in (("PATCH", BLOB_URL), ("POST", API + "/git/refs"),
                                ("POST", API + "/git/trees"), ("GET", API + "/actions/artifacts/1/zip"),
                                ("GET", API + "/actions/jobs/162739530587/logs")):
                rejects(lambda method=method, url=url: s.request(method, url, "fixture", data=b"{}"))
            require(not s.opener.calls, "NO_FORBIDDEN_REQUEST")
            s.request("POST", BLOB_URL, "fixture", data=b"{}").close()
            require(len(s.opener.calls) == 1, "EXACT_BLOB_ENDPOINT")
        check("endpoint_allowlist", endpoint_allowlist)
        def fixed_target():
            run, job = valid_target()
            validate_target(run, job)
            for key, bad in (("head_sha", "0" * 40), ("status", "in_progress"),
                             ("conclusion", "failure"), ("id", 1)):
                wrong = dict(job)
                wrong[key] = bad
                rejects(lambda wrong=wrong: validate_target(run, wrong))
        check("fixed_completed_target", fixed_target)
        def secret_non_echo():
            token = "NONSECRET_FIXTURE_TOKEN_123456789"
            rejects(lambda: no_secrets(token.encode(), token))
            rejects(lambda: no_secrets(base64.b64encode(("x-access-token:" + token).encode()), token))
            require(token not in safe_error(RuntimeError(token + " https://example.invalid")), "ERROR_NON_ECHO")
            no_secrets(b"ordinary public log", token)
        check("token_non_echo", secret_non_echo)
        def get_unknown_no_retry():
            s = session(Opener(error=urllib.error.URLError("fixture transport")))
            try:
                s.request("GET", LOG_URL, "fixture")
            except urllib.error.URLError:
                pass
            rejects(lambda: s.request("GET", LOG_URL, "fixture"))
            require(len(s.opener.calls) == 1, "ONE_GET_ATTEMPT")
        check("get_transport_no_retry", get_unknown_no_retry)
        def post_unknown_count():
            s = session(Opener(error=urllib.error.URLError("fixture transport")))
            try:
                s.publish_chunk(0, 0, b"fixed bytes")
            except urllib.error.URLError:
                pass
            require(s.state["counts"]["git_blob_POSTs"] == 1
                    and s.state["counts"]["confirmed_blobs"] == 0
                    and len(s.opener.calls) == 1
                    and s.state["chunks"][0]["publication"] == "RESERVED_OR_UNKNOWN_NO_RETRY",
                    "UNKNOWN_POST_RETAINED")
        check("post_unknown_count", post_unknown_count)
        def exact_post_identity():
            raw = b"public fixture bytes"
            encoded = base64.b64encode(raw)
            expected = identity(encoded)
            response = Response(json.dumps({"sha": expected["git_blob"],
                                             "url": BLOB_URL + "/" + expected["git_blob"]}).encode(), 201)
            s = session(Opener(response))
            s.publish_chunk(0, 0, raw)
            body = parse_json(s.opener.calls[0].data)
            require(body == {"encoding": "utf-8", "content": encoded.decode("ascii")}
                    and s.state["chunks"][0]["returned_git_blob"] == expected["git_blob"]
                    and response.closed, "EXACT_POST_TEXT_IDENTITY")
        check("exact_post_identity", exact_post_identity)
        def response_bounds():
            s = session()
            response = Response(b"x" * 9)
            rejects(lambda: s.response_bytes(response, 8))
            require(response.position == 0, "LENGTH_REJECTED_BEFORE_READ")
            response = Response(b"abc")
            require(s.response_bytes(response, 3) == b"abc", "EXACT_SMALL_RESPONSE")
        check("response_body_bounds", response_bounds)
        def aggregate_bound():
            s = session()
            s.state["bytes"]["aggregate_bodies"] = INPUT["limits"]["aggregate_body_transfer_bytes"]
            rejects(lambda: s.charge(1))
            require(not s.opener.calls, "NO_CALL_AFTER_TRANSFER_CAP")
        check("aggregate_transfer_bound", aggregate_bound)
        def signed_delivery_auth():
            s = session()
            s.request("GET", "https://fixture.blob.core.windows.net/a?sig=fake", "fixture",
                      delivery=True).close()
            require(s.opener.calls[0].get_header("Authorization") is None, "NO_TOKEN_ON_DELIVERY")
            for url in ("http://fixture.blob.core.windows.net/a",
                        "https://api.github.com/a", "https://user:pass@fixture.blob.core.windows.net/a"):
                rejects(lambda url=url: delivery_url(url))
        check("signed_delivery_no_auth", signed_delivery_auth)
        def header_cleanup():
            r = Response(headers={"X-Oversize": "x" * 32769})
            s = session(Opener(r))
            rejects(lambda: s.request("GET", LOG_URL, "fixture"))
            require(r.closed, "REJECTED_RESPONSE_CLOSED")
        check("header_bound_cleanup", header_cleanup)
        def whole_file_identity():
            data = b"public fixture\n" * 1000
            with tempfile.TemporaryDirectory() as directory:
                path = Path(directory) / "log"
                fd = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY, 0o600)
                with os.fdopen(fd, "wb") as stream:
                    stream.write(data)
                require(file_identity(path, len(data)) == identity(data), "WHOLE_FILE_HASH")
        check("whole_file_identity", whole_file_identity)
        def publication_cap():
            s = session()
            s.state["counts"]["git_blob_POSTs"] = 86
            rejects(lambda: s.publish_chunk(0, 0, b"a"))
            require(not s.opener.calls, "NO_POST_87")
            rejects(lambda: validate_grant({"enabled": False}, identity(helper_raw), time.time()))
        check("publication_and_disabled_grant_caps", publication_cap)
    finally:
        socket.socket, socket.create_connection, subprocess.Popen, os.system, urllib.request.OpenerDirector.open = original
    require(len(tests) == 14, "EXACT_RELAY_FIXTURE_COUNT")
    result = {"schema": "p196.collector-job-log-relay.tests.v1", "helper": identity(helper_raw),
              "input": INPUT_PIN, "count": len(tests), "failed": sum(not x["pass"] for x in tests),
              "tests": tests, "forbidden_side_effects": forbidden,
              "LOG_requests": 0, "blob_POSTs": 0, "native_commands": 0}
    print("P196-COLLECTOR-LOG-RELAY-TESTS " + json.dumps(result, sort_keys=True), flush=True)
    return 0 if result["failed"] == 0 and not forbidden else 1


def finalize(root):
    if (root / "manifest.json").exists():
        raw = read_owned(root / "manifest.json", INPUT["limits"]["manifest_bytes"])
        value = parse_json(raw)
        require(value.get("schema") == "p196.collector-job-log-relay.manifest.v1"
                and value.get("target") == INPUT["target"], "FINAL_MANIFEST_SUBJECT")
    else:
        value = {"schema": "p196.collector-job-log-relay.manifest.v1",
                 "status": "NO_COMPLETE_MANIFEST_REQUEST_OUTCOME_UNKNOWN",
                 "target": INPUT["target"], "counts": None, "chunks": [],
                 "complete": False, "automatic_retry": False,
                 "disposition": "No missing result permits a repeat request or POST.",
                 "native_acceptance": False}
        raw = encode(value)
    context_record = {"relay_controller": os.environ.get("GITHUB_SHA"),
                      "relay_run_id": os.environ.get("GITHUB_RUN_ID"),
                      "target": INPUT["target"], "manifest": identity(raw),
                      "native_acceptance": False}
    for line in frame_lines([("manifest", "complete-relay-manifest",
                              "manifest.json", raw)], context_record):
        sys.stdout.buffer.write(line)
    sys.stdout.buffer.flush()
    return 0


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--self-test", action="store_true")
    parser.add_argument("--finalize", action="store_true")
    parser.add_argument("--input")
    parser.add_argument("--grant")
    parser.add_argument("--output")
    args = parser.parse_args()
    configure_resources(for_tests=args.self_test or args.finalize)
    helper_raw = read_owned(Path(__file__), 131072)
    if args.self_test:
        return synthetic_tests(helper_raw)
    require(args.output, "OUTPUT_REQUIRED")
    root = Path(args.output)
    require(root.is_absolute() and root.parent.resolve(strict=True) == root.parent
            and root.parent.stat().st_uid == os.getuid(), "OWNED_OUTPUT_PARENT")
    if args.finalize:
        if not root.exists():
            root.mkdir(mode=0o700)
        require(root.resolve(strict=True) == root and root.is_dir()
                and root.stat().st_uid == os.getuid(), "OWNED_FINAL_OUTPUT")
        return finalize(root)
    require(args.input and args.grant, "CONTROLS_REQUIRED")
    require(read_owned(Path(args.input), 16384) == EXPECTED_INPUT_TEXT.encode("utf-8"),
            "EXACT_INPUT_BYTES")
    grant_raw = read_owned(Path(args.grant), 65536)
    root.mkdir(mode=0o700)
    require(root.resolve(strict=True) == root, "NO_OUTPUT_SYMLINK")
    relay = None
    try:
        relay = Relay(root, grant_raw, helper_raw, dict(os.environ))
        relay.authenticate()
        relay.publish(relay.download())
        return 0
    except BaseException as error:
        if relay is not None:
            relay.state["status"] = "PARTIAL_OR_UNKNOWN_STOPPED_NO_RETRY"
            relay.state["error_code"] = safe_error(error)
            relay.state["complete"] = False
            relay.state["partial_disposition"] = (
                "Keep every confirmed blob and every expected SHA with an unknown POST outcome. "
                "No failed or missing response authorizes a repeated LOG request or POST.")
            try:
                relay.checkpoint()
            except BaseException:
                pass
        return 1


if __name__ == "__main__":
    try:
        exit_code = main()
    except BaseException as error:
        print("P196-COLLECTOR-LOG-RELAY-ERROR " + safe_error(error), flush=True)
        exit_code = 1
    sys.exit(exit_code)
