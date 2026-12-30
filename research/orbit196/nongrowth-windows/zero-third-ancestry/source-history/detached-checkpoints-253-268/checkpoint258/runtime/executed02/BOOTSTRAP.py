#!/usr/bin/env python3
"""Root949 3410 bootstrap TEMPLATE. No authorization is embedded."""
import ast
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import signal
import subprocess
import sys
import time
import urllib.error
import urllib.parse
import urllib.request

REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "ci/root949-three-four-ten-native"
ACTIVATION_PATH = "research/checkpoints/manager949/native3410/ACTIVATION.json"
COMMIT_MESSAGE = "Activate Root949 3410 native first entry [root949-activate-3410]"
MODULE = "P196.Direct196Nongrowth.KFourUnitFourThreeFourTenAncestryCore"
TASK_ID = "p196-root949-three-four-ten-ancestry-core-native"
COMMENT_ID = 8210618188
COMMENT_AUTHOR_ID = 128518157
COMMENT_AUTHOR_LOGIN = "sodium-qed"
COMMENT_ISSUE_URL = "https://api.github.com/repos/taco-jpg/p196-algorithm/issues/506"
BEGIN = "<!-- ROOT949_NATIVE3410_AUTHORIZATION_BEGIN -->"
END = "<!-- ROOT949_NATIVE3410_AUTHORIZATION_END -->"
SOURCE = {"bytes": 13330, "sha256": "107ecaf68773696d0cdfbadeb652f0a82b2451716560b3df6ccfd1047f1aa060", "git_blob": "984c899fe99dbe2daed9c866a0d0a2addbe24c68"}
AUDIT = {"bytes": 1352, "sha256": "74594f7ab58106e5f0eb47596794b6e77af0943fbf9cec4a40b3f30bf49aef09", "git_blob": "21b2a05ffd6ef0524d96654f55e4b32e947f7d6f"}
RUNNER_PIN = {"bytes":41395,"sha256":"2bb034f3f3ed59c41c61e87c57c3a98b916bc5a943da627709cb3b27fd844528","git_blob":"1e6e640c943d9c33489ffd422d852f5b7ea892d9"}
MANIFEST_PIN = {"bytes":13400,"sha256":"3fd00ccb6b71c220a89eeb14f6b4d5c711bb900019a6a7447f757cb20391b55d","git_blob":"90a7689f7276010c7f32fa29d82f1546659866da"}
MAX_API_JSON = 2 * 1024 * 1024
POLL_SECONDS = 120
POLL_INTERVAL = 5

class Rejected(Exception):
    pass

def require(ok, code):
    if not ok:
        raise Rejected(code)

def unique_json(raw):
    def pairs(items):
        result = {}
        for key, value in items:
            require(key not in result, "DUPLICATE_JSON_KEY")
            result[key] = value
        return result
    try:
        return json.loads(raw, object_pairs_hook=pairs)
    except Rejected:
        raise
    except (ValueError, TypeError, UnicodeError):
        raise Rejected("INVALID_JSON")

def identity(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob": hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()}

def valid_pin(pin):
    require(type(pin) is dict and set(pin) == {"bytes", "sha256", "git_blob"}, "PIN_FIELDS")
    require(type(pin["bytes"]) is int and 0 < pin["bytes"] <= 1024 * 1024, "PIN_SIZE_OR_UNSUBSTITUTED_TEMPLATE")
    require(type(pin["sha256"]) is str and re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]), "PIN_SHA256")
    require(type(pin["git_blob"]) is str and re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"]), "PIN_GIT")
    return pin

def write_new(path, raw):
    with path.open("xb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())

BOOT = Path(__file__).resolve().parent
REPORT = {"schema": "P196_ROOT949_3410_BOOTSTRAP_V1",
          "status": "BOOTSTRAP_ENTERED", "controller_dispatch": "NOT_STARTED",
          "native_admission": False, "observations": [], "started_unix_ns": time.time_ns()}
START = time.monotonic()

def save():
    REPORT["elapsed_seconds"] = time.monotonic() - START
    raw = (json.dumps(REPORT, sort_keys=True, indent=2) + "\n").encode("utf-8")
    pending = BOOT / ".BOOTSTRAP.json.pending"
    with pending.open("wb") as stream:
        stream.write(raw)
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(pending, BOOT / "BOOTSTRAP.json")

def observe(phase, **details):
    REPORT["observations"].append({"phase": phase, "elapsed_seconds": time.monotonic() - START, **details})
    save()

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        raise Rejected("API_REDIRECT_REJECTED")

OPENER = urllib.request.build_opener(NoRedirect())

def api_get(path, authenticated, timeout=8):
    require(path.startswith("/repos/" + REPOSITORY + "/"), "API_PATH")
    url = "https://api.github.com" + path
    require(urllib.parse.urlsplit(url).hostname == "api.github.com", "API_ORIGIN")
    headers = {"Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28",
               "User-Agent": "P196-Root949-Native3410-Bootstrap"}
    if authenticated:
        token = os.environ.get("GH_READ_TOKEN")
        require(type(token) is str and bool(token), "MISSING_READ_TOKEN")
        headers["Authorization"] = "Bearer " + token
    request = urllib.request.Request(url, headers=headers, method="GET")
    try:
        with OPENER.open(request, timeout=max(0.1, min(8, timeout))) as response:
            require(response.status == 200 and response.geturl() == url, "API_RESPONSE_ORIGIN")
            raw = response.read(MAX_API_JSON + 1)
            require(len(raw) <= MAX_API_JSON, "API_RESPONSE_TOO_LARGE")
            return unique_json(raw)
    except urllib.error.HTTPError as error:
        raise Rejected("API_HTTP_" + str(error.code))
    except urllib.error.URLError:
        raise Rejected("API_TRANSPORT")
    except TimeoutError:
        raise Rejected("API_TIMEOUT")

def fetch_blob(pin, label):
    valid_pin(pin)
    value = api_get("/repos/" + REPOSITORY + "/git/blobs/" + pin["git_blob"], True)
    require(type(value) is dict and value.get("encoding") == "base64", label + "_API_ENCODING")
    require(value.get("sha") == pin["git_blob"] and value.get("size") == pin["bytes"], label + "_API_IDENTITY")
    try:
        raw = base64.b64decode("".join(value["content"].split()), validate=True)
    except (ValueError, TypeError, KeyError):
        raise Rejected(label + "_BASE64")
    require(identity(raw) == pin, label + "_BYTE_IDENTITY")
    observe(label + "_VERIFIED", identity=pin)
    return raw

def timeout_signal(_signum, _frame):
    raise Rejected("BOOTSTRAP_SECTION_DEADLINE")

def check_claim(claim, fence):
    require(type(claim) is dict, "CLAIM_TYPE")
    require(claim.get("taskId") == TASK_ID and claim.get("agentNumber") == 949
            and type(claim.get("agentNumber")) is int and claim.get("owner") == "bowen", "CLAIM_PRINCIPAL")
    require(claim.get("status") == "active", "CLAIM_STATUS")
    require(type(fence) is int and fence > 0 and type(claim.get("fence")) is int
            and claim["fence"] == fence, "CLAIM_FENCE")
    require(type(claim.get("expiresAt")) is int and claim["expiresAt"] > time.time_ns() // 1000000, "CLAIM_EXPIRED")
    require(claim.get("resultEventId") is None, "CLAIM_ALREADY_FINISHED")

def poll_binding(trigger, run_id, head):
    deadline = time.monotonic() + POLL_SECONDS
    count = 0
    signal.setitimer(signal.ITIMER_REAL, POLL_SECONDS)
    try:
        while time.monotonic() < deadline:
            count += 1
            try:
                comment = api_get("/repos/" + REPOSITORY + "/issues/comments/" + str(COMMENT_ID),
                                  False, max(0.1, deadline - time.monotonic()))
            except Rejected as error:
                if not str(error).startswith(("API_HTTP_", "API_TRANSPORT", "API_TIMEOUT")):
                    raise
                observe("WAITING_COMMENT", poll=count, response_code=str(error))
                time.sleep(min(POLL_INTERVAL, max(0, deadline - time.monotonic())))
                continue
            require(comment.get("id") == COMMENT_ID and comment.get("issue_url") == COMMENT_ISSUE_URL, "COMMENT_IDENTITY")
            user = comment.get("user", {})
            require(user.get("id") == COMMENT_AUTHOR_ID and user.get("login") == COMMENT_AUTHOR_LOGIN, "COMMENT_AUTHOR")
            text = comment.get("body")
            require(type(text) is str, "COMMENT_BODY_TYPE")
            reason = "MARKERS_NOT_UNIQUE"
            if text.count(BEGIN) == 1 and text.count(END) == 1 and text.index(BEGIN) < text.index(END):
                raw = text.split(BEGIN, 1)[1].split(END, 1)[0].strip().encode("utf-8")
                require(len(raw) <= 65536, "BINDING_TOO_LARGE")
                try:
                    binding = unique_json(raw)
                except Rejected:
                    binding = None
                    reason = "BINDING_JSON_NOT_READY"
                if type(binding) is dict:
                    matches = (str(binding.get("run_id")) == run_id
                               and type(binding.get("run_attempt")) is int
                               and binding["run_attempt"] == 1
                               and binding.get("expected_head_sha") == head
                               and binding.get("nonce") == trigger["nonce"])
                    if matches:
                        write_new(BOOT / "OBSERVED_BINDING.json", raw)
                        require(binding.get("status") == "AUTHORIZED_ONE_NATIVE_RUN", "BINDING_STATUS")
                        require(binding.get("module") == MODULE, "BINDING_MODULE")
                        require(type(binding.get("expected_proof_stages")) is int
                                and binding["expected_proof_stages"] == 3, "BINDING_STAGES")
                        for name, pin in (("source", SOURCE), ("audit", AUDIT),
                                          ("runner", RUNNER_PIN), ("manifest", MANIFEST_PIN)):
                            require(binding.get(name) == pin, "BINDING_" + name.upper())
                        require(type(binding.get("fence")) is int and binding["fence"] == trigger["fence"], "BINDING_TRIGGER_FENCE")
                        check_claim(binding.get("live_claim"), trigger["fence"])
                        observe("RUN_BINDING_VALIDATED", polls=count, comment_id=COMMENT_ID,
                                comment_updated_at=comment.get("updated_at"), binding_identity=identity(raw),
                                live_claim=binding["live_claim"])
                        return raw, binding
                    reason = "OTHER_RUN_HEAD_ATTEMPT_OR_NONCE"
            observe("WAITING_MATCHING_BINDING", poll=count, reason=reason,
                    comment_updated_at=comment.get("updated_at"))
            time.sleep(min(POLL_INTERVAL, max(0, deadline - time.monotonic())))
        raise Rejected("BINDING_POLL_EXHAUSTED")
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)

def main():
    save()
    runner_temp = Path(os.environ["RUNNER_TEMP"]).resolve()
    require(BOOT == runner_temp / "root949-3410-bootstrap", "BOOTSTRAP_DIRECTORY")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "EVENT_TYPE")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "REPOSITORY")
    require(os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
            and os.environ.get("GITHUB_REF_NAME") == BRANCH, "BRANCH")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "ATTEMPT_REUSE_REJECTED")
    run_id, head = os.environ["GITHUB_RUN_ID"], os.environ["GITHUB_SHA"]
    require(re.fullmatch(r"[1-9][0-9]*", run_id) and re.fullmatch(r"[0-9a-f]{40}", head), "RUN_HEAD_FORMAT")
    REPORT["github"] = {"repository": REPOSITORY, "branch": BRANCH, "run_id": run_id,
                        "run_attempt": 1, "head_sha": head}
    event_raw = Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes()
    require(len(event_raw) <= 16 * 1024 * 1024, "EVENT_TOO_LARGE")
    event = unique_json(event_raw)
    require(event.get("after") == head and event.get("ref") == "refs/heads/" + BRANCH
            and event.get("repository", {}).get("full_name") == REPOSITORY
            and event.get("head_commit", {}).get("id") == head
            and event.get("head_commit", {}).get("message") == COMMIT_MESSAGE
            and event.get("deleted") is False, "PUSH_EVENT_BINDING")
    observe("PUSH_EVENT_VALIDATED", event_identity=identity(event_raw), commit_message=COMMIT_MESSAGE)
    valid_pin(RUNNER_PIN)
    valid_pin(MANIFEST_PIN)
    signal.signal(signal.SIGALRM, timeout_signal)
    signal.setitimer(signal.ITIMER_REAL, 30)
    try:
        path = "/repos/" + REPOSITORY + "/contents/" + ACTIVATION_PATH + "?ref=" + head
        content = api_get(path, True)
        require(content.get("type") == "file" and content.get("path") == ACTIVATION_PATH
                and content.get("encoding") == "base64", "TRIGGER_FILE")
        try:
            raw = base64.b64decode("".join(content["content"].split()), validate=True)
        except (ValueError, TypeError, KeyError):
            raise Rejected("TRIGGER_BASE64")
        require(len(raw) <= 65536 and content.get("size") == len(raw)
                and content.get("sha") == identity(raw)["git_blob"], "TRIGGER_IDENTITY")
        write_new(BOOT / "TRIGGER.json", raw)
        trigger = unique_json(raw)
        require(trigger.get("schema") == "P196_ROOT949_3410_TRIGGER_V1"
                and trigger.get("status") == "REQUEST_SEPARATE_RUN_BINDING", "TRIGGER_SCHEMA_STATUS")
        require(trigger.get("module") == MODULE and trigger.get("taskId") == TASK_ID, "TRIGGER_TARGET")
        require(type(trigger.get("fence")) is int and trigger["fence"] > 0, "TRIGGER_FENCE")
        require(type(trigger.get("nonce")) is str
                and re.fullmatch(r"[0-9a-f]{32,128}", trigger["nonce"]), "TRIGGER_NONCE")
        require(type(trigger.get("run_attempt")) is int and trigger["run_attempt"] == 1, "TRIGGER_ATTEMPT")
        require(trigger.get("authorization_comment_id") == COMMENT_ID, "TRIGGER_COMMENT")
        for name, pin in (("source", SOURCE), ("audit", AUDIT),
                          ("runner", RUNNER_PIN), ("manifest", MANIFEST_PIN)):
            require(trigger.get(name) == pin, "TRIGGER_" + name.upper())
        runner_raw = fetch_blob(trigger["runner"], "RUNNER")
        manifest_raw = fetch_blob(trigger["manifest"], "MANIFEST")
        write_new(BOOT / "RUNNER.py", runner_raw)
        write_new(BOOT / "MANIFEST.json", manifest_raw)
        ast.parse(runner_raw.decode("utf-8"), filename="RUNNER.py", mode="exec")
        observe("RUNNER_AST_PARSE_PASS", runner=RUNNER_PIN)
        manifest = unique_json(manifest_raw)
        require(manifest.get("status") == "PREPARED_REQUIRES_SEPARATE_ACTIVATION", "MANIFEST_STATUS")
        require(manifest.get("source") == SOURCE and manifest.get("audit") == AUDIT
                and manifest.get("runner") == RUNNER_PIN, "MANIFEST_COMPONENT_BINDING")
        require(manifest.get("task") == {"taskId": TASK_ID, "owner": "bowen", "agentNumber": 949}, "MANIFEST_TASK")
        require(manifest.get("proof_stages") == ["strict_compile", "official_default_same_object_replay",
                                                "full2_19_imported_audit"], "MANIFEST_STAGE_SCOPE")
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    activation_raw, activation = poll_binding(trigger, run_id, head)
    write_new(BOOT / "ACTIVATION.json", activation_raw)
    check_claim(activation["live_claim"], trigger["fence"])
    require(identity((BOOT / "RUNNER.py").read_bytes()) == RUNNER_PIN
            and identity((BOOT / "MANIFEST.json").read_bytes()) == MANIFEST_PIN, "PREDISPATCH_BYTES")
    root = runner_temp / "root949-3410"
    require(not root.exists() and not root.is_symlink(), "FRESH_OUTPUT_ROOT_REQUIRED")
    root.mkdir(mode=0o700)
    allowed = ("HOME", "PATH", "LANG", "LC_ALL", "TMPDIR", "TZ",
               "GITHUB_REPOSITORY", "GITHUB_REF_NAME", "GITHUB_SHA",
               "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")
    env = {key: os.environ[key] for key in allowed if key in os.environ}
    require(all(key in env for key in ("HOME", "PATH", "GITHUB_REPOSITORY",
            "GITHUB_REF_NAME", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")), "CONTROLLER_ENVIRONMENT")
    argv = [sys.executable, str(BOOT / "RUNNER.py"), str(BOOT / "MANIFEST.json"),
            str(BOOT / "ACTIVATION.json"), str(root)]
    REPORT["controller_dispatch"] = "INTENT_DURABLY_RECORDED"
    observe("CONTROLLER_LAUNCH_INTENT", argv=argv, output_root=str(root),
            environment_keys=sorted(env), token_forwarded=False)
    with (BOOT / "CONTROLLER.stdout").open("xb") as stdout, (BOOT / "CONTROLLER.stderr").open("xb") as stderr:
        try:
            process = subprocess.Popen(argv, cwd=BOOT, env=env, stdin=subprocess.DEVNULL,
                                       stdout=stdout, stderr=stderr, shell=False)
        except BaseException:
            REPORT["controller_dispatch"] = "UNKNOWN_AFTER_LAUNCH_INTENT"
            save()
            raise
        REPORT["controller_dispatch"] = "PID_RECEIVED"
        observe("CONTROLLER_PID", pid=process.pid)
        result = process.wait()
        stdout.flush()
        stderr.flush()
        os.fsync(stdout.fileno())
        os.fsync(stderr.fileno())
    REPORT["controller_returncode"] = result
    REPORT["status"] = "CONTROLLER_EXIT_ZERO_PENDING_INDEPENDENT_INTAKE" if result == 0 else "CONTROLLER_FAILED"
    REPORT["controller_dispatch"] = "RETURNED"
    save()
    return 0 if result == 0 else 1

if __name__ == "__main__":
    try:
        code = main()
    except BaseException as error:
        REPORT["status"] = "BOOTSTRAP_FAILED_OR_INTERRUPTED"
        REPORT["failure_type"] = type(error).__name__
        REPORT["failure_code"] = str(error) if isinstance(error, Rejected) else "SEE_PRESERVED_PROCESS_STREAMS"
        try:
            save()
        except BaseException:
            pass
        code = 1
    raise SystemExit(code)
