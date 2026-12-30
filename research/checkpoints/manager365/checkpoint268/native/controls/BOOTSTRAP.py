#!/usr/bin/env python3
"""Root949 fixed four-module continuation bootstrap. No authorization is embedded."""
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
MODULE = "P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceImpossibleActual"
TASK_ID = "p196-root949-zero-third-ancestry-eight-module-continuation"
COMMENT_ID = 8210618188
COMMENT_AUTHOR_ID = 128518157
COMMENT_AUTHOR_LOGIN = "sodium-qed"
COMMENT_ISSUE_URL = "https://api.github.com/repos/taco-jpg/p196-algorithm/issues/506"
BEGIN = "<!-- ROOT949_NATIVE3410_AUTHORIZATION_BEGIN -->"
END = "<!-- ROOT949_NATIVE3410_AUTHORIZATION_END -->"
SOURCE = {"bytes":6827,"sha256":"acd7e8ae0d4b92a8bc7ffd2f4f45cf25052fce6dc076221664a3793d844a1dee","git_blob":"f10eb19a6ba7c2804fffe1e62234709ccf9b3e72"}
AUDIT = {"bytes":5421,"sha256":"b1440deaf245bfc446549d03a65b09d8c4765e04b574010e1f85ecab6b1f3025","git_blob":"2586a87c0238e25b4387484b1b20be1c62d2ca9f"}
RUNNER_PIN = {"bytes":71956,"sha256":"6f3cf2337d41206d7413e2e0c10b5a99f1faa876a376d9472344d6a9ca8d7ffe","git_blob":"af33658e02542022e4bd3aaef278a832470d1f1d"}
MANIFEST_PIN = {"bytes":97897,"sha256":"656ed1f61c54dfbd9ef1690eb153f9d8c4a2204b3ac4e0a19b08a028c968687d","git_blob":"f9a23762fc81f63c8356a1bd974adb5991a211bb"}
MAX_API_JSON = 2 * 1024 * 1024
POLL_SECONDS = 120
POLL_INTERVAL = 5
DATA_HELPER_PIN = {"bytes":13452,"sha256":"924cfaaaca6f241a6b77879089783099b02d23c73d06ffc7dd5fd299689553a9","git_blob":"5fefb4fdda017f8ba83a233aa11456719f339320"}
EXPECTED_FENCE = 6
DATA_WAIT_SECONDS = 125
PRIOR_SECONDS = 378.24762418100005
CUMULATIVE_CAP_SECONDS = 720
LIMITS = {"whole_seconds":341.75237581899995,"reserve_seconds":30,"proof_stage_wall_seconds":180,"proof_cpu_seconds":180,"tooling_wall_seconds":240,"rss_bytes":3221225472,"address_space_bytes":8589934592,"stack_bytes":67108864,"output_bytes":8388608,"threads":1}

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

def check_batch_contract(manifest, binding=None):
    require(manifest.get("expected_target_count") == 2 and
            manifest.get("expected_proof_stages") == 6 and
            manifest.get("full_audit") == {"examples": 4, "arguments": 59},
            "MANIFEST_FIXED_BATCH_SCOPE")
    require(manifest.get("limits") == LIMITS and
            manifest.get("prior_controller_seconds") == PRIOR_SECONDS and
            manifest.get("cumulative_controller_cap_seconds") == CUMULATIVE_CAP_SECONDS,
            "MANIFEST_FIXED_ACCOUNTING")
    require(manifest.get("provider_compile_replay") == 0 and
            manifest.get("heartbeats_override") is None and
            manifest.get("failure_policy") == "STOP_BATCH_ON_FIRST_FAILED_OR_UNKNOWN",
            "MANIFEST_EXECUTION_POLICY")
    require(manifest.get("palindrome_bootstrap") == DATA_HELPER_PIN and
            manifest.get("bootstrap_integration", {}).get("data_helper") == DATA_HELPER_PIN and
            manifest["bootstrap_integration"].get("expected_task_fence") == EXPECTED_FENCE,
            "MANIFEST_DATA_INTEGRATION")
    require(manifest.get("core_admission") == "7e29b818a2f782778f8f36aa7796e2873a8061df",
            "MANIFEST_ADMITTED_CORE")
    require(manifest.get("prefix_admissions") == {"P196.Direct196Nongrowth.KFourUnitFourThreeFourTenSourceActual":"72f8db27fbe86a3486d337a70a04d0c19e51b65c","P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineCore":"9cf3dca7a095af5c020f2331f0a1f8088df04c84","P196.Direct196Nongrowth.KFourUnitFourZeroThirdSourceNineActual":"eda4628cfb516d9ca436f3b6039c2d9f236644c9","P196.Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepCore":"183dba2e08b4f3232c4a7416585a782fdcac79ae","P196.Direct196Nongrowth.KFourUnitFourZeroThirdEarlierStepActual":"38e6d35d3de841f59c1324ececb630e77fa052f5","P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkCore":"af96279c15c3f22429910718e65af210184cfea0","P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderForkActual":"5a70f754f8f9c42ede89ba6cefed85b7075fceb8","P196.Direct196Nongrowth.KFourUnitFourThreeTwoAncestryCore":"871934ce443fb56833b3629605ec99b4dd243d27","P196.Direct196Nongrowth.KFourUnitFourZeroThirdOlderSecondZeroActual":"6214b814d35b3b5e7af1555df0cdaffb056f0d41"},
            "MANIFEST_EXACT_PREFIX_ADMISSIONS")
    targets = [{"module": row["module"], "source_git_blob": row["source"]["git_blob"],
                "audit_git_blob": row["audit"]["git_blob"], "imports": row["imports"],
                "audit_module": row["audit_module"], "audit_examples": row["audit_examples"],
                "audit_arguments": row["audit_arguments"],
                "source_queries": row["source_queries"], "audit_queries": row["audit_queries"]}
               for row in manifest["targets"]]
    providers = [[row["module"], row["extension"], row["expected"]["bytes"],
                  row["expected"]["sha256"], row["expected"]["git_blob"]]
                 for row in manifest["provider_routes"]]
    require(len(targets) == 2 and len(providers) == 40 and
            len({row[0] for row in providers}) == 14 and
            targets[-1]["module"] == MODULE and
            manifest["targets"][-1]["source"] == SOURCE and
            manifest["targets"][-1]["audit"] == AUDIT, "MANIFEST_TERMINAL_AND_PROVIDER_SCOPE")
    if binding is not None:
        require(binding.get("target_bindings") == targets and
                binding.get("provider_bindings") == providers, "BINDING_EXACT_BATCH_BYTES")
        require(binding.get("prefix_admissions") == manifest["prefix_admissions"],
                "BINDING_EXACT_PREFIX_ADMISSIONS")
        require(binding.get("prior_controller_seconds") == PRIOR_SECONDS and
                binding.get("remaining_controller_seconds") == LIMITS["whole_seconds"] and
                binding.get("cumulative_controller_cap_seconds") == CUMULATIVE_CAP_SECONDS,
                "BINDING_RETAINED_ACCOUNTING")
    return targets, providers

def finish_enclosing(phase):
    charge = REPORT.get("enclosing_charge")
    if charge is not None and "ended_monotonic_ns" not in charge:
        ended = time.monotonic_ns()
        charge["ended_monotonic_ns"] = ended
        charge["elapsed_seconds"] = (ended - charge["started_monotonic_ns"]) / 1e9
        charge["cumulative_observed_seconds"] = PRIOR_SECONDS + charge["elapsed_seconds"]
        charge["within_remaining_allocation"] = charge["elapsed_seconds"] <= LIMITS["whole_seconds"]
        charge["terminal_phase"] = phase

def stop_data_child(process):
    record = {"pid": process.pid, "only_confirmed_DATA_child": True, "actions": []}
    if process.poll() is None:
        try:
            process.terminate()
            record["actions"].append("SIGTERM")
        except ProcessLookupError:
            record["actions"].append("ALREADY_EXITED_BEFORE_SIGTERM")
        try:
            process.wait(timeout=5)
        except subprocess.TimeoutExpired:
            try:
                process.kill()
                record["actions"].append("SIGKILL")
            except ProcessLookupError:
                record["actions"].append("ALREADY_EXITED_BEFORE_SIGKILL")
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                record["state"] = "UNREAPED_DATA_CHILD_NO_CONTROLLER"
                return record
    record["state"] = "REAPED"
    record["returncode"] = process.returncode
    return record

def run_data_once(manifest, activation_raw, activation, root, env):
    require(REPORT.get("data_dispatch", "NOT_STARTED") == "NOT_STARTED", "DATA_REENTRY_REJECTED")
    token = os.environ.get("GH_READ_TOKEN")
    require(type(token) is str and bool(token) and "\n" not in token and "\r" not in token,
            "DATA_READ_TOKEN_REQUIRED")
    data_env = dict(env)
    data_env["RUNNER_TEMP"] = str(root.parent)
    data_env["P196_ARTIFACT_READ_TOKEN"] = token
    argv = [sys.executable, str(BOOT / "PALINDROME_BOOTSTRAP.py"), str(BOOT / "MANIFEST.json"),
            str(BOOT / "ACTIVATION.json"), str(root)]
    started = time.monotonic_ns()
    data_env["P196_BATCH_ENCLOSING_START_NS"] = str(started)
    REPORT["enclosing_charge"] = {
        "started_monotonic_ns": started, "prior_controller_seconds": PRIOR_SECONDS,
        "remaining_controller_seconds": LIMITS["whole_seconds"],
        "cumulative_controller_cap_seconds": CUMULATIVE_CAP_SECONDS,
        "scope": "DATA_LAUNCH_INTENT_THROUGH_CONTROLLER_TERMINAL",
        "nested_DATA_and_controller_times_are_included_not_additive": True}
    REPORT["data_dispatch"] = "INTENT_DURABLY_RECORDED"
    process = None
    try:
        signal.setitimer(signal.ITIMER_REAL,
                        max(0.001, DATA_WAIT_SECONDS - (time.monotonic_ns() - started) / 1e9))
        observe("DATA_LAUNCH_INTENT", argv=argv, enclosing_start_monotonic_ns=started,
                environment_keys=sorted(data_env), token_forwarded_to_controller=False)
        with (BOOT / "DATA.stdout").open("xb") as stdout, (BOOT / "DATA.stderr").open("xb") as stderr:
            try:
                process = subprocess.Popen(argv, cwd=BOOT, env=data_env, stdin=subprocess.DEVNULL,
                                           stdout=stdout, stderr=stderr, shell=False,
                                           start_new_session=True)
            except BaseException:
                REPORT["data_dispatch"] = "UNKNOWN_AFTER_LAUNCH_INTENT_NO_CONTROLLER"
                save()
                raise
            REPORT["data_dispatch"] = "PID_RECEIVED"
            try:
                observe("DATA_PID", pid=process.pid)
                remaining_wait = DATA_WAIT_SECONDS - (time.monotonic_ns() - started) / 1e9
                require(remaining_wait > 0, "DATA_WAIT_ALREADY_EXHAUSTED")
                result = process.wait(timeout=remaining_wait)
            except BaseException:
                signal.setitimer(signal.ITIMER_REAL, 0)
                REPORT["data_cleanup"] = stop_data_child(process)
                REPORT["data_dispatch"] = "FAILED_OR_UNKNOWN_NO_CONTROLLER"
                save()
                raise
            finally:
                stdout.flush()
                stderr.flush()
                os.fsync(stdout.fileno())
                os.fsync(stderr.fileno())
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
        data_env.pop("P196_ARTIFACT_READ_TOKEN", None)
        token = None
    REPORT["data_returncode"] = result
    REPORT["data_dispatch"] = "RETURNED"
    observe("DATA_RETURNED", returncode=result, controller_started=False)
    require(result == 0, "DATA_FAILURE_NO_CONTROLLER")
    receipt_path = BOOT / "PALINDROME_RESTORE.json"
    require(receipt_path.is_file() and not receipt_path.is_symlink() and
            receipt_path.stat().st_size <= 65536, "DATA_RECEIPT_FILE_REQUIRED")
    receipt_raw = receipt_path.read_bytes()
    receipt = unique_json(receipt_raw)
    require(receipt.get("status") == "RESTORED_EXACT_ORIGINAL_PROVIDER" and
            receipt.get("manifest") == MANIFEST_PIN and
            receipt.get("activation") == identity(activation_raw) and
            receipt.get("restorer") == DATA_HELPER_PIN, "DATA_RECEIPT_COMPONENT_BINDING")
    require(str(receipt.get("run_id")) == os.environ["GITHUB_RUN_ID"] and
            type(receipt.get("run_attempt")) is int and receipt["run_attempt"] == 1 and
            receipt.get("head") == os.environ["GITHUB_SHA"], "DATA_RECEIPT_RUN_BINDING")
    helper_start, ended = receipt.get("helper_started_monotonic_ns"), receipt.get("ended_monotonic_ns")
    require(type(receipt.get("started_monotonic_ns")) is int and
            receipt["started_monotonic_ns"] == started and
            type(helper_start) is int and type(ended) is int and
            0 < started <= helper_start <= ended <= time.monotonic_ns(),
            "DATA_RECEIPT_ENCLOSING_CLOCK")
    require(receipt.get("elapsed_seconds") == (ended - started) / 1e9 and
            receipt.get("charge_start_scope") == "WRAPPER_DURABLE_DATA_LAUNCH_INTENT",
            "DATA_RECEIPT_CHARGE_SCOPE")
    route = [row for row in manifest["provider_routes"]
             if row["module"] == "P196.Agent104P620Witness.PalindromeBridge" and row["extension"] == "olean"]
    require(len(route) == 1 and receipt.get("provider_identity_observed") == route[0]["expected"],
            "DATA_RECEIPT_PROVIDER_IDENTITY")
    require(receipt.get("native_calls") == 0 and receipt.get("provider_compile_replay") == 0 and
            receipt.get("additional_allowance") == 0 and
            receipt.get("token_forwarded_to_controller") is False, "DATA_RECEIPT_SCOPE")
    require(not (root / "work").exists() and not (root / "evidence").exists(),
            "DATA_CREATED_NATIVE_TARGET")
    require((time.monotonic_ns() - started) / 1e9 <
            LIMITS["whole_seconds"] - LIMITS["reserve_seconds"], "NO_REMAINING_ENCLOSING_ALLOCATION")
    check_claim(activation["live_claim"], EXPECTED_FENCE)
    observe("DATA_EXACT_RECEIPT_VERIFIED", receipt_identity=identity(receipt_raw),
            enclosing_start_monotonic_ns=started, helper_started_monotonic_ns=helper_start,
            data_ended_monotonic_ns=ended, native_calls=0)
    return receipt

def poll_binding(trigger, run_id, head, manifest):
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
                                and binding["expected_proof_stages"] == 6, "BINDING_STAGES")
                        for name, pin in (("source", SOURCE), ("audit", AUDIT),
                                          ("runner", RUNNER_PIN), ("manifest", MANIFEST_PIN),
                                          ("palindrome_bootstrap", DATA_HELPER_PIN)):
                            require(binding.get(name) == pin, "BINDING_" + name.upper())
                        require(type(binding.get("fence")) is int and binding["fence"] == trigger["fence"], "BINDING_TRIGGER_FENCE")
                        check_claim(binding.get("live_claim"), trigger["fence"])
                        check_batch_contract(manifest, binding)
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
    valid_pin(DATA_HELPER_PIN)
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
        require(type(trigger.get("fence")) is int and trigger["fence"] == EXPECTED_FENCE, "TRIGGER_FENCE")
        require(type(trigger.get("nonce")) is str
                and re.fullmatch(r"[0-9a-f]{32,128}", trigger["nonce"]), "TRIGGER_NONCE")
        require(type(trigger.get("run_attempt")) is int and trigger["run_attempt"] == 1, "TRIGGER_ATTEMPT")
        require(trigger.get("authorization_comment_id") == COMMENT_ID, "TRIGGER_COMMENT")
        for name, pin in (("source", SOURCE), ("audit", AUDIT),
                          ("runner", RUNNER_PIN), ("manifest", MANIFEST_PIN),
                          ("palindrome_bootstrap", DATA_HELPER_PIN)):
            require(trigger.get(name) == pin, "TRIGGER_" + name.upper())
        runner_raw = fetch_blob(trigger["runner"], "RUNNER")
        manifest_raw = fetch_blob(trigger["manifest"], "MANIFEST")
        write_new(BOOT / "RUNNER.py", runner_raw)
        write_new(BOOT / "MANIFEST.json", manifest_raw)
        ast.parse(runner_raw.decode("utf-8"), filename="RUNNER.py", mode="exec")
        observe("RUNNER_AST_PARSE_PASS", runner=RUNNER_PIN)
        helper_raw = fetch_blob(trigger["palindrome_bootstrap"], "PALINDROME_BOOTSTRAP")
        write_new(BOOT / "PALINDROME_BOOTSTRAP.py", helper_raw)
        ast.parse(helper_raw.decode("utf-8"), filename="PALINDROME_BOOTSTRAP.py", mode="exec")
        observe("DATA_HELPER_AST_PARSE_PASS", data_helper=DATA_HELPER_PIN)
        manifest = unique_json(manifest_raw)
        require(manifest.get("status") == "PREPARED_REQUIRES_SEPARATE_ACTIVATION", "MANIFEST_STATUS")
        require(manifest.get("source") == SOURCE and manifest.get("audit") == AUDIT
                and manifest.get("runner") == RUNNER_PIN, "MANIFEST_COMPONENT_BINDING")
        require(manifest.get("task") == {"taskId": TASK_ID, "owner": "bowen", "agentNumber": 949}, "MANIFEST_TASK")
        require(manifest.get("proof_stages") == ["strict_compile", "official_default_same_object_replay",
                                                "fixed_per_module_full_imported_audit"], "MANIFEST_STAGE_SCOPE")
        check_batch_contract(manifest)
    finally:
        signal.setitimer(signal.ITIMER_REAL, 0)
    activation_raw, activation = poll_binding(trigger, run_id, head, manifest)
    write_new(BOOT / "ACTIVATION.json", activation_raw)
    check_claim(activation["live_claim"], trigger["fence"])
    require(identity((BOOT / "RUNNER.py").read_bytes()) == RUNNER_PIN
            and identity((BOOT / "MANIFEST.json").read_bytes()) == MANIFEST_PIN
            and identity((BOOT / "PALINDROME_BOOTSTRAP.py").read_bytes()) == DATA_HELPER_PIN
            and (BOOT / "ACTIVATION.json").read_bytes() == activation_raw, "PREDISPATCH_BYTES")
    root = runner_temp / "root949-3410"
    require(not root.exists() and not root.is_symlink(), "FRESH_OUTPUT_ROOT_REQUIRED")
    root.mkdir(mode=0o700)
    allowed = ("HOME", "PATH", "LANG", "LC_ALL", "TMPDIR", "TZ",
               "GITHUB_REPOSITORY", "GITHUB_REF_NAME", "GITHUB_SHA",
               "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")
    env = {key: os.environ[key] for key in allowed if key in os.environ}
    require(all(key in env for key in ("HOME", "PATH", "GITHUB_REPOSITORY",
            "GITHUB_REF_NAME", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")), "CONTROLLER_ENVIRONMENT")
    run_data_once(manifest, activation_raw, activation, root, env)
    check_claim(activation["live_claim"], EXPECTED_FENCE)
    require(identity((BOOT / "RUNNER.py").read_bytes()) == RUNNER_PIN
            and identity((BOOT / "MANIFEST.json").read_bytes()) == MANIFEST_PIN
            and identity((BOOT / "PALINDROME_BOOTSTRAP.py").read_bytes()) == DATA_HELPER_PIN
            and (BOOT / "ACTIVATION.json").read_bytes() == activation_raw, "POST_DATA_PREDISPATCH_BYTES")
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
    REPORT["controller_dispatch"] = "RETURNED"
    finish_enclosing("CONTROLLER_RETURNED")
    within_allocation = REPORT["enclosing_charge"]["within_remaining_allocation"]
    REPORT["status"] = ("CONTROLLER_EXIT_ZERO_PENDING_INDEPENDENT_INTAKE"
                        if result == 0 and within_allocation else
                        "ENCLOSING_ALLOCATION_EXHAUSTED" if not within_allocation else "CONTROLLER_FAILED")
    save()
    return 0 if result == 0 and within_allocation else 1

if __name__ == "__main__":
    try:
        code = main()
    except BaseException as error:
        finish_enclosing("BOOTSTRAP_FAILED_OR_INTERRUPTED")
        REPORT["status"] = "BOOTSTRAP_FAILED_OR_INTERRUPTED"
        REPORT["failure_type"] = type(error).__name__
        REPORT["failure_code"] = str(error) if isinstance(error, Rejected) else "SEE_PRESERVED_PROCESS_STREAMS"
        try:
            save()
        except BaseException:
            pass
        code = 1
    raise SystemExit(code)
