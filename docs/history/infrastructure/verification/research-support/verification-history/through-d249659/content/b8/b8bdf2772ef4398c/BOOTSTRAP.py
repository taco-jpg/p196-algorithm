#!/usr/bin/env python3
"""Exact a0 main/push bootstrap. Does not acquire or manufacture task leases."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys
import time
import urllib.request

REPOSITORY = "taco-jpg/p196-algorithm"
PACKET = "research/checkpoints/direct196-5c8c/a0-core124-receiver"
WORKFLOW = ".github/workflows/p196-direct196-a0-core124.yml"
MANIFEST_PIN = (7306, "71b058662fdb579b3d75e0dfc8601419b23eea46322e233bf9cbbb4b33679ec6",
                "32e5fe91eaa259edf169c6c6b7dd7469aa8bfdce")
RECEIVER_REVIEW_PIN = (8106, "4be9654265f369ff471cc18eb23d0937d24f62161f56cc154be625e2edab6245",
                       "1519061b4687a41e91aa55de1678353333e1261c")
RUNNER_SHA = "cf24dd0889a37525c73a1be5b8bb2daa48a96549eeadbc571b4cccd49c27a190"
SOURCE_GIT = "3c9a58a9b06971dcd8228fa4a5c798704f44dbde"
ALIASES = {"MANIFEST.json": "MANIFEST.json.txt",
           "CLOSED_ACCEPTED_OBJECT_MANIFEST.json": "CLOSED_ACCEPTED_OBJECT_MANIFEST.json.txt"}
MAX_TEXT = 2 * 1024 * 1024
SENSITIVE_KEYS = {"session", "token", "accesstoken", "authorization",
                  "password", "secret", "privatekey", "credentials"}

def need(ok, message):
    if not ok:
        raise RuntimeError(message)

def identity(raw):
    return (len(raw), hashlib.sha256(raw).hexdigest(),
            hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest())

def exact(raw, pin, label):
    if isinstance(pin, dict):
        pin = (pin["bytes"], pin["sha256"], pin["git_blob"])
    need(isinstance(pin, (list, tuple)) and len(pin) == 3, "Incomplete pin: " + label)
    need(identity(raw) == tuple(pin), "Exact bytes differ: " + label)
    return raw

def unique_json(raw):
    def pairs(items):
        out = {}
        for key, value in items:
            need(key not in out, "Duplicate JSON key")
            out[key] = value
        return out
    return json.loads(raw.decode("utf-8", errors="strict"), object_pairs_hook=pairs)

def public_only(value):
    if isinstance(value, dict):
        for key, item in value.items():
            normalized = re.sub("[^a-z]", "", key.lower())
            need(normalized not in SENSITIVE_KEYS, "Private credential field is not public evidence")
            public_only(item)
    elif isinstance(value, list):
        for item in value:
            public_only(item)

def relative(value):
    need(isinstance(value, str) and value and "\\" not in value, "Unsafe path")
    p = PurePosixPath(value)
    need(not p.is_absolute() and all(part not in ("", ".", "..") for part in p.parts),
         "Unsafe path")
    need(str(p) == value, "Noncanonical path")
    return p

def put(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)

def validate_owner_binding(activation, review, receipt, now_ms):
    public_only(review)
    public_only(receipt)
    need(review["status"] == "PASS_CURRENT_A0_OWNER_TASK_AND_CONSUMPTION",
         "No current actual owner/task review")
    need(review["source_git_blob"] == SOURCE_GIT and
         review["required_actor"] == activation["required_actor"] and
         review["task"] == activation["task"], "Owner/task binding differs")
    need(review["deduplication"] == activation["deduplication"] and
         all(review["deduplication"][key] is True for key in (
             "selected_target_scope_checked", "no_other_selected_target_launch_active",
             "no_observed_selected_target_acceptance", "current_core_source_consumption_checked",
             "frozen_native59_cohort_unchanged")), "Current consumption check is incomplete")
    keys = review["claim_task_path"]
    need(isinstance(keys, list) and len(keys) <= 8 and all(
        isinstance(key, str) and re.fullmatch(r"[A-Za-z0-9_]{1,80}", key)
        for key in keys), "Invalid exact task location in original receipt")
    task = receipt
    for key in keys:
        need(isinstance(task, dict) and key in task, "Original task receipt path is absent")
        task = task[key]
    need(task == activation["task"], "Actual task receipt was changed")
    need(task["status"] == "active" and task["resultEventId"] is None and
         type(task["fence"]) is int and task["fence"] >= 1 and
         type(task["expiresAt"]) is int and now_ms < task["expiresAt"],
         "Original task is not active and unexpired")
    need(type(review["observed_unix_ms"]) is int and
         review["observed_unix_ms"] <= now_ms < task["expiresAt"],
         "Owner review timestamp is invalid")
    need(isinstance(review["evidence"], list) and review["evidence"],
         "Current owner/consumption evidence is absent")

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, required=True)
    args = parser.parse_args()
    root = args.root.resolve(strict=True)
    control = root / "evidence/control"
    entry = unique_json((control / "ENTRY.json").read_bytes())
    started = entry["started_monotonic_ns"]
    observation = {"status": "BOOTSTRAP_STARTED", "started_monotonic_ns": started,
                   "started_unix_ns": entry["started_unix_ns"],
                   "native_started": False, "provider_actions": 0, "downloads": [],
                   "mandatory_tests": "NOT_RUN"}
    def save():
        target = control / "BOOTSTRAP.json"
        target.write_bytes((json.dumps(observation, indent=2) + "\n").encode())
    def fetch(path, limit, pin=None):
        remaining = (started + 120 * 10**9 - time.monotonic_ns()) / 10**9
        need(remaining > 0, "Bootstrap cumulative120-second deadline")
        path = str(relative(path))
        url = "https://raw.githubusercontent.com/" + REPOSITORY + "/" + commit + "/" + path
        request = urllib.request.Request(url, headers={"User-Agent": "P196-exact-a0-bootstrap"})
        with urllib.request.urlopen(request, timeout=min(30, remaining)) as response:
            need(response.status == 200, "Unexpected public source status")
            raw = response.read(limit + 1)
        need(len(raw) <= limit, "Public source exceeds exact bound")
        if pin is not None:
            exact(raw, pin, path)
        observation["downloads"].append({"path": path, "bytes": len(raw),
                                        "sha256": hashlib.sha256(raw).hexdigest()})
        save()
        return raw
    save()
    try:
        need(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
             os.environ.get("GITHUB_REF_NAME") == "main" and
             os.environ.get("GITHUB_EVENT_NAME") == "push" and
             os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Wrong first main/push route")
        commit = os.environ["GITHUB_SHA"]
        need(re.fullmatch("[0-9a-f]{40}", commit), "Missing actual commit")
        event = unique_json(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
        activation_raw = fetch(PACKET + "/ACTIVATION.json", 262144)
        activation = unique_json(activation_raw)
        need(activation["enabled"] is True and activation["status"] ==
             "ROOT_APPROVED_A0_CORE124_FOUR_GATES", "Activation remains disabled")
        need(event["before"] == activation["expected_before"] and
             event["after"] == commit and event["ref"] == "refs/heads/main" and
             not event.get("forced", False) and not event.get("deleted", False),
             "Current normal push lease differs")
        workflow = fetch(WORKFLOW, 100000)
        need(hashlib.sha256(workflow).hexdigest() == activation["approved_workflow_sha256"],
             "Unreviewed workflow bytes")
        put(control / "WORKFLOW.yml", workflow)
        put(control / "ACTIVATION.json", activation_raw)
        manifest_raw = fetch(PACKET + "/MANIFEST.json.txt", MANIFEST_PIN[0], MANIFEST_PIN)
        manifest = unique_json(manifest_raw)
        need(manifest["provider_count"] == 124 and manifest["target_count"] == 1 and
             manifest["source_git_blob"] == SOURCE_GIT and len(manifest["files"]) == 23,
             "Original exact124 packet changed")
        frozen = root / "frozen-packet"
        frozen.mkdir(exist_ok=False)
        put(frozen / "MANIFEST.json", manifest_raw)
        need(len({row["name"] for row in manifest["files"]}) == 23, "Duplicate original file")
        for row in manifest["files"]:
            name = str(relative(row["name"]))
            need(row["mode"] == "100644", "Changed original source mode")
            raw = fetch(PACKET + "/" + ALIASES.get(name, name), row["pin"]["bytes"], row["pin"])
            put(frozen / name, raw)
        runner = frozen / "HOSTED_RUNNER.py"
        need(hashlib.sha256(runner.read_bytes()).hexdigest() == RUNNER_SHA, "Receiver changed")
        review_raw = fetch(PACKET + "/CURRENT_CONTROL_REVIEW.json", RECEIVER_REVIEW_PIN[0],
                           RECEIVER_REVIEW_PIN)
        need(activation["current_control_review_pin"] == list(RECEIVER_REVIEW_PIN[:2]),
             "Current receiver peer was not bound")
        put(control / "CURRENT_CONTROL_REVIEW.json", review_raw)
        bootstrap_review_raw = fetch(PACKET + "/BOOTSTRAP_REVIEW.json", MAX_TEXT,
                                     activation["bootstrap_review_pin"])
        bootstrap_review = unique_json(bootstrap_review_raw)
        need(bootstrap_review["status"] == "PASS_A0_CORE124_MAIN_BOOTSTRAP_REVIEW" and
             bootstrap_review["bootstrap_sha256"] == hashlib.sha256(Path(__file__).read_bytes()).hexdigest() and
             bootstrap_review["workflow_sha256"] == activation["approved_workflow_sha256"] and
             bootstrap_review["failed"] == 0, "No exact distinct bootstrap review")
        put(control / "BOOTSTRAP_REVIEW.json", bootstrap_review_raw)
        owner_review_raw = fetch(PACKET + "/CURRENT_OWNER_TASK_REVIEW.json", MAX_TEXT,
                                 activation["owner_task_review_pin"])
        receipt_raw = fetch(PACKET + "/ACTUAL_TASK_RECEIPT.json", MAX_TEXT,
                            activation["claim_receipt_pin"])
        owner_review, receipt = unique_json(owner_review_raw), unique_json(receipt_raw)
        need(owner_review["claim_receipt_pin"] == activation["claim_receipt_pin"],
             "Original task receipt pin differs")
        validate_owner_binding(activation, owner_review, receipt, time.time_ns() // 10**6)
        put(control / "CURRENT_OWNER_TASK_REVIEW.json", owner_review_raw)
        put(control / "ACTUAL_TASK_RECEIPT.json", receipt_raw)
        pure = root / "pure-preparation"
        env = {key: os.environ[key] for key in ("PATH", "LANG", "LC_ALL", "HOME", "TMPDIR", "SYSTEMROOT")
               if key in os.environ}
        observation["mandatory_tests"] = "RUNNING_ORIGINAL_NINE"
        save()
        result = subprocess.run([sys.executable, "-B", str(frozen / "prepare_receiver.py"),
                                 "--packet", str(frozen), "--manifest-sha256", MANIFEST_PIN[1],
                                 "--stage-root", str(pure)],
                                cwd=frozen, env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                timeout=min(75, max(1, (started + 120*10**9-time.monotonic_ns())/10**9)),
                                check=False)
        need(len(result.stdout) <= 1024*1024, "Pure producer output exceeds bound")
        put(control / "PURE_PRODUCER.log", result.stdout)
        for name in ("PREPARATION.json", "PREPARATION_TESTS.log"):
            path = pure / "evidence" / name
            if path.is_file() and not path.is_symlink():
                raw = path.read_bytes()
                need(len(raw) <= 1024*1024, "Original pure evidence exceeds bound")
                put(root / "evidence" / name, raw)
        need(result.returncode == 0, "Mandatory original pure preparation failed")
        prep = unique_json((root / "evidence/PREPARATION.json").read_bytes())
        test_log = (root / "evidence/PREPARATION_TESTS.log").read_bytes()
        need(prep["status"] == "PASS_PURE_PREPARATION_UNACTIVATED" and
             prep["test_exit_code"] == 0 and prep["manifest_sha256"] == MANIFEST_PIN[1] and
             re.search(rb"(?m)^Ran 9 tests? in ", test_log) is not None and
             re.search(rb"(?m)^OK\s*$", test_log) is not None,
             "Actual complete nine-test PASS is absent")
        for name in ("CLOSED_ACCEPTED_OBJECT_MANIFEST.json", "SELECTED124_DEPENDENCY_PLAN.json",
                     "CURRENT_SOURCE_REVIEW.json", "ACCEPTED1038.json", "CONSUMED710.json"):
            put(control / name, (frozen / name).read_bytes())
        put(control / "HOSTED_RUNNER.py", runner.read_bytes())
        specification = importlib.util.spec_from_file_location("a0_receiver_entry", runner)
        receiver = importlib.util.module_from_spec(specification)
        specification.loader.exec_module(receiver)
        validate_owner_binding(activation, owner_review, receipt, time.time_ns() // 10**6)
        receiver.validate_activation(activation, control / "HOSTED_RUNNER.py")
        need(time.monotonic_ns() < started + 120*10**9, "Bootstrap deadline before entry")
        observation["mandatory_tests"] = "PASS_ORIGINAL_NINE"
        observation["status"] = "BOOTSTRAP_EXACT_FILES_READY"
        observation["ended_unix_ns"] = time.time_ns()
        observation["elapsed_ns"] = time.monotonic_ns() - started
        observation["runner_exec_attempted"] = True
        save()
        os.execv(sys.executable, [sys.executable, "-u", str(control / "HOSTED_RUNNER.py"),
                                 "--root", str(root)])
    except BaseException as error:
        observation["status"] = "FAILED_BOOTSTRAP_NO_NATIVE"
        observation["error_type"] = type(error).__name__
        observation["error"] = str(error)[:4000]
        observation["ended_unix_ns"] = time.time_ns()
        save()
        raise

if __name__ == "__main__":
    main()
