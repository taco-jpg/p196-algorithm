#!/usr/bin/env python3
"""Unactivated coordinated Git-object hydration; never check out archive files."""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

PLAN_STATUS = "UNACTIVATED_NATIVE46_ROOT_FREEZE_REQUIRED"
REPOSITORY = "taco-jpg/p196-algorithm"
WORKFLOW = "research-494839-native311-once.yml"
ARCHIVE_COMMIT = "0d83341252c10cd8648628beb419f62e83c37ae7"
ARCHIVE_TREE = "dfcbd8fdfeee8ac71bd88032c5e030884ebe6b23"
ARCHIVING_COMMIT = "9465c9f7bb63a5179c392737f5e1a66fe82ad4cb"
SCRIPT_PATH = "research/checkpoints/494839-native46/prepare_archive_objects.py"
ACTIVATION_PATH = "research/checkpoints/494839-native311/ACTIVATE.json"
FETCH_URL = "https://github.com/taco-jpg/p196-algorithm.git"
FETCH_TIMEOUT_SECONDS = 300
MAX_LOCAL_PAYLOAD = 8 * 1024 * 1024


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def base_environment():
    env = dict(os.environ)
    for key in list(env):
        if (key in ("GITHUB_TOKEN", "GH_TOKEN", "GIT_CURL_VERBOSE") or
                key.startswith("GIT_CONFIG_") or key.startswith("GIT_TRACE")):
            env.pop(key, None)
    env.update({
        "GIT_NO_LAZY_FETCH": "1", "GIT_NO_REPLACE_OBJECTS": "1",
        "GIT_TERMINAL_PROMPT": "0", "GIT_OPTIONAL_LOCKS": "0",
        "GIT_CONFIG_NOSYSTEM": "1", "GIT_CONFIG_GLOBAL": "/dev/null"
    })
    return env


def local_git(root, *arguments):
    result = subprocess.run(
        ["git", "--no-replace-objects", *arguments], cwd=root, env=base_environment(),
        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL, timeout=30, check=False)
    require(result.returncode == 0 and len(result.stdout) <= MAX_LOCAL_PAYLOAD,
            "Exact local Git read failed")
    return result.stdout


def verify_blob(data, pin):
    require(isinstance(pin, dict) and
            re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"]) is not None,
            "Exact Git blob identity required")
    require(len(data) == pin["bytes"] and
            hashlib.sha256(data).hexdigest() == pin["sha256"] and
            hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
                == pin["git_blob"], "Pinned bytes do not match")
    return data


def local_blob(root, pin):
    require(isinstance(pin, dict) and
            re.fullmatch(r"[0-9a-f]{40}", pin["git_blob"]) is not None,
            "Exact local blob request")
    return verify_blob(local_git(root, "cat-file", "blob", pin["git_blob"]), pin)


def main():
    require(PLAN_STATUS == "ROOT_FROZEN_ARCHIVE_TRANSPORT",
            "Unactivated transport requires separate Root coordination and freeze")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
            os.environ.get("GITHUB_EVENT_NAME") == "push" and
            os.environ.get("GITHUB_REF") == "refs/heads/main" and
            os.environ.get("GITHUB_RUN_ATTEMPT") == "1" and
            os.environ.get("GITHUB_RUN_NUMBER") == "46" and
            os.environ.get("GITHUB_WORKFLOW_REF") ==
                REPOSITORY + "/.github/workflows/" + WORKFLOW + "@refs/heads/main" and
            os.environ.get("GITHUB_WORKFLOW_SHA") == os.environ.get("GITHUB_SHA"),
            "Exact current-main first-attempt workflow identity")
    root = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
    require(local_git(root, "rev-parse", "--show-toplevel").decode().strip() == str(root),
            "Exact current checkout root")
    head = local_git(root, "rev-parse", "HEAD").decode().strip()
    require(head == os.environ["GITHUB_SHA"], "Exact current checkout head")
    activation = json.loads((root / ACTIVATION_PATH).read_bytes())
    require(activation["status"] == "ROOT_ACTIVATE_NATIVE46_COORDINATED_PREENTRY_RECOVERY" and
            activation["root_authorized_original"] is True and
            activation["previous_original_run"] == 52663769898 and
            activation["previous_original_job"] == 162978248503,
            "Only the separately coordinated46 activation may hydrate archive objects")
    parents = local_git(root, "show", "-s", "--format=%P", head).decode().split()
    require(parents == [activation["expected_plan_parent"]], "Exact prepared parent")
    changed = local_git(root, "diff-tree", "--no-commit-id", "--name-only", "-r", head).decode().splitlines()
    require(changed == [ACTIVATION_PATH], "Only activation changed")
    authority = json.loads(local_blob(root, activation["current_execution_authority"]))
    require(authority["schema"] == "P196_NATIVE46_CURRENT_MAIN_AUTHORITY_V1" and
            authority["status"] == "ROOT_COORDINATED_FROZEN_CURRENT_MAIN_AUTHORITY" and
            authority["root_authorized_current_execution"] is True and
            authority["archiving_commit"] == ARCHIVING_COMMIT and
            authority["archive_input_transport"] == activation["archive_input_transport"] and
            authority["archived_live_tree_restoration"] is False and
            authority["source_branch_restoration"] is False,
            "Explicit current archive-input authority")
    coordination = json.loads(local_blob(root, authority["archiving_coordination"]))
    require(coordination["schema"] == "P196_ROOT_ARCHIVE_INPUT_COORDINATION_V1" and
            coordination["status"] == "ROOT_COORDINATED_ROUTE_AUTHORIZED" and
            coordination["repository"] == REPOSITORY and
            coordination["archiving_commit"] == ARCHIVING_COMMIT and
            coordination["archive_snapshot"] == ARCHIVE_COMMIT and
            coordination["live_tree_restoration"] is False and
            coordination["source_branch_restoration"] is False and
            coordination["native_owner"] == "/root" and
            isinstance(coordination["coordination_evidence"], list) and
            1 <= len(coordination["coordination_evidence"]) <= 16,
            "A concrete coordinated route is required before any network request")
    for pin in coordination["coordination_evidence"]:
        local_blob(root, pin)
    transport = json.loads(local_blob(root, activation["archive_input_transport"]))
    require(transport["schema"] == "P196_NATIVE46_PINNED_ARCHIVE_OBJECT_TRANSPORT_V1" and
            transport["status"] == "ROOT_FROZEN_COORDINATED_PREENTRY_TRANSPORT" and
            transport["repository"] == REPOSITORY and
            transport["archive_commit"] == ARCHIVE_COMMIT and
            transport["archive_tree"] == ARCHIVE_TREE and
            transport["script_path"] == SCRIPT_PATH and
            transport["controller_lazy_fetch"] is False and
            transport["worktree_replacement"] is False and
            transport["ref_updates"] is False and
            transport["compiler_invocations"] == 0 and
            transport["provider_invocations"] == 0,
            "Exact archive transfer scope")
    verify_blob(Path(__file__).read_bytes(), transport["script"])
    worktree_before = local_git(root, "status", "--porcelain=v1", "--untracked-files=all")
    require(worktree_before == b"", "Current checkout is clean before hydration")
    refs_before = local_git(root, "show-ref", "--head")
    token = os.environ.get("GITHUB_TOKEN", "")
    require(bool(token), "The existing read-only workflow token is required")
    fetch_env = base_environment()
    fetch_env["GIT_CONFIG_COUNT"] = "2"
    fetch_env["GIT_CONFIG_KEY_0"] = "http.https://github.com/.extraheader"
    fetch_env["GIT_CONFIG_VALUE_0"] = "AUTHORIZATION: basic " + base64.b64encode(
        ("x-access-token:" + token).encode()).decode()
    fetch_env["GIT_CONFIG_KEY_1"] = "http.followRedirects"
    fetch_env["GIT_CONFIG_VALUE_1"] = "false"
    started = time.monotonic()
    result = subprocess.run([
        "git", "--no-replace-objects", "-c", "protocol.version=2", "fetch",
        "--no-tags", "--no-recurse-submodules", "--no-write-fetch-head",
        "--no-auto-maintenance", "--no-write-commit-graph", "--no-prune",
        "--no-prune-tags", "--refmap=", "--depth=1", FETCH_URL, ARCHIVE_COMMIT
    ], cwd=root, env=fetch_env, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
       timeout=FETCH_TIMEOUT_SECONDS, check=False)
    require(result.returncode == 0, "Exact archive Git-object transfer failed")
    data = local_git(root, "cat-file", "commit", ARCHIVE_COMMIT)
    require(hashlib.sha1(b"commit " + str(len(data)).encode() + b"\0" + data).hexdigest()
                == ARCHIVE_COMMIT and
            data.split(b"\n", 1)[0] == ("tree " + ARCHIVE_TREE).encode(),
            "Recovered archive commit and tree identity")
    require(local_git(root, "show-ref", "--head") == refs_before,
            "Archive hydration must not update refs")
    require(local_git(root, "status", "--porcelain=v1", "--untracked-files=all") == worktree_before,
            "Archive hydration must not replace tracked or untracked current files")
    after = local_git(root, "rev-parse", "HEAD").decode().strip()
    require(after == head, "Current checkout head remains exact")
    receipt = {
        "schema": "P196_NATIVE46_ARCHIVE_OBJECT_TRANSPORT_RECEIPT_V1",
        "status": "EXACT_ARCHIVE_OBJECTS_AVAILABLE_WITHOUT_CHECKOUT",
        "repository": REPOSITORY, "archive_commit": ARCHIVE_COMMIT,
        "archive_tree": ARCHIVE_TREE, "head_before": head, "head_after": after,
        "worktree_unchanged": True, "refs_unchanged": True,
        "controller_invocations": 0, "compiler_invocations": 0,
        "provider_invocations": 0, "automatic_retry_performed": False,
        "transport_seconds": round(time.monotonic() - started, 6)
    }
    destination = Path(os.environ["RUNNER_TEMP"]) / "p196-native46-archive-transport.json"
    with destination.open("xb") as handle:
        handle.write((json.dumps(receipt, sort_keys=True) + "\n").encode())
        handle.flush()
        os.fsync(handle.fileno())
    print("Exact archived Git objects are available; checkout and refs are unchanged.")
    return 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except Exception as exc:
        failure = {
            "schema": "P196_NATIVE46_ARCHIVE_OBJECT_TRANSPORT_FAILURE_V1",
            "status": "PREENTRY_TRANSPORT_STOPPED", "error_type": type(exc).__name__,
            "controller_invocations": 0, "compiler_invocations": 0,
            "provider_invocations": 0, "automatic_retry_allowed": False
        }
        temporary = os.environ.get("RUNNER_TEMP")
        if temporary:
            folder = Path(temporary) / "p196-native311-originals"
            folder.mkdir(parents=True, exist_ok=True)
            with (folder / "ARCHIVE_TRANSPORT_FAILURE.json").open("xb") as handle:
                handle.write((json.dumps(failure, sort_keys=True) + "\n").encode())
        print("Archive transport stopped before controller entry; preserve the original failure.",
              file=sys.stderr)
        sys.exit(2)
