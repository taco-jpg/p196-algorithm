#!/usr/bin/env python3
"""Publish a verified durable bundle to one pre-created research branch only."""
from __future__ import annotations
import argparse
import base64
import hashlib
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
sys.path.insert(0, str(HERE.parent))
sys.path.insert(0, str(HERE))
from download import GitHub
from bundle import OUTPUTS, canonical, parse_json, require, sha_bytes, sha_file, verify

REPOSITORY = "taco-jpg/p196-algorithm"
TARGET = "research/x07-finite-accepted-5c8c105226cc"
REMOTE = "https://github.com/" + REPOSITORY + ".git"
PREFIX = "calculation/x07_finite_accepted"
COMMIT = re.compile(r"[0-9a-f]{40}")

def validate_policy(policy):
    publication = policy.get("publication", {})
    require(policy.get("repository") == REPOSITORY, "Wrong publication repository")
    require(publication.get("enabled") is True, "Publication remains inactive")
    require(publication.get("branch") == TARGET, "Publication target is not the owned research branch")
    require(publication.get("directory") == PREFIX, "Publication directory differs")
    require(COMMIT.fullmatch(publication.get("expected_parent") or "") is not None,
            "Root has not pinned the existing target-branch parent")
    require(publication.get("aggregate_job_name") == "aggregate", "Unreviewed aggregate job name")
    return publication

def validate_completed_job(api, scope, source_commit, publication):
    run_id, attempt = scope["aggregate_run_id"], scope["aggregate_run_attempt"]
    require(str(run_id).isdigit() and str(attempt).isdigit(), "Invalid workflow identity")
    run = api.json(f"/actions/runs/{run_id}")
    require(str(run.get("id")) == str(run_id) and str(run.get("run_attempt")) == str(attempt)
            and run.get("head_sha") == source_commit
            and run.get("path") == publication["aggregate_workflow_path"], "Wrong aggregate workflow source")
    require(run.get("status") in ("in_progress", "completed")
            and (run.get("status") != "completed" or run.get("conclusion") == "success"),
            "Aggregate workflow failed or is not running")
    jobs, page = [], 1
    while True:
        data = api.json(f"/actions/runs/{run_id}/attempts/{attempt}/jobs?per_page=100&page={page}")
        jobs.extend(data["jobs"])
        if len(jobs) >= data["total_count"]:
            break
        require(data["jobs"], "Incomplete job pagination")
        page += 1
    candidates = [row for row in jobs if row.get("name") == publication["aggregate_job_name"]]
    require(len(candidates) == 1 and candidates[0].get("status") == "completed"
            and candidates[0].get("conclusion") == "success", "Exact aggregate job has not passed")
    return {"run": run, "aggregate_job": candidates[0]}

def git_environment(token):
    require(token, "Publication needs the authorized workflow token")
    environment = dict(os.environ)
    for key in list(environment):
        if key.startswith("GIT_CONFIG_") or key.startswith("GIT_TRACE") or key in (
            "GIT_SSL_NO_VERIFY", "GIT_CURL_VERBOSE", "GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE",
            "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES"):
            environment.pop(key)
    # Keep normal certificate verification enabled, including host-specific Git
    # configuration; never use an insecure urllib context or TLS bypass.
    authorization = base64.b64encode(("x-access-token:" + token).encode()).decode()
    settings = [("http.sslVerify", "true"), ("http.https://github.com/.sslVerify", "true"),
                ("http.https://github.com/.extraheader", "AUTHORIZATION: basic " + authorization),
                ("http.followRedirects", "false")]
    environment.update(GIT_CONFIG_NOSYSTEM="1", GIT_CONFIG_GLOBAL=os.devnull,
                       GIT_CONFIG_COUNT=str(len(settings)), GIT_TERMINAL_PROMPT="0",
                       GIT_AUTHOR_NAME="P196 proof archive", GIT_AUTHOR_EMAIL="actions@users.noreply.github.com",
                       GIT_COMMITTER_NAME="P196 proof archive", GIT_COMMITTER_EMAIL="actions@users.noreply.github.com")
    for index, (key, value) in enumerate(settings):
        environment[f"GIT_CONFIG_KEY_{index}"] = key
        environment[f"GIT_CONFIG_VALUE_{index}"] = value
    return environment

def run_git(folder, environment, arguments, *, input_text=None, allowed_failure=False):
    result = subprocess.run(["git", *arguments], cwd=folder, env=environment,
                            input=input_text, text=True, capture_output=True)
    if not allowed_failure:
        require(result.returncode == 0, "Git publication operation failed: " + arguments[0])
    return result

def verify_staged_blob(folder, environment, blob, expected):
    process = subprocess.Popen(["git", "cat-file", "blob", blob], cwd=folder, env=environment,
                               stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    checksum, size = hashlib.sha256(), 0
    with process.stdout:
        while block := process.stdout.read(1024 * 1024):
            checksum.update(block)
            size += len(block)
    require(process.wait() == 0, "Cannot read staged publication blob")
    require(checksum.hexdigest() == expected["sha256"] and size == expected["bytes"],
            "Staged publication bytes differ from the verified package")


def remote_head(folder, environment):
    result = run_git(folder, environment, ["ls-remote", "--heads", "origin", "refs/heads/" + TARGET])
    rows = [line.split() for line in result.stdout.splitlines() if line.strip()]
    require(len(rows) == 1 and len(rows[0]) == 2 and rows[0][1] == "refs/heads/" + TARGET
            and COMMIT.fullmatch(rows[0][0]) is not None, "Owned target branch is missing or ambiguous")
    return rows[0][0]

def push_bundle(directory, policy, source_commit, report, token, work_parent=None):
    publication = validate_policy(policy)
    parent = publication["expected_parent"]
    require(COMMIT.fullmatch(source_commit) is not None, "Invalid source commit")
    scope = report["scope"]
    require(str(scope["aggregate_run_id"]).isdigit() and str(scope["aggregate_run_attempt"]).isdigit(),
            "Invalid durable generation path")
    relative_root = (PREFIX + "/" + source_commit + "/"
                     + scope["aggregate_run_id"] + "-" + scope["aggregate_run_attempt"])
    paths = {name: relative_root + "/" + name for name in OUTPUTS}
    report_bytes = canonical(report)
    expected_files = {**report["archives"], "report.json": {
        "sha256": sha_bytes(report_bytes), "bytes": len(report_bytes)}}
    environment = git_environment(token)
    with tempfile.TemporaryDirectory(prefix="x07-durable-publish-", dir=work_parent) as temporary:
        folder = Path(temporary)
        run_git(folder, environment, ["init", "--quiet"])
        run_git(folder, environment, ["remote", "add", "origin", REMOTE])
        require(remote_head(folder, environment) == parent, "Target branch advanced from its pinned parent")
        run_git(folder, environment, ["fetch", "--quiet", "--no-tags", "--depth=1", "origin",
                                      "refs/heads/" + TARGET])
        fetched = run_git(folder, environment, ["rev-parse", "FETCH_HEAD"]).stdout.strip()
        require(fetched == parent, "Fetched target differs from pinned parent")
        run_git(folder, environment, ["read-tree", parent])
        for name, relative in sorted(paths.items()):
            present = run_git(folder, environment, ["cat-file", "-e", parent + ":" + relative],
                              allowed_failure=True)
            require(present.returncode != 0, "This durable generation already exists")
            blob = run_git(folder, environment, ["hash-object", "-w", str(Path(directory) / name)]).stdout.strip()
            require(COMMIT.fullmatch(blob) is not None, "Invalid archive Git blob")
            verify_staged_blob(folder, environment, blob, expected_files[name])
            run_git(folder, environment, ["update-index", "--add", "--cacheinfo", "100644", blob, relative])
        tree = run_git(folder, environment, ["write-tree"]).stdout.strip()
        changed = run_git(folder, environment, ["diff-tree", "--no-commit-id", "--name-only", "-r", parent, tree])
        require(set(changed.stdout.splitlines()) == set(paths.values()), "Publication changes unrelated files")
        message = ("Preserve accepted X07 finite proof objects and original verification evidence\n\n"
                   f"Verified source: {source_commit}\n"
                   f"Aggregate run: {scope['aggregate_run_id']} attempt {scope['aggregate_run_attempt']}\n"
                   f"Durable report SHA256: {sha_file(Path(directory) / 'report.json')}\n"
                   "Native replay ledger remains unchanged; no acceptance entries are inferred.\n")
        commit = run_git(folder, environment, ["commit-tree", tree, "-p", parent], input_text=message).stdout.strip()
        require(COMMIT.fullmatch(commit) is not None, "Invalid archive commit")
        # A race after this check is still rejected by ordinary nonforce push.
        require(remote_head(folder, environment) == parent, "Target branch advanced during packaging publication")
        run_git(folder, environment, ["push", "--porcelain", "origin", commit + ":refs/heads/" + TARGET])
        require(remote_head(folder, environment) == commit, "Published ref is not the new exact commit")
    return {"status": "published", "repository": REPOSITORY, "branch": TARGET,
            "parent": parent, "commit": commit, "tree": tree, "source_commit": source_commit,
            "files": sorted(paths.values()), "force_push": False, "ledger_modified": False}

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--directory", type=Path, required=True)
    parser.add_argument("--policy", type=Path, required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--receipt", type=Path, required=True)
    args = parser.parse_args()
    try:
        policy = parse_json(args.policy.read_bytes())
        publication = validate_policy(policy)
        require(COMMIT.fullmatch(args.source_commit) is not None, "Exact source pin is required")
        head = subprocess.run(["git", "rev-parse", "HEAD"], cwd=ROOT,
                              capture_output=True, text=True, check=True).stdout.strip()
        require(head == args.source_commit, "Publication checkout is not the verified source")
        for relative in policy["runtime_sources"] + [args.policy.resolve().relative_to(ROOT).as_posix()]:
            original = subprocess.run(["git", "show", args.source_commit + ":" + relative], cwd=ROOT,
                                      capture_output=True, check=True).stdout
            require(sha_bytes(original) == sha_file(ROOT / relative), "Publication runtime differs from commit")
        report, _ = verify(args.directory, expected_source=args.source_commit)
        scope = report["scope"]
        require(scope["durability_policy_sha256"] == sha_file(args.policy)
                and scope["accepted_base"]["source_commit"] == policy["accepted_base_source_commit"]
                and scope["native_evidence"] == policy["native_evidence"], "Published scope differs from reviewed policy")
        require(str(os.environ.get("GITHUB_RUN_ID")) == scope["aggregate_run_id"]
                and str(os.environ.get("GITHUB_RUN_ATTEMPT")) == scope["aggregate_run_attempt"],
                "Publication is not in the original completed aggregate workflow attempt")
        for name in OUTPUTS:
            require((args.directory / name).stat().st_size <= policy["max_archive_bytes"], "Publication file exceeds size cap")
        token = os.environ.get("GITHUB_TOKEN", "")
        origin = validate_completed_job(GitHub(REPOSITORY, token), scope, args.source_commit, publication)
        result = push_bundle(args.directory, policy, args.source_commit, report, token)
        result["aggregate_job_id"] = origin["aggregate_job"]["id"]
        args.receipt.parent.mkdir(parents=True, exist_ok=True)
        args.receipt.write_bytes(canonical(result))
        print(canonical(result).decode())
        return 0
    except Exception as error:
        args.receipt.parent.mkdir(parents=True, exist_ok=True)
        args.receipt.write_bytes(canonical({"status": "blocked", "error": str(error),
                                           "target_branch": TARGET, "force_push": False}))
        print("Durable publication blocked; see publication receipt", file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
