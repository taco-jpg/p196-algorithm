#!/usr/bin/env python3
"""Prepare/check a fresh-main K1 overlay; publish only its exact checked descendant."""
from __future__ import annotations
import argparse
import base64
import copy
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import resource
import signal
import subprocess
import sys
import time

import acceptance

CP = "research/checkpoints/serotine68-k1-parityflip"
REMOTE = "https://github.com/taco-jpg/p196-algorithm.git"
PHASES = [
    ("tests", ["python3", "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"], 180),
    ("write", ["python3", "-B", "tools/research_catalog.py", "--write"], 420),
    ("check", ["python3", "-B", "tools/research_catalog.py", "--check"], 420),
    ("references", ["python3", "-B", "tools/check_references.py", "--check"], 120),
    ("checkpoints", ["python3", "-B", "tools/audit_checkpoints.py", "--check"], 120),
    ("preservation", ["python3", "-B", "tools/audit_preservation.py", "--check"], 120),
]


def need(ok, message):
    if not ok:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git(repo, *args, data=None, env=None, timeout=180):
    return subprocess.check_output(["git", *args], cwd=repo, input=data, env=env,
                                   stderr=subprocess.STDOUT, timeout=timeout)


def save(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".pending")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    os.replace(temporary, path)


def safe_path(repo, name):
    part = PurePosixPath(name)
    need(not part.is_absolute() and ".." not in part.parts and part.parts, "Unsafe payload path")
    path = repo / part
    need(not any(p.is_symlink() for p in [path, *path.parents] if p != repo.parent), "Symlinked payload path")
    return path


def changes(repo, base):
    tracked = git(repo, "diff", "--name-only", "--no-renames", "-z", base).decode().split("\0")
    untracked = git(repo, "ls-files", "--others", "--exclude-standard", "-z").decode().split("\0")
    return set(filter(None, tracked + untracked))


def overlay(repo, plan):
    allowed = set()
    active = {"lean/" + name.replace(".", "/") + ".lean" for name in plan["active_modules"]}
    active.update(plan["registry_fragments"])
    need(plan["annotation_path"] == "docs/catalog/coverage_annotations.json", "Unexpected annotation destination")
    for item in plan["payload"]:
        need(item["path"] in active or item["path"].startswith(CP + "/accepted/")
             or item["path"].startswith(CP + "/attempts/"), "Payload widens the reviewed publication scope")
        path = safe_path(repo, item["path"])
        need(item["path"] not in allowed, "Duplicate payload destination")
        allowed.add(item["path"])
        source = item["source_commit"]
        need(re.fullmatch(r"[0-9a-f]{40}", source), "Invalid immutable payload source")
        entry = git(repo, "ls-tree", source, "--", item["source_path"]).decode().split("\t")[0].split()
        need(entry == ["100644", "blob", item["git_blob"]], "Payload Git identity or mode differs")
        raw = git(repo, "show", source + ":" + item["source_path"])
        need(len(raw) == item["bytes"] and ("sha256" not in item or digest(raw) == item["sha256"]),
             "Payload bytes differ: " + item["path"])
        if path.exists():
            need(path.is_file() and path.read_bytes() == raw, "Existing main payload conflicts: " + item["path"])
        else:
            path.parent.mkdir(parents=True, exist_ok=True)
            path.write_bytes(raw)
    annotation_path = safe_path(repo, plan["annotation_path"])
    original = annotation_path.read_text()
    annotation = json.loads(original)
    unchanged = copy.deepcopy(annotation)
    formatting = None
    for ascii_only in (True, False):
        for sort_keys in (False, True):
            if json.dumps(annotation, indent=2, ensure_ascii=ascii_only, sort_keys=sort_keys) + "\n" == original:
                formatting = {"indent": 2, "ensure_ascii": ascii_only, "sort_keys": sort_keys}
    need(formatting is not None, "Current annotation formatting needs an explicit reviewed adapter")
    for path, review in plan["annotations"].items():
        paper = safe_path(repo, path).read_bytes()
        need(digest(paper) == review["paper_sha256"]
             and hashlib.sha1(b"blob " + str(len(paper)).encode() + b"\0" + paper).hexdigest() == review["paper_git_blob"],
             "Current source paper changed since statement review: " + path)
        row = annotation["reviewed_sources"][path]
        need(row == review["before"] or row == review["after"] or row in review.get("accepted_before", []),
             "Concurrent annotation requires reconciliation: " + path)
        annotation["reviewed_sources"][path] = review["after"]
        unchanged["reviewed_sources"][path] = review["after"]
    need(annotation == unchanged, "An unrelated annotation changed")
    annotation_path.write_text(json.dumps(annotation, **formatting) + "\n")
    allowed.add(plan["annotation_path"])
    return allowed


def identities(repo, paths):
    return {path: digest((repo / path).read_bytes()) if (repo / path).is_file() else None for path in paths}


def limits(cap):
    resource.setrlimit(resource.RLIMIT_AS, (8 * 1024**3, 8 * 1024**3))
    resource.setrlimit(resource.RLIMIT_CPU, (cap, cap))
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})


def stop(proc):
    if proc is None:
        return
    for signum in (signal.SIGTERM, signal.SIGKILL):
        try:
            os.killpg(proc.pid, signum)
        except ProcessLookupError:
            pass
        try:
            proc.wait(timeout=2)
        except subprocess.TimeoutExpired:
            pass


def run(repo, output, state, name, command, cap):
    remaining = int(state["deadline"] - time.time())
    cap = min(cap, max(1, remaining))
    row = {"phase": name, "command": command, "log": name + ".log", "timeout_seconds": cap,
           "status": "STARTED", "returncode": None}
    state["invocations"].append(row)
    save(output / "state.json", state)
    log = output / row["log"]
    proc = None
    started = time.monotonic()
    environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    environment.pop("GITHUB_TOKEN", None)
    environment.pop("GH_TOKEN", None)
    try:
        need(remaining > 0, "Fixed maintenance deadline exhausted")
        with log.open("wb") as stream:
            proc = subprocess.Popen(command, cwd=repo, env=environment, stdout=stream,
                                    stderr=subprocess.STDOUT, start_new_session=True,
                                    preexec_fn=lambda: limits(cap))
            proc.wait(timeout=cap)
            row.update(status="COMPLETED", returncode=proc.returncode)
    except subprocess.TimeoutExpired:
        row.update(status="TIMEOUT", returncode=124)
    except BaseException as exc:
        row.update(status="EXECUTION_ERROR", error=type(exc).__name__ + ": " + str(exc), returncode=125)
        if not isinstance(exc, (OSError, ValueError)):
            raise
    finally:
        stop(proc)
        if not log.exists():
            log.write_text(row.get("error", "Command did not start") + "\n")
        raw = log.read_bytes()
        row.update(seconds=time.monotonic() - started, log_sha256=digest(raw), log_bytes=len(raw))
        save(output / "state.json", state)
    print(json.dumps({"phase": name, "returncode": row["returncode"]}), flush=True)
    return row["returncode"] == 0


def commit_tree(repo, tree, parents, message):
    environment = dict(os.environ, GIT_AUTHOR_NAME="P196 K1 integration", GIT_AUTHOR_EMAIL="actions@users.noreply.github.com",
                       GIT_COMMITTER_NAME="P196 K1 integration", GIT_COMMITTER_EMAIL="actions@users.noreply.github.com")
    args = ["commit-tree", tree]
    for parent in parents:
        args.extend(["-p", parent])
    return git(repo, *args, data=message.encode(), env=environment).decode().strip()


def prepare(repo, controls, output, plan, plan_raw):
    need(not output.exists(), "Use a fresh integration evidence directory")
    output.mkdir(parents=True)
    control_source = git(controls, "rev-parse", "HEAD").decode().strip()
    need(control_source == os.environ["GITHUB_SHA"] and os.environ["GITHUB_REF"] == "refs/heads/" + plan["branch"],
         "Wrong finite control branch or immutable control checkout")
    need(not git(repo, "status", "--porcelain", "-z"), "Fresh main checkout must start clean")
    state = {"schema": 1, "status": "PREPARING", "control_source": control_source,
             "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
             "plan_sha256": digest(plan_raw), "scope": plan["scope"], "new_proof_commands": 0,
             "deadline": int(time.time()) + 18 * 60, "invocations": [], "main_updates": 0,
             "repository": str(repo), "owned_files": [], "prepared_at": int(time.time())}
    save(output / "state.json", state)
    try:
        # This fetch occurs inside the shared workflow concurrency group, after queue admission.
        git(repo, "fetch", "--no-tags", "origin", "refs/heads/main")
        base = git(repo, "rev-parse", "FETCH_HEAD").decode().strip()
        git(repo, "checkout", "--detach", base)
        state["expected_main"] = base
        state["base_tree"] = git(repo, "rev-parse", base + "^{tree}").decode().strip()
        commits = {control_source, plan["proof_receipts"]["original_source"]}
        commits.update(row["source_commit"] for row in plan["payload"])
        for commit in sorted(commits):
            need(re.fullmatch(r"[0-9a-f]{40}", commit), "Invalid pinned source commit")
            present = subprocess.run(["git", "cat-file", "-e", commit + "^{commit}"], cwd=repo,
                                     stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=30)
            if present.returncode:
                git(repo, "fetch", "--no-tags", "--depth=1", "origin", commit)
        allowed = overlay(repo, plan)
        state["owned_files"] = sorted(allowed)
        changed = changes(repo, base)
        need(changed <= allowed, "Unreviewed source-overlay mutation")
        active = {"lean/" + name.replace(".", "/") + ".lean" for name in plan["active_modules"]}
        active.update(plan["registry_fragments"])
        need({p for p in changed if p.startswith("lean/")} <= active, "Unexpected active Lean change")
        state["acceptance"] = acceptance.validate(repo, controls, output / "proof-intake", plan, git, digest)
        state["source_changes"] = sorted(changed)
        (output / "source-overlay.patch").write_bytes(git(repo, "diff", "--binary", base))
        if changed:
            git(repo, "add", "-A", "--", *sorted(changed))
            tree = git(repo, "write-tree").decode().strip()
            need(set(filter(None, git(repo, "diff", "--name-only", "-z", base, tree).decode().split("\0"))) == changed,
                 "Written source tree differs from reviewed overlay")
            parents = [base]
            present = subprocess.run(["git", "merge-base", "--is-ancestor", control_source, base], cwd=repo, timeout=30)
            if present.returncode:
                parents.append(control_source)
            candidate = commit_tree(repo, tree, parents,
                                    "Integrate exact accepted K1 parity-flip sources and scoped evidence\n")
            git(repo, "checkout", "--detach", candidate)
        else:
            candidate = base
        need(not git(repo, "status", "--porcelain", "-z"), "Source candidate is not clean")
        state["source_candidate"] = candidate
        state["source_candidate_tree"] = git(repo, "rev-parse", candidate + "^{tree}").decode().strip()
        state["protected_trees"] = {p: git(repo, "rev-parse", candidate + ":" + p).decode().strip()
                                     for p in ("lean", "tools", "AGENTS.md", ".github")}
        # Recover the same immutable historical inputs used by the installed organization workflow.
        historical = {"4d4dd7f7a6b7310187c28fd19a79ecd81b584b27", "ac6c154bdc8d5c9a4dafc08ffba9e34579f28476"}
        for path in repo.rglob("source_manifest.json"):
            record = json.loads(path.read_bytes())
            commit = record.get("verified_source_commit") or record.get("source_commit")
            if commit is not None:
                need(isinstance(commit, str) and re.fullmatch(r"[0-9a-f]{40}", commit), "Invalid historical checkpoint source")
                historical.add(commit)
        for commit in sorted(historical):
            present = subprocess.run(["git", "cat-file", "-e", commit + "^{commit}"], cwd=repo,
                                     stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL, timeout=30)
            if present.returncode:
                git(repo, "fetch", "--no-tags", "--depth=1", "origin", commit)
        sys.path.insert(0, str(repo / "tools"))
        from research_catalog import OUTPUTS, OBSOLETE_OUTPUTS
        outputs, obsolete = list(OUTPUTS), sorted(OBSOLETE_OUTPUTS)
        need(len(outputs) == len(set(outputs)) and all(p.startswith("docs/") for p in outputs + obsolete),
             "Unexpected canonical output paths")
        for path in outputs + obsolete:
            safe_path(repo, path)
        state.update(declared_outputs=outputs, obsolete_outputs=obsolete,
                     catalog_before=identities(repo, outputs + obsolete),
                     maintenance_tool_sha256=identities(repo, ["tools/research_catalog.py", "tools/check_references.py",
                                                             "tools/audit_checkpoints.py", "tools/audit_preservation.py"]))
        save(output / "state.json", state)
        rules_ok = run(repo, output, state, "source-rules",
                       ["python3", "-B", "tools/verify.py", "--rules-only", "--report-json", str(output / "source-rules.json")], 120)
        passed = rules_ok
        for name, command, cap in PHASES:
            passed = run(repo, output, state, name, command, cap) and passed
        actual = changes(repo, candidate)
        state["unexpected_changed_paths"] = sorted(actual - set(outputs) - set(obsolete))
        state["missing_outputs"] = [p for p in outputs if not (repo / p).is_file()]
        state["undeleted_obsolete_outputs"] = [p for p in obsolete if (repo / p).exists()]
        state["head_unchanged"] = git(repo, "rev-parse", "HEAD").decode().strip() == candidate
        state["catalog_after"] = identities(repo, outputs + obsolete)
        state["generated_changes"] = sorted(actual)
        (output / "generated.patch").write_bytes(git(repo, "diff", "--binary", candidate, "--", *outputs, *obsolete))
        (output / "git-status.txt").write_bytes(git(repo, "status", "--short"))
        need(passed and not state["unexpected_changed_paths"] and not state["missing_outputs"]
             and not state["undeleted_obsolete_outputs"] and state["head_unchanged"], "Actual maintenance gates did not pass")
        for path, review in plan["annotations"].items():
            need(digest((repo / path).read_bytes()) == review["paper_sha256"], "Original paper changed during maintenance")
        if actual:
            git(repo, "add", "-A", "--", *sorted(actual))
        tree = git(repo, "write-tree").decode().strip()
        written = set(filter(None, git(repo, "diff", "--name-only", "-z", candidate, tree).decode().split("\0")))
        need(written == actual, "Immutable generated tree differs from the checked paths")
        for path, pin in state["protected_trees"].items():
            need(git(repo, "rev-parse", tree + ":" + path).decode().strip() == pin, "Maintenance changed protected inputs: " + path)
        for path in outputs:
            need(digest(git(repo, "show", tree + ":" + path)) == state["catalog_after"][path], "Written catalog output differs")
        final = candidate if not actual else commit_tree(repo, tree, [candidate],
                "Record canonical catalog for accepted K1 parity-flip integration\n\n"
                "All six original maintenance gates passed in run " + state["run_id"] + ".\n"
                "Original proof acceptance reused; no new Lean build or replay.\n")
        git(repo, "merge-base", "--is-ancestor", base, final)
        state.update(status="CHECKED_TREE_READY", publication_commit=final, publication_tree=tree,
                     checked_at=int(time.time()), final_changed_paths=sorted(set(filter(None,
                     git(repo, "diff", "--name-only", "-z", base, final).decode().split("\0")))))
        need(set(state["final_changed_paths"]) <= allowed | set(outputs) | set(obsolete), "Final tree contains unreviewed changes")
    except BaseException as exc:
        state.update(status="PREPARATION_FAILED", error=type(exc).__name__ + ": " + str(exc))
        raise
    finally:
        save(output / "state.json", state)
    return state


def publish(repo, controls, output, plan, plan_raw):
    state = json.loads((output / "state.json").read_bytes())
    need(state["status"] == "CHECKED_TREE_READY" and state["plan_sha256"] == digest(plan_raw),
         "No exact reviewed checked tree is ready")
    need(state["repository"] == str(repo) and state["control_source"] == os.environ["GITHUB_SHA"]
         and git(controls, "rev-parse", "HEAD").decode().strip() == state["control_source"],
         "Control source or prepared checkout changed")
    need(os.environ["GITHUB_REF"] == "refs/heads/" + plan["branch"], "Wrong publication branch")
    need(int(time.time()) < state["deadline"], "Fixed maintenance/publication budget exhausted")
    need([x["phase"] for x in state["invocations"]] == ["source-rules", *[x[0] for x in PHASES]]
         and all(x["status"] == "COMPLETED" and x["returncode"] == 0 for x in state["invocations"]),
         "Every original maintenance gate and source-rule check must pass")
    for row in state["invocations"]:
        need(digest((output / row["log"]).read_bytes()) == row["log_sha256"], "Actual gate log changed")
    commit, tree = (state[k] for k in ("publication_commit", "publication_tree"))
    need(git(repo, "rev-parse", commit + "^{tree}").decode().strip() == tree, "Immutable checked publication tree differs")
    need(set(filter(None, git(repo, "diff", "--name-only", "-z", state["expected_main"], commit).decode().split("\0")))
         == set(state["final_changed_paths"]), "Checked publication diff differs")
    allowed = set(state["owned_files"]) | set(state["declared_outputs"]) | set(state["obsolete_outputs"])
    need(set(state["final_changed_paths"]) <= allowed, "Unexpected publication path")
    for path, wanted in state["protected_trees"].items():
        need(git(repo, "rev-parse", tree + ":" + path).decode().strip() == wanted, "Protected checked tree changed")
    for path in state["declared_outputs"]:
        need(digest(git(repo, "show", tree + ":" + path)) == state["catalog_after"][path], "Checked output blob changed")
    for path, review in plan["annotations"].items():
        need(digest(git(repo, "show", tree + ":" + path)) == review["paper_sha256"], "Original mathematical paper changed")
    git(repo, "merge-base", "--is-ancestor", state["expected_main"], commit)
    token = base64.b64encode(("x-access-token:" + os.environ["GITHUB_TOKEN"]).encode()).decode()
    environment = dict(os.environ, GIT_CONFIG_COUNT="1", GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
                       GIT_CONFIG_VALUE_0="AUTHORIZATION: basic " + token)
    expected = [state["expected_main"], "refs/heads/main"]
    observed = git(repo, "ls-remote", "--exit-code", REMOTE, "refs/heads/main", env=environment, timeout=45).decode().split()
    state["main_before_push"] = observed
    if observed != expected:
        state.update(status="STALE_MAIN_REASSEMBLY_REQUIRED", main_updates=0,
                     error="Main moved after preparation. A fresh source overlay and all catalog gates are required; no write attempted.")
        save(output / "state.json", state)
        raise ValueError(state["error"])
    if commit == state["expected_main"]:
        state.update(status="ALREADY_PRESENT_AND_CHECKED", main_updates=0)
        save(output / "state.json", state)
        return state
    state.update(status="PUSH_OUTCOME_UNCONFIRMED", main_updates=None, main_update_attempts=1)
    save(output / "state.json", state)
    pushed = subprocess.run(["git", "push", "--porcelain", REMOTE, commit + ":refs/heads/main"],
                            cwd=repo, env=environment, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, timeout=60)
    (output / "main-push.original.log").write_bytes(pushed.stdout)
    state["push_returncode"] = pushed.returncode
    state["push_log_sha256"] = digest(pushed.stdout)
    try:
        live = git(repo, "ls-remote", "--exit-code", REMOTE, "refs/heads/main", env=environment, timeout=45).decode().split()
        state["main_after_push"] = live
        need(live == [commit, "refs/heads/main"], "Publication outcome requires read-only reconciliation; do not retry the write")
        git(repo, "fetch", "--no-tags", "--depth=1", REMOTE, commit, env=environment, timeout=90)
        remote_tree = git(repo, "rev-parse", "FETCH_HEAD^{tree}").decode().strip()
        need(remote_tree == tree, "Remote exact-tree readback differs")
        state.update(status="PUBLISHED_CHECKED_FAST_FORWARD", main_updates=1, remote_tree=remote_tree,
                     confirmed_after_transport_error=pushed.returncode != 0, published_at=int(time.time()))
    finally:
        save(output / "state.json", state)
    return state


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--controls", type=Path, required=True)
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    action = parser.add_mutually_exclusive_group(required=True)
    action.add_argument("--prepare", action="store_true")
    action.add_argument("--publish", action="store_true")
    args = parser.parse_args()
    repo, controls, output = args.repo.resolve(), args.controls.resolve(), args.output.absolute()
    raw = args.plan.read_bytes()
    plan = json.loads(raw)
    operation = prepare if args.prepare else publish
    result = operation(repo, controls, output, plan, raw)
    print(json.dumps({"status": result["status"], "expected_main": result.get("expected_main"),
                      "publication_commit": result.get("publication_commit"), "main_updates": result["main_updates"]}), flush=True)


if __name__ == "__main__":
    main()
