#!/usr/bin/env python3
"""Publish only a fully checked A85 catalog tree through an exact main lease."""
from __future__ import annotations
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tempfile
import time

ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tools"))
from a85_source_context import checked_source
REPOSITORY = "taco-jpg/p196-algorithm"
BRANCH = "research/direct196-a-publish-serialized-5c8c105226cc"
HISTORICAL_ACCEPTED_LEAN_TREE = "c5d160bead51a64715c8839c46f80cd4a821a5de"
LEAN_TREE = "23d6f245fd9a167d8c6d55f7b1bd10692e321b1f"
PROOF_SOURCE = "bc633b238527d1e581f5eb43c993ea895d99a79b"
PROOF_SHA = "d21efa486f10258706d7c35e3519825d0658911729196d5fdf0df60cd3477ab1"
PREFIX = "calculation/direct196_odd_overflow_5c8c"


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def git(*arguments, data=None, environment=None):
    return subprocess.check_output(["git", *arguments], cwd=ROOT, input=data,
                                   env=environment, stderr=subprocess.STDOUT, timeout=45)


def check_receipt(receipt, source, outputs, obsolete):
    need(receipt["status"] == "PASS"
         and receipt["source_commit"] == receipt["checked_out_commit"] == source,
         "maintenance is not the exact passed checkout")
    need([x["phase"] for x in receipt["invocations"]] ==
         ["tests", "write", "check", "references", "checkpoints", "preservation"]
         and all(x["status"] == "COMPLETED" and x["returncode"] == 0
                 for x in receipt["invocations"]), "all six original gates must pass")
    need(receipt["declared_outputs"] == outputs and len(outputs) == 14
         and set(receipt["obsolete_outputs"]) == set(obsolete),
         "canonical output set differs")
    need(receipt["unexpected_changed_paths"] == []
         and receipt["missing_outputs"] == []
         and receipt["undeleted_obsolete_outputs"] == []
         and receipt["head_unchanged"] is True, "maintenance changed non-output sources")


def check_proof(report):
    need(report["status"] == "passed" and report["errors"] == []
         and report["source_commit"] == PROOF_SOURCE, "original A85 proof gate")
    need(all(report["phases"][name]["status"] == "passed"
             for name in ("rules", "build", "kernel_replay", "axioms")), "original proof phases")
    audits = report["endpoint_audits"]
    counts = {"Direct196FullAContinuation": 68, "Direct196Overflow": 104}
    need(isinstance(audits, dict) and set(audits) == set(counts),
         "original endpoint project map")
    all_names = []
    for project, count in counts.items():
        row = audits[project]
        need(isinstance(row, dict), "original endpoint project record")
        requested = row.get("requested")
        observed = row.get("observed_axioms")
        need(isinstance(requested, list)
             and all(isinstance(name, str) for name in requested)
             and len(requested) == len(set(requested)) == count,
             "original per-project endpoint count")
        need(isinstance(observed, dict) and set(observed) == set(requested),
             "original per-endpoint axiom binding")
        need(all(isinstance(axioms, list)
                 and all(isinstance(name, str) for name in axioms)
                 and set(axioms) <= {"propext", "Classical.choice", "Quot.sound"}
                 for axioms in observed.values()), "original endpoint axioms")
        all_names.extend(requested)
    need(len(all_names) == len(set(all_names)) == 172,
         "original combined endpoint scope")
    replay = report["phases"]["kernel_replay"]
    need(len(report["requested_build_modules"]) == 85
         and len(set(report["requested_build_modules"])) == 85
         and set(report["requested_audit_projects"]) ==
             {"Direct196FullAContinuation", "Direct196Overflow"}
         and replay["accepted_unchanged_count"] == 85
         and replay["requested_replay_count"] == 0
         and replay["incomplete_count"] == 0, "original 85/172/reuse scope")


def check_written_tree(tree, source, outputs, obsolete, after, changed):
    """Bind immutable Git-tree blobs, not just mutable worktree paths."""
    actual = set(filter(None, git("diff", "--name-only", "-z", source, tree).decode().split("\0")))
    need(actual == changed and actual <= set(outputs) | set(obsolete),
         "written tree changes an unchecked non-output path")
    for path in outputs:
        entry = git("ls-tree", tree, "--", path).decode().split("\t")[0].split()
        need(len(entry) == 3 and entry[:2] == ["100644", "blob"],
             "written output is not a regular Git blob: " + path)
        need(digest(git("cat-file", "blob", tree + ":" + path)) == after[path],
             "written output bytes differ from the checked receipt: " + path)
    if obsolete:
        need(not git("ls-tree", "-r", "--name-only", "-z", tree, "--", *obsolete),
             "obsolete output remains in the written tree")


def atomic_save_receipt(path, receipt):
    """Keep the last complete receipt if this process is interrupted."""
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(
                mode="w", encoding="utf-8", dir=path.parent,
                prefix=path.name + ".", suffix=".tmp", delete=False) as stream:
            temporary = Path(stream.name)
            json.dump(receipt, stream, indent=2, sort_keys=True)
            stream.write("\n")
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)


def record_transport_error(receipt, phase, error, directory):
    """Record an unknown transport outcome without exposing credentials."""
    receipt[phase + "_error_type"] = type(error).__name__
    if isinstance(error, subprocess.TimeoutExpired):
        receipt[phase + "_timed_out"] = True
        receipt[phase + "_timeout_seconds"] = error.timeout
    if isinstance(error, OSError):
        receipt[phase + "_errno"] = error.errno
    # File-backed subprocess output normally leaves these fields empty. Keep
    # any supplied captured bytes separately, without duplicating the live log.
    for attribute, suffix in (("output", "stdout"), ("stderr", "stderr")):
        raw = getattr(error, attribute, None)
        if raw is not None:
            path = directory / ("main-" + phase + ".exception." + suffix + ".original.log")
            with path.open("xb") as stream:
                stream.write(raw.encode("utf-8") if isinstance(raw, str) else raw)
            receipt[phase + "_exception_" + suffix + "_log"] = path.name


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--plan", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--preflight", action="store_true")
    args = parser.parse_args()
    args.out.parent.mkdir(parents=True, exist_ok=True)
    plan = json.loads(args.plan.read_text())
    source = checked_source(ROOT)
    head = git("rev-parse", "HEAD").decode().strip()
    receipt = {"schema": 1, "status": "STARTED", "source_commit": source,
               "workflow_source_commit": os.environ["GITHUB_SHA"],
               "source_preparation_sha256": os.environ.get("P196_PREPARED_SOURCE_SHA256"),
               "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
               "proof_calls": 0, "catalog_calls": 0, "main_updates": 0}
    def save():
        atomic_save_receipt(args.out, receipt)
    save()
    need(os.environ["GITHUB_REF"] == "refs/heads/" + BRANCH
         and head == source and re.fullmatch(r"[0-9a-f]{40}", source), "exact owned CI checkout")
    expected_main = plan["expected_main"]
    need(re.fullmatch(r"[0-9a-f]{40}", expected_main), "invalid expected main")
    need(int(time.time()) < int(os.environ["P196_MAINT_DEADLINE"]), "fixed maintenance budget exhausted")
    need(plan["accepted_lean_tree"] == HISTORICAL_ACCEPTED_LEAN_TREE
         and plan["publication_lean_tree"] == LEAN_TREE,
         "historical and publication Lean identities are not the reviewed pair")
    need(git("rev-parse", expected_main + "^{tree}").decode().strip()
         == plan["expected_main_tree"], "base root identity changed")
    need(git("rev-parse", "HEAD:lean").decode().strip() == LEAN_TREE,
         "publication Lean tree changed")
    need(git("rev-parse", expected_main + ":lean").decode().strip() == plan["base_lean_tree"],
         "base Lean identity changed")
    git("merge-base", "--is-ancestor", expected_main, source)
    need(not git("diff", "--name-only", expected_main, source, "--",
                 "AGENTS.md", "tools/verify.py", "tools/lean_source.py",
                 "lean/lean-toolchain", "lean/lakefile.toml", "lean/lakefile.lean",
                 "lean/lake-manifest.json", ".github/workflows/verify.yml"),
         "protected policy or proof gate changed")
    proof_raw = (ROOT / PREFIX / "verification/publication_A85/official.json").read_bytes()
    need(digest(proof_raw) == PROOF_SHA, "original proof report changed")
    proof = json.loads(proof_raw)
    check_proof(proof)
    changed_lean = git("diff", "--name-status", expected_main, source, "--", "lean").decode().splitlines()
    expected_additions = {"lean/" + module.replace(".", "/") + ".lean"
                          for module in proof["requested_build_modules"]}
    expected_additions.update({"lean/registry.d/Direct196FullAContinuation.json",
                               "lean/registry.d/Direct196Overflow.json"})
    need(set(changed_lean) == {"A\t" + path for path in expected_additions},
         "publication must add exactly the original 85 sources and two registries")
    observed = set(filter(None, git("diff", "--name-only", "-z", expected_main, source).decode().split("\0")))
    need(observed <= set(plan["owned_paths"]), "unreviewed publication path")
    for path, wanted in plan["checked_input_sha256"].items():
        need(digest((ROOT / path).read_bytes()) == wanted, "reviewed input changed: " + path)

    if args.preflight:
        live = git("ls-remote", "--exit-code", "https://github.com/" + REPOSITORY + ".git",
                   "refs/heads/main").decode().split()
        need(live == [expected_main, "refs/heads/main"],
             "main advanced before maintenance; rebase is required")
        receipt.update(status="SOURCE_LEASE_PREFLIGHT_PASS", expected_main=expected_main)
        save()
        return

    directory = Path(os.environ["RUNNER_TEMP"]) / "direct196-maintenance"
    raw = (directory / "receipt.json").read_bytes()
    maintenance = json.loads(raw)
    sys.path.insert(0, str(ROOT / "tools"))
    from research_catalog import OUTPUTS, OBSOLETE_OUTPUTS
    outputs, obsolete = list(OUTPUTS), sorted(OBSOLETE_OUTPUTS)
    check_receipt(maintenance, source, outputs, obsolete)
    need(maintenance["workflow_source_commit"] == os.environ["GITHUB_SHA"]
         and maintenance["source_preparation_sha256"] == os.environ.get("P196_PREPARED_SOURCE_SHA256"),
         "maintenance source preparation binding differs")
    for phase in maintenance["invocations"]:
        need(digest((directory / phase["log"]).read_bytes()) == phase["log_sha256"],
             "original gate log changed")
    for path in outputs:
        file = ROOT / path
        need(file.is_file() and not file.is_symlink()
             and digest(file.read_bytes()) == maintenance["after"][path],
             "checked output changed: " + path)
    changed = set(filter(None, git("diff", "--name-only", "-z", source).decode().split("\0")))
    untracked = set(filter(None, git("ls-files", "--others", "--exclude-standard", "-z").decode().split("\0")))
    need(not untracked and changed <= set(outputs) | set(obsolete),
         "non-catalog worktree mutation after the gate")
    need(changed == {item["path"] for item in maintenance["changed_files"]},
         "checked generated diff changed")
    receipt.update(expected_main=expected_main, maintenance_receipt_sha256=digest(raw),
                   original_proof_report_sha256=PROOF_SHA,
                   accepted_lean_tree=HISTORICAL_ACCEPTED_LEAN_TREE,
                   publication_lean_tree=LEAN_TREE, base_lean_tree=plan["base_lean_tree"],
                   modules=85, endpoints=172, accepted_exact_reuses=85, fresh_replays=0,
                   gates_passed=[x["phase"] for x in maintenance["invocations"]])
    save()

    token = base64.b64encode(("x-access-token:" + os.environ["GITHUB_TOKEN"]).encode()).decode()
    environment = dict(os.environ, GIT_CONFIG_COUNT="1",
        GIT_CONFIG_KEY_0="http.https://github.com/.extraheader",
        GIT_CONFIG_VALUE_0="AUTHORIZATION: basic " + token,
        GIT_AUTHOR_NAME="P196 publication", GIT_AUTHOR_EMAIL="actions@users.noreply.github.com",
        GIT_COMMITTER_NAME="P196 publication", GIT_COMMITTER_EMAIL="actions@users.noreply.github.com")
    remote = "https://github.com/" + REPOSITORY + ".git"
    live = git("ls-remote", "--exit-code", remote, "refs/heads/main", environment=environment).decode().split()
    need(len(live) == 2 and live[1] == "refs/heads/main" and live[0] == expected_main,
         "main advanced; nothing will be published")
    if changed:
        git("add", "-A", "--", *sorted(changed))
    staged = set(filter(None, git("diff", "--cached", "--name-only", "-z", source).decode().split("\0")))
    need(staged == changed, "unexpected staged file")
    tree = git("write-tree").decode().strip()
    need(git("rev-parse", tree + ":lean").decode().strip() == LEAN_TREE, "generated tree changed Lean")
    check_written_tree(tree, source, outputs, obsolete, maintenance["after"], changed)
    message = ("Publish accepted A85 sources and canonical catalog outputs\n\n"
               "Source gate: " + PROOF_SOURCE + " (85 exact reuses, 172 audits, 0 fresh replays).\n"
               "Checked candidate: " + source + ".\n"
               "Original workflow source: " + os.environ["GITHUB_SHA"] + ".\n"
               "Maintenance receipt SHA256: " + digest(raw) + ".\n"
               "All six original maintenance gates passed in run " + os.environ["GITHUB_RUN_ID"] + ".\n")
    commit = git("commit-tree", tree, "-p", source, data=message.encode(), environment=environment).decode().strip()
    git("merge-base", "--is-ancestor", expected_main, commit)
    receipt.update(status="EXACT_LEASE_READY", publication_commit=commit, publication_tree=tree)
    save()
    # The exact expected-object lease publishes only the checked descendant.
    # No history rewrite or unchecked fallback is permitted.
    push_log_path = args.out.parent / "main-push.original.log"
    # Open evidence before the write. Never overwrite another attempt's log.
    with push_log_path.open("xb") as push_log:
        receipt.update(status="PUSH_OUTCOME_UNCONFIRMED", main_update_attempts=1,
                       main_updates=None, push_returncode=None,
                       push_log=push_log_path.name)
        save()
        try:
            pushed = subprocess.run(
                ["git", "push", "--porcelain", "--force-with-lease=refs/heads/main:" + expected_main,
                 remote, commit + ":refs/heads/main"], cwd=ROOT, env=environment,
                stdout=push_log, stderr=subprocess.STDOUT, timeout=45)
            receipt["push_returncode"] = pushed.returncode
        except (OSError, subprocess.TimeoutExpired) as error:
            record_transport_error(receipt, "push", error, args.out.parent)
    confirmed = receipt["push_returncode"] == 0
    if confirmed:
        receipt.update(status="PUBLISHED_EXACT_FAST_FORWARD_LEASE", main_updates=1)
    # Persist the actual push outcome before a potentially interrupted readback.
    save()
    if not confirmed:
        # A transport error can follow server acceptance. Never infer that the
        # update did not happen and never retry the write automatically.
        readback_log_path = args.out.parent / "main-readback.original.log"
        receipt.update(readback_returncode=None, readback_log=readback_log_path.name)
        save()
        try:
            with readback_log_path.open("xb") as readback_log:
                observed = subprocess.run(
                    ["git", "ls-remote", "--exit-code", remote, "refs/heads/main"],
                    cwd=ROOT, env=environment, stdout=readback_log,
                    stderr=subprocess.STDOUT, timeout=45)
                receipt["readback_returncode"] = observed.returncode
                observed.check_returncode()
            observed_main = readback_log_path.read_bytes().decode().split()
            receipt["main_readback_after_push_error"] = observed_main
            confirmed = observed_main == [commit, "refs/heads/main"]
            if confirmed:
                receipt.update(status="PUBLISHED_CONFIRMED_AFTER_TRANSPORT_ERROR", main_updates=1)
        except (OSError, subprocess.SubprocessError, UnicodeError) as error:
            record_transport_error(receipt, "readback", error, args.out.parent)
    save()
    need(confirmed, "push outcome unconfirmed; read-only reconciliation is required")
    print(json.dumps(receipt, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
