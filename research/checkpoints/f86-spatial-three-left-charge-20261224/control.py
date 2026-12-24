#!/usr/bin/env python3
"""Integrate frozen checked P196 sources using the unchanged canonical gate."""
import hashlib
import json
import os
import subprocess
import sys
from pathlib import Path

BASE = "696a4dd23f2105cf35316b542ea4966293a0efa6"
BRANCH = "research/f86-spatial-three-left-charge-20261224"
ROOT = "research/checkpoints/f86-spatial-three-left-charge-20261224"
BOOTSTRAP = {".github/workflows/research-f86-spatial-three-left-charge.yml", ROOT + "/control.py", ROOT + "/intake.json"}
GENERATED = {"docs/FILE_INDEX.md", "docs/FORMALIZATION_BACKLOG.md", "docs/RESEARCH_INDEX.md",
             "docs/catalog/files.csv", "docs/catalog/projects.json", "docs/catalog/sources.json",
             "docs/catalog/summary.json", "docs/catalog/duplicates.json",
             "docs/catalog/archives.csv.gz", "docs/DRAFT_INDEX.md",
             "docs/ARCHIVE_CONTENTS.md", "docs/COMPUTATION_INDEX.md",
             "docs/catalog/audits.json", "docs/catalog/endpoints.csv"}
TOOLS = {"tools/verify.py": "825200eb2e40fa0e5954907e7174fe2e0da2a9fd522fed55847c8d4e85eef8b9",
         "tools/lean_source.py": "95d3a207389dca4ef4158f65a6e823005691ee9c9407726566b070a022e0d764"}
OUT = Path(os.environ["RUNNER_TEMP"]) / "f86-spatial-three-left-charge"
OUT.mkdir(exist_ok=True)

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def paths(*args):
    return set(filter(None, subprocess.check_output(["git", *args]).decode().split("\0")))

def tree(ref):
    result = {}
    for row in subprocess.check_output(["git", "ls-tree", "-rz", ref]).split(b"\0"):
        if row:
            meta, path = row.split(b"\t", 1)
            result[path.decode()] = meta.decode()
    return result

def write(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def clean():
    subprocess.run(["git", "diff", "--exit-code"], check=True)
    subprocess.run(["git", "diff", "--cached", "--exit-code"], check=True)
    assert not git("ls-files", "--others", "--exclude-standard"), "Untracked source files exist."

def same(expected, actual, names, label):
    bad = [p for p in sorted(names) if expected.get(p) != actual.get(p)]
    if bad:
        raise RuntimeError(label + ": " + repr(bad[:40]))

def pinned_tools():
    for p, expected in TOOLS.items():
        assert hashlib.sha256(Path(p).read_bytes()).hexdigest() == expected, p

def main_head():
    return git("ls-remote", "origin", "refs/heads/main").split()[0]

def protected(name):
    return name.startswith(("lean/", "tools/")) or name.endswith("AGENTS.md")

def check_payload(intake):
    seen = set()
    for item in intake["payload"]:
        p = item["path"]
        assert p not in seen and p not in BOOTSTRAP and p not in GENERATED, p
        assert not p.startswith("/") and ".." not in Path(p).parts, p
        seen.add(p)
        raw = Path(p).read_bytes()
        assert hashlib.sha256(raw).hexdigest() == item["sha256"], p
        assert len(raw) == item["bytes"], p
    return seen

def bundle(round_dir, head):
    subprocess.run(["git", "update-ref", "refs/heads/f86-checked-spatial-three-left-charge", head], check=True)
    p = round_dir / "checked_source.bundle"
    subprocess.run(["git", "bundle", "create", str(p), "refs/heads/f86-checked-spatial-three-left-charge", "^" + BASE], check=True)
    write(round_dir / "bundle_receipt.json", {"sha256": hashlib.sha256(p.read_bytes()).hexdigest(),
          "bytes": p.stat().st_size, "prerequisite": BASE, "head": head})

assert os.environ["GITHUB_REF_NAME"] == BRANCH
operation = sys.argv[1]
number = int(sys.argv[2])
assert 1 <= number <= 12
round_dir = OUT / ("round_%04d" % number)
intake = json.loads(Path(ROOT + "/intake.json").read_text())
assert intake["base"] == BASE and intake["P196_resolved"] is False

if operation == "prepare":
    round_dir.mkdir(exist_ok=False)
    initial = git("rev-parse", "HEAD")
    clean()
    pinned_tools()
    payload_paths = check_payload(intake)
    initial_tree = tree(initial)
    if number == 1:
        assert initial == os.environ["GITHUB_SHA"]
        assert git("show", "-s", "--format=%P", initial) == BASE
        assert paths("diff", "--name-only", "-z", BASE, initial) == payload_paths | BOOTSTRAP
        base_tree = tree(BASE)
        changed_existing = {p for p in base_tree if base_tree[p] != initial_tree.get(p)}
        assert changed_existing == set(intake["allowed_existing_payload_changes"])
        for p, digest in intake["allowed_existing_payload_changes"].items():
            raw = subprocess.check_output(["git", "show", BASE + ":" + p])
            assert hashlib.sha256(raw).hexdigest() == digest
        same(base_tree, initial_tree, set(base_tree) - changed_existing, "Existing repository data changed")
    else:
        prior = json.loads((OUT / ("round_%04d" % (number - 1)) / "publication_receipt.json").read_text())
        assert prior["status"] == "NOT_PUSHED_MAIN_ADVANCED" and prior["commit"] == initial
    upstream = main_head()
    subprocess.run(["git", "fetch", "origin", upstream], check=True)
    subprocess.run(["git", "merge-base", "--is-ancestor", BASE, upstream], check=True)
    common = git("merge-base", initial, upstream)
    upstream_tree = tree(upstream)
    changed_upstream = paths("diff", "--name-only", "-z", common, upstream)
    assert not {p for p in changed_upstream if p.startswith("tools/") or p.endswith("AGENTS.md")}, \
        "Concurrent verification or policy changes require full review."
    guarded = {p for p in initial_tree if protected(p)}
    same(initial_tree, upstream_tree, guarded & changed_upstream,
         "Concurrent edits to existing mathematical or verification files require review")
    same(initial_tree, upstream_tree, (BOOTSTRAP | payload_paths) & changed_upstream,
         "Concurrent intake/control collision requires review")
    subprocess.run(["git", "config", "user.name", "github-actions[bot]"], check=True)
    subprocess.run(["git", "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com"], check=True)
    merge = subprocess.run(["git", "merge", "--no-ff", "--no-commit", upstream])
    conflicts = paths("diff", "--name-only", "--diff-filter=U", "-z")
    assert merge.returncode in (0, 1) and conflicts <= GENERATED
    if merge.returncode:
        assert conflicts, "Merge failed without generated catalog conflicts."
    for p in sorted(conflicts):
        subprocess.run(["git", "checkout", "--ours", "--", p], check=True)
        subprocess.run(["git", "add", "--", p], check=True)
    merge_file = Path(git("rev-parse", "--git-path", "MERGE_HEAD"))
    parents = [initial]
    if merge_file.exists():
        assert merge_file.read_text().strip() == upstream
        parents.append(upstream)
    subprocess.run(["python3", "tools/research_catalog.py", "--write"], check=True)
    subprocess.run(["git", "add", "--", *sorted(GENERATED)], check=True)
    assert not paths("diff", "--name-only", "--diff-filter=U", "-z")
    subprocess.run(["git", "diff", "--check"], check=True)
    staged = tree(git("write-tree"))
    same(initial_tree, staged, set(initial_tree) - changed_upstream - GENERATED, "Existing research bytes changed")
    same(initial_tree, staged, guarded, "Protected source/control bytes changed")
    same(upstream_tree, staged, changed_upstream - GENERATED, "Concurrent main bytes changed")
    check_payload(intake)
    subprocess.run(["python3", "tools/research_catalog.py", "--check"], check=True)
    subprocess.run(["python3", "tools/check_references.py", "--check"], check=True)
    subprocess.run(["python3", "tools/audit_checkpoints.py", "--check"], check=True)
    subprocess.run(["python3", "tools/audit_preservation.py", "--check"], check=True)
    subprocess.run(["git", "commit", "--allow-empty", "-m", "Prepare exact spatial-three LEFT cap charge intake for canonical verification"], check=True)
    head = git("rev-parse", "HEAD")
    assert git("show", "-s", "--format=%P", head).split() == parents
    clean()
    receipt = {"status": "SOURCE_PREPARED_GATE_NOT_YET_RUN", "round": number, "bootstrap": os.environ["GITHUB_SHA"],
               "base": BASE, "main_before_gate": upstream, "common": common, "commit": head,
               "tree": git("rev-parse", "HEAD^{tree}"), "parents": parents,
               "protected_paths_preserved": len(guarded), "payload_paths": len(payload_paths),
               "resolved_generated_conflicts": sorted(conflicts), "P196_resolved": False}
    write(round_dir / "source_receipt.json", receipt)
    bundle(round_dir, head)
    print(json.dumps(receipt, sort_keys=True))
elif operation == "publish":
    clean()
    pinned_tools()
    check_payload(intake)
    receipt = json.loads((round_dir / "source_receipt.json").read_text())
    head = git("rev-parse", "HEAD")
    assert receipt["commit"] == head and receipt["tree"] == git("rev-parse", "HEAD^{tree}")
    p = round_dir / "verification.json"
    report = json.loads(p.read_text())
    assert report["status"] == "passed" and report["errors"] == []
    assert report["mode"] == "changed" and report["base"] == BASE and report["source_commit"] == head
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        assert report["phases"][phase]["status"] == "passed", phase
    assert report["phases"]["kernel_replay"]["incomplete_count"] == 0
    expected = receipt["main_before_gate"]
    subprocess.run(["git", "merge-base", "--is-ancestor", expected, head], check=True)
    before = main_head()
    if before != expected:
        write(round_dir / "publication_receipt.json", {"status": "NOT_PUSHED_MAIN_ADVANCED",
              "commit": head, "expected_main": expected, "observed_main": before, "force": False})
        sys.exit(75)
    write(round_dir / "publication_attempt.json", {"status": "ABOUT_TO_PUSH", "head": head,
          "expected_main": expected, "force": False})
    attempt = subprocess.run(["git", "push", "origin", "HEAD:refs/heads/main"])
    if attempt.returncode:
        after_failure = main_head()
        if after_failure != head:
            write(round_dir / "publication_receipt.json", {"status": "PUSH_FAILED_OR_UNCERTAIN_NO_AUTOMATIC_RETRY",
                  "commit": head, "expected_main": expected, "observed_main": after_failure,
                  "push_exit_code": attempt.returncode, "force": False})
            raise RuntimeError("Push failed or acceptance is uncertain; inspect ancestry before any retry.")
    write(round_dir / "publication_receipt.json", {"status": "PUSH_SUCCEEDED_READBACK_PENDING",
          "commit": head, "expected_previous": expected, "force": False,
          "report_sha256": hashlib.sha256(p.read_bytes()).hexdigest()})
    after = main_head()
    result = {"status": "PUSH_SUCCEEDED_READBACK_MATCH" if after == head else "PUSH_SUCCEEDED_READBACK_ADVANCED",
              "commit": head, "readback": after, "expected_previous": expected, "force": False,
              "report_sha256": hashlib.sha256(p.read_bytes()).hexdigest(), "P196_resolved": False}
    write(round_dir / "publication_receipt.json", result)
    write(OUT / "publication_receipt.json", result)
    print(json.dumps(result, sort_keys=True))
    assert after == head, "Push succeeded; reconcile later main before any retry."
else:
    raise ValueError(operation)
