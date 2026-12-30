#!/usr/bin/env python3
"""Exact, acyclic activation binding for an ordinary temporary CI ref."""
import argparse
import base64
import os
from pathlib import Path
import re
import stat
import subprocess
import urllib.request
from native_common import require, identity, unique_json, atomic_json, safe_member

REPOSITORY = "taco-jpg/p196-algorithm"
TEMP_REF = "refs/heads/research/direct196-terminal-three-5c8c"
PACKET = "research/checkpoints/direct196-5c8c/terminal-three-ci"
WORKFLOW = ".github/workflows/p196-terminal-three.yml"
HEX40 = re.compile(r"[0-9a-f]{40}")
EXPECTED_BASE = "b77b2393a5e7f2bac85af81eaa2f2c3232e19ad3"
ARCHIVE_PARENT = "eadf4c258aa93e8424d0f3a04b1db9ff8dbdf152"
ARCHIVE_PARENT_TREE = "ff779f5456165a24f2607b7c99fc6ed2ab6389f4"
ORIGINAL_POLICY_BASE = "7feadee7413e13b89e1b0fdcb0c8e2247c650328"

MAINTENANCE_INPUT_PATHS = frozenset({
    "docs/REFERENCE_DISPOSITIONS.json",
    "docs/audit/frozen_lean_inputs.json",
    "docs/audit/frozen_lean_inputs.original_inventory.json",
    "tools/audit_b3410_transport_metadata.py",
    "tools/audit_checkpoints.py",
    "tools/audit_closed_provider_archives.py",
    "tools/audit_external_runtime_manifest.py",
    "tools/audit_native494839_control_manifests.py",
    "tools/audit_retained_nonjson_text.py",
    "tools/audit_root797_public_exports.py",
    "tools/catalog_archived_lean.py",
    "tools/catalog_frozen_lean.py",
    "tools/native494839_control_bindings.json",
    "tools/test_audit_b3410_transport_metadata.py",
    "tools/test_audit_closed_provider_archives.py",
    "tools/test_audit_external_runtime_manifest.py",
    "tools/test_audit_native494839_control_manifests.py",
    "tools/test_audit_retained_nonjson_text.py",
    "tools/test_audit_root797_public_exports.py",
    "tools/test_catalog_frozen_lean.py",
})

def git(root, *args):
    return subprocess.run(["git", "-C", str(root), *args], check=True,
                          stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                          timeout=90).stdout

def tree_rows(root, ref, names):
    if not names:
        return {}
    out = {}
    raw = git(root, "ls-tree", "-r", "-z", ref, "--", *sorted(names))
    for field in raw.split(b"\0"):
        if not field:
            continue
        header, name = field.split(b"\t", 1)
        mode, kind, blob = header.decode("ascii").split()
        path = name.decode("utf-8")
        require(path not in out and kind == "blob", "Non-unique or non-blob tree entry")
        out[path] = {"mode": mode, "git_blob": blob}
    return out

def read_exact_tree_file(root, path, expected):
    safe_member(path)
    rows = tree_rows(root, "HEAD", [path])
    require(rows.get(path) == {"mode": expected["mode"], "git_blob": expected["git_blob"]},
            "Reviewed Git mode or blob identity differs: " + path)
    raw = git(root, "cat-file", "blob", expected["git_blob"])
    got = identity(raw)
    require(all(got[key] == expected[key] for key in ("bytes", "sha256", "git_blob")),
            "Reviewed whole Git blob differs: " + path)
    disk = root / path
    if disk.exists() or disk.is_symlink():
        info = disk.lstat()
        require(stat.S_ISREG(info.st_mode), "Nonregular reviewed worktree file: " + path)
        require(disk.read_bytes() == raw, "Worktree raw bytes differ from reviewed blob: " + path)
        mode = "100755" if info.st_mode & 0o111 else "100644"
        require(mode == expected["mode"], "Worktree executable mode differs: " + path)
    return raw

def obtain_manifest(blob):
    require(HEX40.fullmatch(blob), "Invalid detached manifest pointer")
    request = urllib.request.Request(
        "https://api.github.com/repos/" + REPOSITORY + "/git/blobs/" + blob,
        headers={"Accept": "application/vnd.github+json", "User-Agent": "p196-terminal-ci"})
    token = os.environ.get("TERMINAL_ACTIONS_TOKEN")
    if token:
        request.add_header("Authorization", "Bearer " + token)
    with urllib.request.urlopen(request, timeout=60) as response:
        wire = response.read(2 * 1024**2 + 1)
    require(len(wire) <= 2 * 1024**2, "Detached manifest response exceeds bound")
    value = unique_json(wire)
    require(value["sha"] == blob and value["encoding"] == "base64",
            "Unexpected detached manifest transport")
    raw = base64.b64decode("".join(value["content"].split()), validate=True)
    require(identity(raw)["git_blob"] == blob and len(raw) <= 512 * 1024,
            "Detached manifest identity differs")
    return raw

def load_activation(root, evidence):
    root, evidence = Path(root).resolve(), Path(evidence).resolve()
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository")
    require(os.environ.get("GITHUB_REF") == TEMP_REF, "Wrong temporary execution ref")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push", "Only a normal push is authorized")
    require(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Reruns are not authorized")
    sha = os.environ.get("GITHUB_SHA", "")
    require(HEX40.fullmatch(sha), "Invalid candidate commit")
    require(git(root, "rev-parse", "HEAD").decode().strip() == sha, "Checkout commit differs")
    commit = git(root, "cat-file", "-p", sha)
    header, message = commit.split(b"\n\n", 1)
    parents = [x[7:].decode("ascii") for x in header.splitlines() if x.startswith(b"parent ")]
    pointers = re.findall(rb"(?m)^Terminal-CI-Manifest: ([0-9a-f]{40})$", message)
    require(len(pointers) == 1, "One exact detached activation pointer is required")
    blob = pointers[0].decode("ascii")
    saved = evidence / "ACTIVATION.detached.json"
    if saved.exists():
        raw = saved.read_bytes()
        require(identity(raw)["git_blob"] == blob, "Saved activation differs")
    else:
        raw = obtain_manifest(blob)
        evidence.mkdir(parents=True, exist_ok=True)
        saved.write_bytes(raw)
    activation = unique_json(raw)
    require(activation["schema"] == "p196.terminal.temporary-ci.activation.v1",
            "Wrong activation schema")
    require(activation["repository"] == REPOSITORY and activation["ref"] == TEMP_REF,
            "Activation repository or ref differs")
    require(activation["mode"] == "maintenance_only"
            and activation.get("diagnostic_only") is True,
            "This reviewed successor authorizes diagnostic maintenance only")
    require(activation["parents"] == parents == [EXPECTED_BASE, ARCHIVE_PARENT],
            "Exact ordered current-base and historical-source parents differ")
    require(activation["base_commit"] == activation["event_before"] == EXPECTED_BASE,
            "The normal forward lease must remain on the exact first parent")
    require(activation["packet"] == PACKET and activation["workflow"] == WORKFLOW,
            "Activation paths differ")
    require(activation["unknown_prior_runs_untouched"] == ["6697", "30107", "8810"],
            "Historical interruption scope differs")
    event = unique_json(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    require(event["after"] == sha and event["before"] == activation["event_before"]
            and not event.get("deleted") and not event.get("forced"),
            "Push does not match reviewed forward activation")
    review = activation.get("independent_control_review")
    if activation["mode"] == "native" or activation.get("diagnostic_only") is True:
        require(isinstance(review, dict) and review.get("status") == "PASS"
                and HEX40.fullmatch(review.get("map", "")),
                "This diagnostic activation requires the genuine independent control review")
    for ref in (activation["base_commit"], *parents):
        if subprocess.run(["git", "-C", str(root), "cat-file", "-e", ref + "^{commit}"],
                          stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode:
            origin = git(root, "remote", "get-url", "origin").decode().strip()
            require(origin.rstrip("/") in ("https://github.com/" + REPOSITORY,
                                            "https://github.com/" + REPOSITORY + ".git"),
                    "Unexpected public origin")
            git(root, "fetch", "--no-tags", "--depth=1", "origin", ref)
    require(git(root, "rev-parse", ARCHIVE_PARENT + "^{tree}").decode().strip()
            == ARCHIVE_PARENT_TREE, "Exact historical source-parent tree differs")
    require(git(root, "rev-parse", EXPECTED_BASE + "^").decode().strip()
            == ORIGINAL_POLICY_BASE, "Original policy-base lineage differs")
    files = activation["reviewed_files"]
    require(isinstance(files, dict) and 35 <= len(files) <= 256,
            "Unexpected reviewed input count")
    require(WORKFLOW in files and PACKET + "/guard.py" in files
            and PACKET + "/native_common.py" in files, "Missing controller identities")
    for path, pin in sorted(files.items()):
        require(path == WORKFLOW or path.startswith(PACKET + "/"),
                "Unexpected execution payload path")
        require(pin["mode"] == "100644", "Execution payload mode must be100644")
        require(not path.endswith(".lean"), "Archive Lean bytes must have .lean.txt suffix")
        read_exact_tree_file(root, path, pin)
    require(set(activation["unchanged_policy_files"]) == set([".github/workflows/verify.yml","AGENTS.md","tools/audit_preservation.py","tools/check_documentation_language.py","tools/check_references.py","tools/lean_source.py","tools/prepare_git_evidence_refs.py","tools/research_catalog.py","tools/verify.py"]),
            "The nine unchanged original policy paths must remain exact")
    for path, pin in sorted(activation["unchanged_policy_files"].items()):
        require(tree_rows(root, activation["base_commit"], [path]).get(path) ==
                {"mode": pin["mode"], "git_blob": pin["git_blob"]},
                "Policy pin is not from the exact base")
        read_exact_tree_file(root, path, pin)
    maintenance_files = activation.get("reviewed_maintenance_files")
    repaired_policy_path = "tools/audit_checkpoints.py"
    expected_original_policy = {"mode":"100644","bytes":227720,"sha256":"eb3023bc2acac9068054f016b0cd9963dcaf86c942e017a0b10d053ba6ec031e","git_blob":"0a63d61147b036cd45114cb4a88f05101e750d63"}
    policy_changes = activation.get("reviewed_policy_changes")
    require(isinstance(policy_changes, dict)
            and set(policy_changes) == {repaired_policy_path},
            "Exact one reviewed policy replacement is required")
    require(repaired_policy_path not in activation["unchanged_policy_files"],
            "Edited checkpoint auditor cannot remain an unchanged policy")
    replacement = policy_changes[repaired_policy_path]
    expected_current_policy = {"mode":"100644","bytes":229020,"sha256":"0a46133912cb62c69dc439267b58cba7ae2fda4a32f8be1c9b27ef9da6240eb8","git_blob":"7369703abba747d41bd4f098297948c4630bbe83"}
    require(isinstance(replacement, dict)
            and set(replacement) == {"original", "original_base_commit", "current_base", "selected"}
            and replacement["original"] == expected_original_policy
            and replacement["original_base_commit"] == ORIGINAL_POLICY_BASE
            and replacement["current_base"] == replacement["selected"] == expected_current_policy,
            "Original or already-reviewed checkpoint auditor lineage differs")
    require(tree_rows(root, ORIGINAL_POLICY_BASE, [repaired_policy_path]).get(repaired_policy_path)
            == {"mode": expected_original_policy["mode"],
                "git_blob": expected_original_policy["git_blob"]},
            "Original auditor is not from its exact preserved original base")
    require(tree_rows(root, EXPECTED_BASE, [repaired_policy_path]).get(repaired_policy_path)
            == {"mode": expected_current_policy["mode"],
                "git_blob": expected_current_policy["git_blob"]},
            "Current-base auditor differs from the already-reviewed selected bytes")
    original_auditor = git(root, "cat-file", "blob", expected_original_policy["git_blob"])
    require(identity(original_auditor) == {key: expected_original_policy[key]
                                          for key in ("bytes", "sha256", "git_blob")},
            "Original checkpoint auditor whole bytes differ")
    require(isinstance(maintenance_files, dict)
            and maintenance_files.get(repaired_policy_path) == replacement["selected"],
            "Selected policy replacement is not the exact reviewed maintenance input")
    require(isinstance(maintenance_files, dict)
            and set(maintenance_files) == MAINTENANCE_INPUT_PATHS,
            "Exact reviewed frozen-input maintenance file set differs")
    for path, pin in sorted(maintenance_files.items()):
        require(pin["mode"] == "100644", "Maintenance input mode differs")
        read_exact_tree_file(root, path, pin)
    delta = activation["delta"]
    require(isinstance(delta, list) and len(delta) <= 512, "Invalid bounded activation delta")
    expected_names = [row["path"] for row in delta]
    require(len(expected_names) == len(set(expected_names)), "Repeated delta path")
    actual_names = [x.decode("utf-8") for x in git(
        root, "diff", "--name-only", "--no-renames", "-z",
        activation["base_commit"], "HEAD", "--").split(b"\0") if x]
    require(sorted(actual_names) == sorted(expected_names), "Entire candidate delta differs")
    old = tree_rows(root, activation["base_commit"], expected_names)
    new = tree_rows(root, "HEAD", expected_names)
    allowed_generated = set(activation["reviewed_generated_outputs"])
    for row in delta:
        path = row["path"]
        safe_member(path)
        require(path in files or path in allowed_generated or path in maintenance_files,
                "Unreviewed changed path")
        require(old.get(path) == row["old"] and new.get(path) == row["new"],
                "Exact delta mode/blob differs: " + path)
        if path in allowed_generated and row["new"] is not None:
            read_exact_tree_file(root, path, activation["reviewed_generated_outputs"][path])
    require(not git(root, "diff", "--name-only", "-z", "HEAD", "--"),
            "Unexpected tracked worktree mutation before stage")
    require(not git(root, "ls-files", "--others", "--exclude-standard", "-z"),
            "Unexpected untracked worktree file before stage")
    receipt = {"schema": "p196.terminal.activation-binding.v1", "status": "PASS",
               "commit": sha, "tree": git(root, "rev-parse", "HEAD^{tree}").decode().strip(),
               "manifest": identity(raw), "parents": parents,
               "base_commit": activation["base_commit"], "mode": activation["mode"],
               "reviewed_file_count": len(files),
               "reviewed_maintenance_file_count": len(maintenance_files),
               "reviewed_policy_change_count": len(policy_changes),
               "delta_count": len(delta),
               "workflow_raw_bytes_checked": True, "git_modes_and_blobs_checked": True,
               "run_id": os.environ["GITHUB_RUN_ID"], "run_attempt": 1,
               "native_invocations_by_guard": 0, "ref_mutations": 0}
    atomic_json(evidence / "ACTIVATION_BINDING.json", receipt)
    return activation, receipt

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--checkout", required=True)
    parser.add_argument("--evidence", required=True)
    args = parser.parse_args()
    _, receipt = load_activation(args.checkout, args.evidence)
    print("TERMINAL_ACTIVATION_BINDING", receipt["manifest"]["git_blob"],
          receipt["mode"], receipt["reviewed_file_count"], flush=True)

if __name__ == "__main__":
    main()
