#!/usr/bin/env python3
"""Validate the preserved PR502/503 union on its isolated CI branch."""
import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import time
import zipfile

ROOT = Path(__file__).resolve().parents[3]
os.chdir(ROOT)
BASE = "9efee64bcc5b7ff22183df860cf2d1847d2c70f4"
BRANCH = "ci/pr502-pr503-publication-20261225-268"
WORKFLOW = ".github/workflows/pr502-pr503-publication-268.yml"
HERE = Path("reports/research/PR502503PublicationRepair20261225")
OUT = Path(os.environ["RUNNER_TEMP"]) / "pr502-pr503-publication"
OUT.mkdir(parents=True, exist_ok=True)
RECORDS = []
SOURCE = "lean/P196/UniformCapGluing/RightWidthThree.lean"
REGISTRY = "lean/registry.d/UniformCapRightWidthThree.json"
NOTE = "results/UniformCapRightWidthThree.md"
MANIFEST = Path("reports/research/AAECRightMinimumWidthFour/manifest.json")
PINS = {
    SOURCE: "5efed40cb140ce6c403d9bdff9e4b2d64015703623151a23f842a2cef6ed5d90",
    REGISTRY: "9baf75eddd6f0267820349c280d54653fd50be803b9b4aa3d336f4155f5ff3ae",
    NOTE: "984201fd90e448b3f3aee38dbacf58c23523e20bcad54ffeab6053854c8dbfbe",
}
ENDPOINTS = {
    "N76RightWidthThree.right228_root_width_ne_three",
    "N76RightWidthThree.right228_phase_width_ne_three",
    "N76RightWidthThree.right228_root_width_ge_four",
    "N76RightWidthThree.right228_phase_width_ge_four",
}

def git(*args):
    return subprocess.check_output(["git", *args], text=True).strip()

def write_json(path, obj):
    Path(path).write_text(json.dumps(obj, indent=2, sort_keys=True) + "\n", encoding="utf-8")

def identity(path):
    data = Path(path).read_bytes()
    return {"bytes": len(data), "sha256": hashlib.sha256(data).hexdigest()}

def run(label, argv, timeout=1500):
    print(f"=== {label}: {' '.join(argv)}", flush=True)
    started = time.monotonic()
    log = OUT / (label + ".log")
    with log.open("wb") as stream:
        try:
            code = subprocess.run(argv, stdout=stream, stderr=subprocess.STDOUT, timeout=timeout).returncode
        except subprocess.TimeoutExpired:
            code = 124
    RECORDS.append({"label": label, "command": argv, "returncode": code,
                    "wall_seconds": round(time.monotonic() - started, 6),
                    "log": log.name, **identity(log)})
    write_json(OUT / "gate_records.json", RECORDS)
    print(log.read_text(encoding="utf-8", errors="replace")[-16000:], flush=True)
    if code:
        raise SystemExit(f"{label} failed with {code}; no publication commit or main update")

def check_protected():
    changed = set(filter(None, git("diff", "--name-only", BASE, "--",
        "lean", "tools", ".github", "AGENTS.md", "research").splitlines()))
    if changed != {SOURCE, REGISTRY}:
        raise SystemExit(f"Unexpected protected-path delta: {sorted(changed)}")
    for name, digest in PINS.items():
        if identity(name)["sha256"] != digest:
            raise SystemExit(f"Accepted identity mismatch: {name}")

def metadata(round_name):
    run(round_name + "-catalog-check", ["python3", "-B", "tools/research_catalog.py", "--check"])
    run(round_name + "-references", ["python3", "-B", "tools/check_references.py", "--check"])
    run(round_name + "-checkpoints", ["python3", "-B", "tools/audit_checkpoints.py", "--check"])
    run(round_name + "-preservation", ["python3", "-B", "tools/audit_preservation.py", "--check"])
    run(round_name + "-language", ["python3", "-B", "tools/check_documentation_language.py", "--check"])

def main():
    if os.environ.get("GITHUB_REF_NAME") != BRANCH:
        raise SystemExit("This one-shot driver is limited to its isolated CI branch")
    start = git("rev-parse", "HEAD")
    if git("ls-remote", "origin", "refs/heads/main").split()[0] != BASE:
        raise SystemExit("Main advanced; rebase and re-review the input before running")
    run("fetch-base", ["git", "fetch", "--no-tags", "--filter=blob:none", "--depth=1", "origin", BASE])
    # Retain the temporary workflow in ancestry but omit it from the final main tree.
    run("remove-one-shot-workflow", ["git", "rm", "--", WORKFLOW])
    check_protected()
    old = json.loads(Path("reports/research/AAECForwardCover125Publication/manifest.json").read_text())
    if len(old["files"]) != 139:
        raise SystemExit("Unexpected PR502 inventory size")
    archives = 0
    for name, expected in old["files"].items():
        got = identity(name)
        if any(got[key] != expected[key] for key in ("bytes", "sha256")):
            raise SystemExit(f"PR502 retained identity mismatch: {name}")
        if name.endswith(".zip"):
            with zipfile.ZipFile(name) as archive:
                if archive.testzip() is not None:
                    raise SystemExit(f"PR502 archive CRC failure: {name}")
            archives += 1
    if archives != 7:
        raise SystemExit("Unexpected PR502 archive count")
    current = json.loads(MANIFEST.read_text())
    current["files"] = {current[key]["path"]: identity(current[key]["path"])
                        for key in ("source", "registry", "note", "actual_review", "native_handoff")}
    write_json(MANIFEST, current)
    commits = {
        "4d4dd7f7a6b7310187c28fd19a79ecd81b584b27",
        "ac6c154bdc8d5c9a4dafc08ffba9e34579f28476",
        "39e7ef50f24e0034472ea72c41fae81991c9eba7",
        "3f9c7b11fd03445bef34094afc33fdd6512778e1",
        "8f7276c5772cedfd5fdc7e7c0b9b9198bd08eaa7",
        "9ff57c54751da220f1d2b1bac9e7774ccca7d0e6",
        "c479ac69d22ef7313c70b64769ce94ab1021c59f",
        "e879d8e8ca113534f8f0ad56649d1719d42c3b74",
        "ea713112f7766907e748751b1c599da42edd0c15",
        "f53d96cfc8711d27bf2c3088667bcd0af26a66ed",
    }
    for path in Path(".").rglob("source_manifest.json"):
        item = json.loads(path.read_text())
        commit = item.get("verified_source_commit") or item.get("source_commit")
        if commit is None:
            continue
        if not isinstance(commit, str) or not re.fullmatch("[0-9a-f]{40}", commit):
            raise SystemExit(f"Invalid historical source commit: {path}")
        commits.add(commit)
    for commit in sorted(commits):
        run("fetch-" + commit[:12], ["git", "fetch", "--no-tags", "--filter=blob:none", "--depth=1", "origin", commit])
    run("tooling-tests", ["python3", "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"])
    run("u44-tests", ["python3", "-B", "calculation/new_structures/U44/test_alert_check.py"])
    run("initial-catalog-write", ["python3", "-B", "tools/research_catalog.py", "--write"])
    metadata("initial")
    report_path = OUT / "verification.json"
    run("canonical-verification", ["python3", "-B", "tools/verify.py", "--changed", BASE,
                                  "--report-json", str(report_path)], timeout=3600)
    report = json.loads(report_path.read_text())
    if (report.get("status") != "passed" or report.get("mode") != "changed"
            or report.get("base") != BASE or report.get("full_check_reasons")
            or report.get("requested_build_modules") != ["P196.UniformCapGluing.RightWidthThree"]
            or report.get("requested_audit_projects") != ["UniformCapRightWidthThree"]
            or report.get("allowed_axioms") != ["Classical.choice", "Quot.sound", "propext"]
            or report.get("phases", {}).get("axioms", {}).get("endpoint_entries_checked") != 4):
        raise SystemExit("Canonical report does not match the reviewed one-module/four-endpoint scope")
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        if report["phases"][phase]["status"] != "passed":
            raise SystemExit(f"Canonical phase failed: {phase}")
    observed = report["endpoint_audits"]["UniformCapRightWidthThree"]
    if set(observed["requested"]) != ENDPOINTS or set(observed["observed_axioms"]) != ENDPOINTS:
        raise SystemExit("Endpoint inventory mismatch")
    shutil.copyfile(report_path, HERE / "verification.json")
    run_url = f"https://github.com/{os.environ['GITHUB_REPOSITORY']}/actions/runs/{os.environ['GITHUB_RUN_ID']}"
    receipt = {
        "schema": "p196.pr502-pr503.publication-repair.v1",
        "status": "PUBLICATION_INPUT_GATES_PASSED",
        "P196_decided": False, "base_commit": BASE, "input_commit": start,
        "preserved_pr_heads": ["dac0e5ab525ef5fb6c6c280dc3bf216b74f1768a",
                               "b15a0f71aaad702cd07087cd86f7db06f558e496"],
        "run_url": run_url, "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "pr502_checked_payloads": 139, "pr502_crc_checked_archives": 7,
        "accepted_source_and_registry_unchanged": True,
        "core_verifier_and_policy_unchanged": True, "new_mathematical_credit": 0,
        "canonical_report": {"path": str(HERE / "verification.json"), **identity(report_path)},
        "observed_gates": list(RECORDS),
        "history": {
            "original_pr502_gate02": "Failed: catalog process received SIGKILL -9; cause unconfirmed.",
            "local_repair": "635 tooling tests and language check passed. Catalog received SIGKILL -9; executor then disconnected. No new local Lean run was observed.",
            "pr503_original_native_session": 27575,
            "pr503_original_archive_sha256": "fe048f5be70d9f1520986012b3585e6524d8991f6c669cdfb25b5303600d69e4",
        },
        "final_gate_evidence": "The workflow artifact final_validation.json binds the final checked tree. The CI branch advances only after every final metadata gate succeeds; main is never updated by this driver.",
    }
    write_json(HERE / "receipt.json", receipt)
    historical_tail = (
        "This publication preserves the exact accepted source and registry bytes.\n"
        "The native environment subsequently went offline. Repository catalog,\n"
        "reference, checkpoint and preservation gates for this publication have\n"
        "not yet completed, so this change remains a draft pending those gates.\n"
        "No new proof invocation or additional mathematical result is attributed\n"
        "to creating this publication.\n")
    note_text = Path(NOTE).read_text(encoding="utf-8")
    if note_text.count(historical_tail) != 1:
        raise SystemExit("Historical note tail changed; review before finalizing")
    current["publication_repair"]["historical_english_note"] = dict(current["note"])
    note_text = note_text.replace(historical_tail, (
        "This publication preserves the exact accepted source and registry bytes.\n"
        "The original draft's offline metadata gate is retained in Git history.\n"
        f"Fresh publication gates ran in [GitHub Actions]({run_url}).\n"
        "The [publication receipt](../reports/research/PR502503PublicationRepair20261225/receipt.json)\n"
        "and [canonical verification report](../reports/research/PR502503PublicationRepair20261225/verification.json)\n"
        "record the current checks. The final candidate is committed only after\n"
        "catalog, reference, checkpoint, preservation and language checks pass\n"
        "again on the final generated tree; its exact tree is bound in the run artifact.\n"
        "The fresh publication gate adds no mathematical credit to the accepted proof.\n"))
    Path(NOTE).write_text(note_text, encoding="utf-8")
    current["note"].update(identity(NOTE))
    current["note"]["git_blob"] = git("hash-object", NOTE)
    current["files"][NOTE] = identity(NOTE)
    PINS[NOTE] = identity(NOTE)["sha256"]
    current["publication_repair"]["historical_status"] = current["status"]
    current["status"] = "ACCEPTED_PROOF_WITH_CURRENT_PUBLICATION_GATES"
    current["publication_repair"].update({
        "publication_gate_status": "PUBLICATION_INPUT_GATES_PASSED",
        "canonical_report": str(HERE / "verification.json"),
        "publication_receipt": str(HERE / "receipt.json"),
        "workflow_run": run_url,
    })
    write_json(MANIFEST, current)
    (HERE / "README.md").write_text(
        "# PR502 and PR503 publication repair\n\n"
        "This combines both original publication histories on the recorded current-main baseline. "
        "The accepted RightWidthThree source and registry, historical proof evidence, "
        "all 139 forward-cover payloads and all seven original ZIPs retain their exact bytes.\n\n"
        "The frozen forward-cover README has a line-preserving English companion and an exact hash exception. "
        "The maintained result note uses English throughout; its prior Git identity remains recorded. "
        "The right-width manifest now hashes all five payloads. Core proof and branch-retirement policies are unchanged.\n\n"
        "The original forward-cover helper remains historical and pinned to its old baseline; it is not rerun. "
        "The new driver uses the current canonical tools and stages generated files from research_catalog.OUTPUTS. "
        "Its source stays here for reproduction; its temporary workflow remains in Git ancestry and is absent from the final tree.\n\n"
        "The [receipt](receipt.json) records observed initial gates, and the [canonical verification report](verification.json) "
        "records the one-module, four-endpoint changed-scope gate. The workflow artifact final_validation.json binds "
        "the final generated tree after the receipt was added. A publication commit is created only if that final recheck passes.\n\n"
        f"Runner evidence: [GitHub Actions run]({run_url}). "
        "The driver pushes only its isolated branch. Integration requires a fresh expected-main-head check and a nonforce fast-forward.\n\n"
        "This work adds no mathematical credit. P196 remains undecided; actual 196 entry and complete cap exclusion remain separate.\n",
        encoding="utf-8")
    spec = importlib.util.spec_from_file_location("research_catalog", ROOT / "tools/research_catalog.py")
    catalog = importlib.util.module_from_spec(spec)
    sys.path.insert(0, str(ROOT / "tools"))
    spec.loader.exec_module(catalog)
    run("final-catalog-write", ["python3", "-B", "tools/research_catalog.py", "--write"])
    run("stage-explicit-repairs", ["git", "add", "--", str(HERE), str(MANIFEST),
        "docs/audit/documentation_language_exceptions.json",
        "reports/research/AAECForwardCover125Publication/README.en.md", NOTE, *catalog.OUTPUTS])
    metadata("final")
    check_protected()
    if not git("status", "--porcelain", "--untracked-files=all"):
        raise SystemExit("Expected publication repairs are missing")
    if git("diff", "--name-only") or git("ls-files", "--others", "--exclude-standard"):
        raise SystemExit("Final checked worktree has unstaged or untracked files")
    tree = git("write-tree")
    write_json(OUT / "final_validation.json", {
        "status": "PASSED", "base_commit": BASE, "input_commit": start, "validated_tree": tree,
        "run_url": run_url, "records": RECORDS,
        "checked_at_utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
    })
    if git("ls-remote", "origin", "refs/heads/" + BRANCH).split()[0] != start:
        raise SystemExit("Isolated branch advanced; refusing to overwrite it")
    if git("ls-remote", "origin", "refs/heads/main").split()[0] != BASE:
        raise SystemExit("Main advanced during validation; preserve evidence and re-review")
    git("config", "user.name", "github-actions[bot]")
    git("config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    run("commit-validated-publication", ["git", "commit", "-m",
        "Validate and repair preserved PR502 and PR503 publication"])
    if git("rev-parse", "HEAD^{tree}") != tree:
        raise SystemExit("Commit tree differs from the final checked tree")
    final_commit = git("rev-parse", "HEAD")
    run("push-isolated-candidate", ["git", "push", "origin", "HEAD:refs/heads/" + BRANCH])
    write_json(OUT / "candidate.json", {"commit": final_commit, "tree": tree,
                                       "base_commit": BASE, "branch": BRANCH, "run_url": run_url})
    print(f"VALIDATED_CANDIDATE {final_commit} TREE {tree}; main unchanged", flush=True)

if __name__ == "__main__":
    main()
