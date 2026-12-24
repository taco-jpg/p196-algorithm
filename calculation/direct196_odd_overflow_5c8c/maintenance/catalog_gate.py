#!/usr/bin/env python3
"""Canonical maintenance-only gate; no proof compiler, commit, or push."""
from __future__ import annotations

import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import time
import zipfile

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parents[3]
sys.path.insert(0, str(ROOT / "tools"))
from a85_source_context import checked_source
OUT = Path(os.environ["RUNNER_TEMP"]) / "direct196-maintenance"
BASE = "20e0cb35872ba24074577f4fdc81810820782273"
CATALOG_SHA256 = "02669dfe3e1571d3486da0378ea289df8373bc1c2da9bce830532d915f900eab"
TEST_SHA256 = "3b7afc50a4040a7ddba0f9f8afe1a1984c023d21922d03661b5abfecc584d90f"


def git(*args: str) -> bytes:
    return subprocess.check_output(["git", *args], cwd=ROOT)


def digest(path: Path):
    return hashlib.sha256(path.read_bytes()).hexdigest() if path.is_file() else None


def save(receipt):
    (OUT / "receipt.json").write_text(json.dumps(receipt, indent=2, sort_keys=True) + "\n")


def main():
    OUT.mkdir(parents=True, exist_ok=True)
    expected = checked_source(ROOT)
    receipt = {
        "schema": 1, "status": "STARTED",
        "source_commit": expected,
        "workflow_source_commit": os.environ["GITHUB_SHA"],
        "source_preparation_sha256": os.environ.get("P196_PREPARED_SOURCE_SHA256"),
        "checked_out_commit": git("rev-parse", "HEAD").decode().strip(),
        "source_tree": git("rev-parse", "HEAD^{tree}").decode().strip(),
        "catalog_baseline_commit": BASE,
        "workflow_run_id": os.environ["GITHUB_RUN_ID"],
        "workflow_run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "catalog_tool_sha256": digest(ROOT / "tools/research_catalog.py"),
        "active_scope_tests_sha256": digest(ROOT / "tools/test_catalog_active_scope.py"),
        "driver_sha256": digest(Path(__file__)),
        "protected_input_objects": {
            path: git("rev-parse", "HEAD:" + path).decode().strip()
            for path in ("lean", "tools", "AGENTS.md")
        },
        "invocations": [],
        "scope": "Catalog and maintenance only; no Lean acceptance or main publication.",
    }
    save(receipt)
    assert receipt["checked_out_commit"] == expected, "wrong immutable checkout"
    assert receipt["catalog_tool_sha256"] == CATALOG_SHA256, "unreviewed catalog source"
    assert receipt["active_scope_tests_sha256"] == TEST_SHA256, "unreviewed boundary fixtures"
    assert not git("status", "--porcelain=v1", "-z"), "checkout must start clean"
    subprocess.run(["git", "merge-base", "--is-ancestor", BASE, expected], cwd=ROOT, check=True)
    policy_inputs = ("tools/verify.py", "AGENTS.md", "lean/lean-toolchain",
                     "lean/lakefile.lean", "lean/lake-manifest.json")
    assert not git("diff", "--name-only", BASE, expected, "--", *policy_inputs), \
        "policy/toolchain changed; separate full proof verification is required"
    receipt["policy_paths_compared_to_baseline"] = list(policy_inputs)

    sys.path.insert(0, str(ROOT / "tools"))
    from research_catalog import OUTPUTS, OBSOLETE_OUTPUTS
    outputs = list(OUTPUTS)
    obsolete = sorted(OBSOLETE_OUTPUTS)
    assert len(outputs) == len(set(outputs)), "duplicate canonical output"
    assert all(not Path(p).is_absolute() and ".." not in Path(p).parts
               for p in outputs + obsolete)
    allowed = set(outputs) | set(obsolete)
    receipt["declared_outputs"] = outputs
    receipt["declared_output_count"] = len(outputs)
    receipt["obsolete_outputs"] = obsolete
    receipt["before"] = {p: digest(ROOT / p) for p in outputs + obsolete}
    (OUT / "catalog-source.patch").write_bytes(git(
        "diff", BASE, expected, "--",
        "tools/research_catalog.py", "tools/test_catalog_active_scope.py"))
    save(receipt)

    # Each original command is invoked at most once. Original catalog
    # limits remain 180/420/420 seconds; the workflow caps the whole job.
    deadline = int(os.environ["P196_MAINT_DEADLINE"])
    commands = [
        ("tests", ["python3", "-B", "-m", "unittest", "discover", "-s", "tools", "-p", "test_*.py"], 180),
        ("write", ["python3", "tools/research_catalog.py", "--write"], 420),
        ("check", ["python3", "tools/research_catalog.py", "--check"], 420),
        ("references", ["python3", "tools/check_references.py", "--check"], 120),
        ("checkpoints", ["python3", "tools/audit_checkpoints.py", "--check"], 120),
        ("preservation", ["python3", "tools/audit_preservation.py", "--check"], 120),
    ]
    for mode, command, cap in commands:
        remaining = int(deadline - time.time())
        item = {"phase": mode, "command": command, "log": mode + ".log",
                "status": "STARTED", "timeout_seconds": min(cap, max(1, remaining))}
        receipt["invocations"].append(item)
        save(receipt)
        started = time.monotonic()
        if remaining <= 0:
            item.update(status="NOT_RUN_BUDGET_EXHAUSTED", returncode=125)
            (OUT / item["log"]).write_text("Not invoked: fixed maintenance budget exhausted.\n")
        else:
            with (OUT / item["log"]).open("wb") as log:
                try:
                    result = subprocess.run(command, cwd=ROOT, stdout=log,
                                            stderr=subprocess.STDOUT, timeout=item["timeout_seconds"])
                    item.update(status="COMPLETED", returncode=result.returncode)
                except subprocess.TimeoutExpired:
                    item.update(status="TIMEOUT", returncode=124)
                except Exception as exc:
                    item.update(status="EXECUTION_ERROR", returncode=125, error=repr(exc))
        item["seconds"] = round(time.monotonic() - started, 3)
        item["log_sha256"] = digest(OUT / item["log"])
        save(receipt)
        print(json.dumps(item), flush=True)
        if item["returncode"]:
            tail = (OUT / item["log"]).read_text(errors="replace").splitlines()[-30:]
            print("\n".join(tail), flush=True)

    tracked = set(filter(None, git("diff", "--name-only", "-z", expected).decode().split("\0")))
    untracked = set(filter(None, git("ls-files", "--others", "--exclude-standard", "-z").decode().split("\0")))
    changed = sorted(tracked | untracked)
    receipt["unexpected_changed_paths"] = sorted(set(changed) - allowed)
    receipt["undeleted_obsolete_outputs"] = [p for p in obsolete if (ROOT / p).exists()]
    receipt["missing_outputs"] = [p for p in outputs if not (ROOT / p).is_file()]
    receipt["head_unchanged"] = git("rev-parse", "HEAD").decode().strip() == expected
    receipt["after"] = {p: digest(ROOT / p) for p in outputs + obsolete}
    receipt["changed_files"] = [
        {"path": p, "exists": (ROOT / p).exists(), "sha256": digest(ROOT / p),
         "bytes": (ROOT / p).stat().st_size if (ROOT / p).is_file() else None}
        for p in changed
    ]
    (OUT / "working-tree.patch").write_bytes(git("diff", "--binary", expected))
    (OUT / "generated.patch").write_bytes(git("diff", "--binary", expected, "--", *outputs, *obsolete))
    (OUT / "git-status.txt").write_bytes(git("status", "--short"))
    (OUT / "changed-files.json").write_text(json.dumps(receipt["changed_files"], indent=2) + "\n")
    generated = OUT / "generated-outputs.zip"
    with zipfile.ZipFile(generated, "w", compression=zipfile.ZIP_DEFLATED, compresslevel=9) as archive:
        for p in outputs:
            path = ROOT / p
            if path.is_file():
                assert not path.is_symlink(), "generated output must be a regular file"
                info = zipfile.ZipInfo(p, date_time=(1980, 1, 1, 0, 0, 0))
                info.compress_type = zipfile.ZIP_DEFLATED
                info.external_attr = 0o100644 << 16
                archive.writestr(info, path.read_bytes())
    receipt["generated_archive"] = {
        "file": generated.name, "sha256": digest(generated), "bytes": generated.stat().st_size,
        "members": [p for p in outputs if (ROOT / p).is_file()],
    }
    passed = (len(receipt["invocations"]) == len(commands)
              and all(x["returncode"] == 0 for x in receipt["invocations"])
              and not receipt["unexpected_changed_paths"]
              and not receipt["undeleted_obsolete_outputs"]
              and not receipt["missing_outputs"]
              and receipt["head_unchanged"])
    receipt["status"] = "PASS" if passed else "FAILED"
    save(receipt)
    print(json.dumps({"status": receipt["status"], "source_commit": expected,
                      "outputs": len(outputs), "changed_files": len(changed),
                      "generated_archive": receipt["generated_archive"]}), flush=True)
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
