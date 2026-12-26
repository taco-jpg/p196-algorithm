#!/usr/bin/env python3
"""Reproduce the changed-audit cold-cache regression in a disposable checkout.

This script was archived after the equivalent controls were run individually.
It uses real Lake/Lean/lean4checker commands and never moves shared outputs.
The --baseline commit must precede the verifier fix and contain the U5 roots;
--changed-base must precede its ThirdColumn addition. Run with Lean 4.19 on PATH.
"""
import argparse
import json
import os
from pathlib import Path
import shutil
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--case", type=Path, required=True)
    parser.add_argument("--baseline", required=True)
    parser.add_argument("--changed-base", required=True)
    args = parser.parse_args()
    repo, case = args.repo.resolve(), args.case.resolve()
    case.mkdir(parents=True, exist_ok=False)
    fixed_verifier = (repo / "tools/verify.py").read_bytes()
    checker = repo / "lean/.lake/lean4checker/.lake/build/bin/lean4checker"
    assert checker.is_file(), "Build the real pinned lean4checker before this test"
    subprocess.run(["cp", "-a", "--reflink=auto", str(repo / ".git"), str(case / ".git")], check=True)
    archive = case / "sources.tar"
    with archive.open("wb") as out:
        subprocess.run(["git", "-C", str(repo), "archive", args.baseline,
                        "lean", "tools/verify.py"], stdout=out, check=True)
    subprocess.run(["tar", "-xf", str(archive), "-C", str(case)], check=True)
    archive.unlink()
    (case / "lean/.lake").mkdir(exist_ok=True)
    for name in ("build", "kernel-replay-ok.json"):
        source = repo / "lean/.lake" / name
        if source.exists():
            subprocess.run(["cp", "-a", "--reflink=auto", str(source),
                            str(case / "lean/.lake" / name)], check=True)
    for path in (case / "lean/.lake/build").rglob("Mod11.*"):
        if "/P196/U5Interface/" in str(path):
            path.unlink()
    env = dict(os.environ, LEAN_NUM_THREADS="1", KERNEL_REPLAY_JOBS="1",
               LEAN4CHECKER=str(checker))

    def verify(label, changed_base):
        result = subprocess.run(["python3", "tools/verify.py", "--changed", changed_base],
                                cwd=case, env=env, capture_output=True, text=True)
        output = result.stdout + result.stderr
        (case / (label + ".log")).write_text(output)
        return result.returncode, output

    rc, output = verify("before_cold", args.changed_base)
    assert rc != 0 and "endpoint U5Interface.interface_ok not found" in output
    registry_path = case / "lean/registry.d/periodic/bulk/conditional-interface124/U5Interface.json"
    registry = json.loads(registry_path.read_text())
    project = registry["U5Interface"]
    audit = case / "cold_import.lean"
    audit.write_text("".join("import " + root + "\n" for root in project["roots"]))
    missing = subprocess.run(["lake", "env", "lean", str(audit)], cwd=case / "lean",
                             env=env, capture_output=True, text=True)
    missing_text = missing.stdout + missing.stderr
    (case / "cold_import.log").write_text(missing_text)
    assert missing.returncode != 0 and "Mod11.olean" in missing_text

    (case / "tools/verify.py").write_bytes(fixed_verifier)
    ledger_path = case / "lean/.lake/kernel-replay-ok.json"
    if ledger_path.exists():
        ledger = json.loads(ledger_path.read_text())
        ledger.pop("P196.U5Interface.Mod11", None)
        ledger_path.write_text(json.dumps(ledger, sort_keys=True))
    rc, output = verify("after_cold", args.changed_base)
    assert rc == 0 and "ALL CHECKS PASSED" in output
    assert "Built P196.U5Interface.Mod11" in output

    project["title"] += " (isolated metadata-only regression)"
    registry_path.write_text(json.dumps(registry, indent=2) + "\n")
    rc, output = verify("metadata_only", args.baseline)
    assert rc == 0 and "0 new/changed Lean file(s)" in output
    assert "ALL CHECKS PASSED" in output

    project["endpoints"].insert(0, "U5Interface.deliberatelyMissingAuditRegressionEndpoint")
    registry_path.write_text(json.dumps(registry, indent=2) + "\n")
    rc, output = verify("invalid_endpoint", args.baseline)
    assert rc != 0 and "axiom audit failed for imports" in output
    assert "unknown constant" in output.lower()
    assert "deliberatelyMissingAuditRegressionEndpoint" in output
    print(json.dumps({"result": "PASS", "case": str(case),
                      "shared_outputs_moved": False, "real_kernel_replay": True}))


if __name__ == "__main__":
    main()
