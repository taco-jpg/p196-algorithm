#!/usr/bin/env python3
"""Preserve every actual support-module result on the sole isolated branch."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

sys.dont_write_bytecode = True

BRANCH = "research/serotine91-outer-one-support-verify-20261224"
ROOT = "research/checkpoints/serotine91-outer-one-support-verification-20261224"
REPORT = "reports/research/Serotine91OuterOneSupport"
PASS = "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS"
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()

def git(repo, *args):
    return subprocess.run(["git", *args], cwd=repo, check=True,
                          stdout=subprocess.PIPE, text=True).stdout.strip()

def copy(source, target):
    if source.is_file():
        require(not source.is_symlink(), "Evidence symbolic link rejected")
        target.parent.mkdir(parents=True, exist_ok=True)
        require(not target.exists(), "Never overwrite an earlier evidence file")
        shutil.copyfile(source, target)
        require(source.read_bytes() == target.read_bytes(), "Evidence copy mismatch")

def copy_tree(source, target):
    if source.is_dir():
        require(not source.is_symlink(), "Evidence directory symbolic link rejected")
        for path in sorted(source.rglob("*")):
            require(not path.is_symlink(), "Evidence member symbolic link rejected")
            if path.is_file():
                copy(path, target / path.relative_to(source))

def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--runner-temp", type=Path, required=True)
    args = parser.parse_args()
    repo, temp = args.repo.resolve(), args.runner_temp.resolve()
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("GITHUB_REF_NAME") == BRANCH, "Only the assigned isolated branch may publish")
    run, attempt, source = (os.environ[k] for k in ["GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA"])
    require(run.isdecimal() and attempt.isdecimal() and re.fullmatch("[0-9a-f]{40}", source),
            "Actual run/source identity required")
    require(git(repo, "rev-parse", "HEAD") == source, "Source checkout moved before publication")
    require(not git(repo, "status", "--porcelain"), "Publication requires a clean source checkout")
    target = repo / REPORT / (run + "_" + attempt)
    require(not target.exists(), "Run receipt already exists")
    target.mkdir(parents=True)
    directory = repo / ROOT
    spec = json.loads((directory / "input.json").read_text())
    manifest = json.loads((directory / "payload_manifest.json").read_text())
    for name in sorted(set(manifest["files"]) | {"payload_manifest.json", "README.md", "controller_delta.json"}):
        copy(directory / name, target / "frozen-input" / name)
    prep = temp / "r91-support-prepare"
    actual = temp / "r91-support-run"
    copy(prep / "preparation.json", target / "preparation.json")
    copy(prep / "packet/control.json", target / "prepared-control.json")
    copy_tree(prep / "packet/provenance", target / "original-import-provenance")
    copy(temp / "r91-support-preflight/result.json", target / "preflight-result.json")
    copy(temp / "r91-support-runtime-receipt.json", target / "runtime-receipt.json")
    for name in ["result.json", "progress.json", "control.json"]:
        copy(actual / name, target / name)
    copy_tree(actual / "modules", target / "modules")
    for row in spec["modules"]:
        rel = Path(row["module"].replace(".", "/"))
        for suffix in [".lean", ".olean"]:
            copy(actual / "work" / rel.with_suffix(suffix), target / "new-targets" / rel.with_suffix(suffix))
    controller = load("r91_support_publication_control", directory / "run_support.py")
    helper = load("r91_support_publication_stage_helper", directory / "successor_gate.py")
    accepted = []
    statuses = []
    blocked = False
    for index, row in enumerate(spec["modules"]):
        name = row["module"]
        mdir = actual / "modules" / ("%02d-" % index + name.split(".")[-1])
        result_path = mdir / "result.json"
        result = json.loads(result_path.read_text()) if result_path.is_file() else {}
        status = result.get("status", "NOT_COMPLETED")
        statuses.append({"module": name, "status": status})
        if status != PASS:
            blocked = True
            continue
        require(not blocked, "A later accepted module bypasses an incomplete earlier module")
        if index == 0:
            prepared_control = json.loads((prep / "packet/control.json").read_text())
            require(prepared_control["scalar_acceptance"] == spec["scalar_acceptance"]
                    and prepared_control["scalar_reuse"] == spec["scalar_reuse"],
                    "Current Scalar reuse descriptors differ")
            old_records = controller.validate_scalar_reuse(prep / "packet", prepared_control, helper)
            old_result = controller.validate_scalar_acceptance(prep / "packet", prepared_control, helper, old_records)
            require(result == old_result, "Complete accepted Scalar result was rewritten")
            history = prep / "packet/provenance/scalar-accepted"
            copies = {"result.json": "result.json", "audit.lean": "ImportedAudit.lean",
                      "module-control.json": "evidence/control.json",
                      "dependency-reuse.json": "evidence/dependency-reuse.json"}
            for stage in ["compile", "replay", "audit"]:
                for suffix in [".json", ".log"]:
                    copies[stage + suffix] = "evidence/" + stage + suffix
            for old_name, new_name in copies.items():
                require((mdir / new_name).read_bytes() == (history / old_name).read_bytes(),
                        "Copied complete Scalar evidence differs: " + old_name)
            reuse_receipt = json.loads((mdir / "reuse.json").read_text())
            require(reuse_receipt == controller.complete_scalar_reuse_receipt(prepared_control, source, run),
                    "Current zero-native Scalar reuse receipt differs")
            rel = Path(name.replace(".", "/"))
            lean, obj = actual / "work" / rel.with_suffix(".lean"), actual / "work" / rel.with_suffix(".olean")
            require(sha(lean) == result["source_sha256"] == row["source"]["sha256"]
                    and sha(obj) == result["object_sha256"], "Reused accepted Scalar source/object differs")
            accepted.append({
                "module": name, "source_sha256": result["source_sha256"],
                "object_sha256": result["object_sha256"], "result_sha256": sha(result_path),
                "result_path": str(result_path.relative_to(actual)), "endpoints": row["endpoints"],
                "explicit_type_examples": row["type_examples"],
                "new_native_processes": 0, "reused_stage_count": 3, "complete_module_reused": True,
                "result_origin": spec["scalar_acceptance"]["files"]["result.json"],
                "stage_origins": result["stage_origins"],
            })
            continue
        require(result["source_commit"] == source and str(result["workflow_run"]) == run,
                "Module result belongs to a different source/run")
        require(result["module"] == name and result["endpoints"] == row["endpoints"],
                "Module or endpoint scope differs")
        require(result["source_sha256"] == row["source"]["sha256"], "Frozen mathematical source differs")
        require(result["explicit_type_examples"] == row["type_examples"],
                "Explicit imported statement audit differs")
        require(result["native_processes"] == 3
                and result["reused_stage_count"] == 0
                and result["dependency_compilations"] == result["dependency_replays"] == 0,
                "Unexpected new/reused proof stage counts")
        require(len(result["records"]) == 3, "Three logical proof stages required")
        prepared_control = json.loads((prep / "packet/control.json").read_text())
        require(sha(prep / "packet/control.json") == result["control_sha256"],
                "Prepared control binding differs")

        rel = Path(name.replace(".", "/"))
        lean = actual / "work" / rel.with_suffix(".lean")
        obj = lean.with_suffix(".olean")
        audit = mdir / "ImportedAudit.lean"
        require(sha(lean) == result["source_sha256"] and sha(obj) == result["object_sha256"],
                "Actual final source/object differs")
        require(audit.read_text() == controller.expected_audit({
            "module": name, "endpoints": row["endpoints"], "type_examples": row["type_examples"]}),
            "Actual explicit imported type/axiom audit source differs")
        require(sha(audit) == result["audit_sha256"], "Actual audit hash differs")
        require(result["stage_origins"] == controller.stage_origins(
                    name, prepared_control, source, run, result["audit_sha256"]),
                "Logical stage source/run/audit provenance differs")
        compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
        checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
        commands = [
            [compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(lean)],
            [checker, "-v", name],
            [compiler, "-DwarningAsError=true", "-j1", str(audit)],
        ]
        for stage, command, record in zip(["compile", "replay", "audit"], commands, result["records"]):
            expected_audit_hash = result["audit_sha256"]
            expected_dependency_hash = sha(mdir / "evidence/dependency-reuse.json")
            require(record["stage"] == stage and record["status"] == "PASS"
                    and record["exit_code"] == 0 and record["command"] == command,
                    "Actual strict/replay/type-audit command did not pass")
            saved = json.loads((mdir / "evidence" / (stage + ".json")).read_text())
            require(saved == record and sha(mdir / "evidence" / (stage + ".log")) == record["log_sha256"],
                    "Original stage receipt/log differs")
            require(record["source_sha256"] == result["source_sha256"]
                    and record["audit_source_sha256"] == expected_audit_hash
                    and record["dependency_reuse_sha256"] == expected_dependency_hash
                    and record["object_sha256"] == result["object_sha256"],
                    "Source/audit/compiled object binding differs")
            if stage in {"replay", "audit"}:
                require(record["input_object_sha256"] == result["object_sha256"],
                        "The same emitted object was not retained")
        parsed = helper.parse_axioms((mdir / "evidence/audit.log").read_text(), row["endpoints"])
        require(parsed == result["axioms"] and all(set(v) <= ALLOWED for v in parsed.values()),
                "Actual imported axioms differ")
        reuse = json.loads((mdir / "evidence/dependency-reuse.json").read_text())
        require(reuse["dependency_compilations"] == reuse["dependency_replays"] == 0,
                "Old dependencies were executed")
        require(reuse["accepted_new_dependencies"] == [
            {"module": r["module"], "source_sha256": r["source_sha256"],
             "object_sha256": r["object_sha256"], "result_sha256": r["result_sha256"]}
            for r in accepted], "Prior accepted module bindings differ")
        accepted.append({
            "module": name, "source_sha256": result["source_sha256"],
            "object_sha256": result["object_sha256"], "result_sha256": sha(result_path),
            "result_path": str(result_path.relative_to(actual)), "endpoints": row["endpoints"],
            "explicit_type_examples": row["type_examples"],
            "new_native_processes": result["native_processes"],
            "reused_stage_count": result["reused_stage_count"], "stage_origins": result["stage_origins"],
        })
    root_result = json.loads((actual / "result.json").read_text()) if (actual / "result.json").is_file() else {}
    status = root_result.get("status", "GATE_NOT_COMPLETED")
    if status == "THREE_MODULES_FIFTEEN_ENDPOINTS_PASS":
        require(len(accepted) == 3 and sum(len(r["endpoints"]) for r in accepted) == 15
                and root_result["native_processes"] == 6
                and root_result["reused_stage_count"] == 3 and root_result["logical_stage_count"] == 9,
                "Complete new/reused/logical acceptance count differs")
    publication = {
        "schema": "p196-r91-outer-one-support-publication-v1", "status": status,
        "source_commit": source, "workflow_run": int(run), "workflow_attempt": int(attempt),
        "branch": BRANCH, "module_statuses": statuses, "accepted_modules": accepted,
        "accepted_endpoints": [n for r in accepted for n in r["endpoints"]],
        "new_native_processes": root_result.get("native_processes", 0),
        "accepted_reused_stage_count": sum(r["reused_stage_count"] for r in accepted),
        "scope": "Three frozen support modules only; no first-hit, actual196 occurrence or P196 verdict",
        "files": {str(p.relative_to(target)): {"bytes": p.stat().st_size, "sha256": sha(p)}
                  for p in sorted(target.rglob("*")) if p.is_file()},
    }
    (target / "publication-manifest.json").write_text(json.dumps(publication, indent=2) + "\n")
    git(repo, "config", "user.name", "github-actions[bot]")
    git(repo, "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    git(repo, "add", "--sparse", "--", str(target.relative_to(repo)))
    git(repo, "commit", "-m", "Preserve actual outer-one support verification evidence")
    published = git(repo, "rev-parse", "HEAD")
    git(repo, "push", "origin", "HEAD:refs/heads/" + BRANCH)
    print(json.dumps({"status": status, "commit": published, "path": str(target.relative_to(repo)),
                      "accepted_modules": len(accepted),
                      "accepted_endpoints": len(publication["accepted_endpoints"]), "main_changed": False}))

if __name__ == "__main__":
    main()
