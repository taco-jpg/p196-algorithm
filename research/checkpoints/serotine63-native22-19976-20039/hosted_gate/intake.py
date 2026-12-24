#!/usr/bin/env python3
"""Read-only source/cache checks around unchanged tools/verify.py.

No Lean, Lake, checker, cache mutation, or replay acceptance is performed here.
The only output is the explicitly requested evidence file.
"""
import argparse
import base64
import collections
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys

sys.dont_write_bytecode = True


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def git(repo, *args):
    return subprocess.run(["git", "-C", str(repo), *args], check=True,
                          capture_output=True).stdout


def frozen(repo, packet, manifest):
    for relative, expected in manifest["frozen_inputs"].items():
        path = repo / relative
        if not path.is_file() or sha(path) != expected["sha256"]:
            raise ValueError("frozen input mismatch: " + relative)
    original = base64.b64decode((packet / "accepted_dependency/RupComposition.olean.b64").read_text(), validate=True)
    if hashlib.sha256(original).hexdigest() != manifest["accepted_dependency"]["object_sha256"]:
        raise ValueError("original accepted dependency object mismatch")


def preflight(repo, packet, manifest):
    frozen(repo, packet, manifest)
    base = manifest["base_commit"]
    git(repo, "cat-file", "-e", base + "^{commit}")
    for relative, expected in manifest["canonical_controls"].items():
        if hashlib.sha256(git(repo, "show", base + ":" + relative)).hexdigest() != expected:
            raise ValueError("baseline verification input mismatch: " + relative)
        if sha(repo / relative) != expected:
            raise ValueError("canonical verification input changed: " + relative)
    paths = set(filter(None, (git(repo, "diff", "--name-only", "--no-renames", "-z", base, "--")
        + git(repo, "ls-files", "--others", "--exclude-standard", "-z")).decode().split("\0")))
    active = {p for p in paths if p.startswith("lean/P196/") and p.endswith(".lean")}
    expected_active = {entry["path"] for entry in manifest["source_modules"].values()}
    if active != expected_active:
        raise ValueError("active source scope differs: " + json.dumps(sorted(active)))
    fragments = {p for p in paths if p.startswith("lean/registry.d/") and p.endswith(".json")}
    if fragments != set(manifest["registry_fragments"]):
        raise ValueError("registry scope differs: " + json.dumps(sorted(fragments)))
    spec = importlib.util.spec_from_file_location("canonical_lean_source", repo / "tools/lean_source.py")
    lexer = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(lexer)
    sources = {p.relative_to(repo / "lean").with_suffix("").as_posix().replace("/", "."): lexer.strip(p.read_text())
               for p in (repo / "lean/P196").rglob("*.lean")}
    imports = {m: list(lexer.imports(s)) for m, s in sources.items()}
    importers = collections.defaultdict(set)
    for module, dependencies in imports.items():
        for dependency in dependencies:
            importers[dependency].add(module)
    affected, todo = set(), list(manifest["source_modules"])
    while todo:
        module = todo.pop()
        if module not in affected:
            affected.add(module)
            todo.extend(importers[module])
    targets = affected & set(sources)
    registry = json.loads((repo / "lean/registry.json").read_text())
    projects = registry["projects"]
    for path in sorted((repo / "lean/registry.d").glob("*.json")):
        fragment = json.loads(path.read_text())
        if list(fragment) != [path.stem] or path.stem in projects:
            raise ValueError("registry fragment conflict: " + str(path))
        projects[path.stem] = fragment[path.stem]
    changed_projects = {Path(p).stem for p in fragments}
    selected = {n for n, p in projects.items() if set(p["modules"]) & targets or n in changed_projects}
    for name in selected:
        project = projects[name]
        if project.get("endpoint_modules"):
            targets.update(project["endpoint_modules"][e] for e in project["endpoints"])
        elif project["endpoints"]:
            targets.update(project["roots"])
    if targets != set(manifest["source_modules"]) or selected != set(manifest["projects"]):
        raise ValueError("canonical selection exceeds frozen scope: " + json.dumps({
            "targets": sorted(targets), "extra_modules": sorted(targets-set(manifest["source_modules"])),
            "audit_projects": sorted(selected)}))
    for name, expected in manifest["projects"].items():
        for field in ("modules", "roots", "endpoints", "endpoint_modules"):
            if projects[name].get(field) != expected[field]:
                raise ValueError("endpoint registry binding differs: " + name + "/" + field)
    if sorted(registry["allowed_axioms"]) != manifest["allowed_axioms"]:
        raise ValueError("allowed axiom policy differs")
    for module, entry in manifest["source_modules"].items():
        if imports[module] != entry["imports"]:
            raise ValueError("frozen imports differ: " + module)
        if list(lexer.banned_matches(sources[module])) or list(lexer.meta_matches(sources[module])):
            raise ValueError("canonical lexer rejects " + module)
    if os.environ.get("LEAN4CHECKER"):
        raise ValueError("LEAN4CHECKER override is forbidden for this official-checker route")
    return {"status": "passed-source-only", "source_commit": git(repo, "rev-parse", "HEAD").decode().strip(),
            "requested_build_modules": sorted(targets), "requested_audit_projects": sorted(selected),
            "new_endpoint_count": 6, "existing_dependency_endpoint_count": 5,
            "direct_imports": {m: imports[m] for m in sorted(targets)}, "extra_P196_modules": []}


def cache(repo, manifest):
    ledger_path = repo / "lean/.lake/kernel-replay-ok.json"
    ledger = json.loads(ledger_path.read_text()) if ledger_path.is_file() else {}
    toolchain = (repo / "lean/lean-toolchain").read_text().strip()
    modules = {}
    for module in sorted(manifest["source_modules"]):
        stem = repo / "lean/.lake/build/lib/lean" / module.replace(".", "/")
        obj, trace = Path(str(stem) + ".olean"), Path(str(stem) + ".trace")
        key = None
        if obj.is_file():
            digest = hashlib.sha256(toolchain.encode())
            digest.update(obj.read_bytes())
            if trace.is_file():
                digest.update(trace.read_bytes())
            key = digest.hexdigest()
        modules[module] = {"object_sha256": sha(obj) if obj.is_file() else None,
            "trace_sha256": sha(trace) if trace.is_file() else None,
            "observed_current_key": key, "existing_ledger_key": ledger.get(module),
            "existing_ledger_matches": key is not None and ledger.get(module) == key}
    checker = repo / "lean/.lake/lean4checker"
    commit = git(checker, "rev-parse", "HEAD").decode().strip() if checker.is_dir() else None
    if commit is not None and commit != manifest["official_checker"]["source_commit"]:
        raise ValueError("restored checker source is not the official pinned commit")
    return {"status": "observed-only", "modules": modules, "checker_source_commit": commit,
            "ledger_sha256": sha(ledger_path) if ledger_path.is_file() else None,
            "cache_matched_key": os.environ.get("P196_RESTORED_CACHE_KEY") or None,
            "ledger_written": False, "acceptance_granted": False}


def receipt(repo, packet, manifest, report_path):
    frozen(repo, packet, manifest)
    report = json.loads(report_path.read_text())
    required = {"status": "passed", "mode": "changed", "base": manifest["base_commit"],
                "requested_build_modules": sorted(manifest["source_modules"]),
                "requested_audit_projects": sorted(manifest["projects"]),
                "allowed_axioms": manifest["allowed_axioms"],
                "verification_script_sha256": manifest["canonical_controls"]["tools/verify.py"]}
    for key, expected in required.items():
        if report.get(key) != expected:
            raise ValueError("canonical receipt differs: " + key)
    if report.get("verification_support_sha256", {}).get("lean_source.py") != manifest["canonical_controls"]["tools/lean_source.py"]:
        raise ValueError("canonical lexer identity differs")
    for module, entry in manifest["source_modules"].items():
        if report.get("source_modules_sha256", {}).get(module) != entry["sha256"]:
            raise ValueError("reported source identity differs: " + module)
    for phase in ("rules", "build", "kernel_replay", "axioms"):
        if report.get("phases", {}).get(phase, {}).get("status") != "passed":
            raise ValueError("canonical phase did not pass: " + phase)
    for name, expected in manifest["projects"].items():
        audit = report.get("endpoint_audits", {}).get(name, {})
        if audit.get("requested") != expected["endpoints"]:
            raise ValueError("requested endpoints differ: " + name)
        observed = audit.get("observed_axioms", {})
        if set(observed) != set(expected["endpoints"]):
            raise ValueError("observed endpoints differ: " + name)
        if any(set(a)-set(manifest["allowed_axioms"]) for a in observed.values()):
            raise ValueError("forbidden axiom in " + name)
    observation = cache(repo, manifest)
    accepted = report["phases"]["kernel_replay"].get("accepted_module_keys", {})
    if set(accepted) != set(manifest["source_modules"]):
        raise ValueError("canonical receipt lacks exact two accepted keys")
    for module, current in observation["modules"].items():
        if accepted[module] != current["observed_current_key"] or not current["existing_ledger_matches"]:
            raise ValueError("same-object identity changed after replay/audit: " + module)
    if observation["checker_source_commit"] != manifest["official_checker"]["source_commit"]:
        raise ValueError("official checker source identity unavailable")
    dependency = manifest["accepted_dependency"]["module"]
    return {"status": "passed", "canonical_report_sha256": sha(report_path),
            "new_mathematical_endpoint_count": 6, "existing_dependency_endpoint_count": 5,
            "source_commit": report["source_commit"], "post_audit_observation": observation,
            "dependency_object_identical_to_original": observation["modules"][dependency]["object_sha256"] == manifest["accepted_dependency"]["object_sha256"]}


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("phase", choices=("preflight", "cache", "receipt"))
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--manifest", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    parser.add_argument("--report", type=Path)
    args = parser.parse_args()
    if args.output.exists():
        raise SystemExit("refusing to overwrite evidence: " + str(args.output))
    manifest = json.loads(args.manifest.read_text())
    packet, repo = args.manifest.resolve().parent, args.repo.resolve()
    try:
        if args.phase == "preflight":
            result = preflight(repo, packet, manifest)
        elif args.phase == "cache":
            result = cache(repo, manifest)
        else:
            if args.report is None:
                raise ValueError("receipt phase requires --report")
            result = receipt(repo, packet, manifest, args.report)
        code = 0
    except Exception as error:
        result, code = {"status": "failed", "error": str(error)}, 1
    result["native_executed_by_this_script"] = False
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x") as handle:
        json.dump(result, handle, sort_keys=True, indent=2)
        handle.write("\n")
    print(json.dumps({"phase": args.phase, "status": result["status"], "output": str(args.output)}))
    return code


if __name__ == "__main__":
    sys.exit(main())
