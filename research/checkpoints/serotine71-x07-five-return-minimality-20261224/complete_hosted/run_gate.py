#!/usr/bin/env python3
"""Finite Complete gate using forty-six exact accepted imports, without main writes."""
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import subprocess
import sys
import time

MODULE = "P196.X07FiveReturnMinimality.Complete"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ENDPOINTS = [
    "familySource_first_larger_guarded_return",
    "original_first_larger_guarded_return",
]


def digest(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def parse_axioms(text):
    result = {}
    for short in ENDPOINTS:
        name = "X07FiveReturnMinimality." + short
        pattern = re.escape("'" + name + "'") + r" (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
        matches = list(re.finditer(pattern, text))
        if len(matches) != 1:
            raise RuntimeError(f"Expected one actual axiom report for {name}; found {len(matches)}")
        axioms = [a.strip() for a in (matches[0].group(1) or "").split(",") if a.strip()]
        if set(axioms) - ALLOWED_AXIOMS:
            raise RuntimeError(f"Forbidden axioms for {name}: {axioms}")
        result[name] = axioms
    return result


def limits():
    os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    resource.setrlimit(resource.RLIMIT_AS, (2 * 1024**3,) * 2)
    resource.setrlimit(resource.RLIMIT_CPU, (1200,) * 2)
    resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2,) * 2)


def import_link_plan(import_root, evidence_root, snapshot):
    intake = json.loads((evidence_root / "intake.json").read_text())
    sources = {row["module"].replace(".", "/") + ".olean": row["source_sha256"]
               for row in intake["modules"]}
    if intake["status"] != "passed" or len(snapshot) != 46 or set(sources) != set(snapshot):
        raise RuntimeError("Accepted import source/link manifest mismatch")
    plan = {}
    for relative, expected in sorted(snapshot.items()):
        path = Path(relative)
        if path.is_absolute() or ".." in path.parts or path.as_posix() != relative:
            raise RuntimeError("Unsafe accepted import link path: " + relative)
        target = import_root / path
        source = evidence_root / path.with_suffix(".lean")
        if (not target.is_file() or target.is_symlink() or target.resolve() != target
                or digest(target) != expected or not source.is_file() or source.is_symlink()
                or digest(source) != sources[relative]):
            raise RuntimeError("Accepted object/source changed before link creation: " + relative)
        plan[relative] = {"target": str(target), "object_sha256": expected,
                          "source": str(source), "source_sha256": sources[relative]}
    return plan


def install_import_links(object_root, plan):
    if any(object_root.iterdir()):
        raise RuntimeError("Unified object root must begin empty")
    for relative, row in sorted(plan.items()):
        link = object_root / relative
        link.parent.mkdir(parents=True, exist_ok=True)
        if link.exists() or link.is_symlink():
            raise RuntimeError("Refusing to overwrite an object-root entry: " + relative)
        link.symlink_to(row["target"])


def verify_import_links(object_root, plan, proof_sources):
    fresh = MODULE.replace(".", "/") + ".olean"
    allowed_dirs = {str(parent) for name in set(plan) | {fresh}
                    for parent in Path(name).parents if str(parent) != "."}
    entries = list(object_root.rglob("*"))
    unexpected = []
    fresh_count = 0
    for path in entries:
        relative = path.relative_to(object_root).as_posix()
        if relative in plan:
            if not path.is_symlink():
                unexpected.append(relative)
        elif relative == fresh:
            if path.is_file() and not path.is_symlink():
                fresh_count += 1
            else:
                unexpected.append(relative)
        elif relative not in allowed_dirs or not path.is_dir() or path.is_symlink():
            unexpected.append(relative)
    rows = []
    for relative, expected in sorted(plan.items()):
        link = object_root / relative
        target = Path(expected["target"])
        source = Path(expected["source"])
        try:
            raw_target = os.readlink(link) if link.is_symlink() else None
            resolved_target = str(link.resolve(strict=True)) if link.is_symlink() else None
            actual_object = (digest(target) if target.is_file() and not target.is_symlink()
                             and target.resolve() == target else None)
            actual_source = digest(source) if source.is_file() and not source.is_symlink() else None
            unchanged = (raw_target == expected["target"] == resolved_target
                         and actual_object == expected["object_sha256"]
                         and actual_source == expected["source_sha256"])
            rows.append({"path": relative, **expected, "actual_link_target": raw_target,
                         "resolved_link_target": resolved_target, "actual_object_sha256": actual_object,
                         "actual_source_sha256": actual_source, "unchanged": unchanged})
        except OSError as exc:
            rows.append({"path": relative, **expected, "unchanged": False, "failure": str(exc)})
    source_rows = []
    for name, expected in sorted(proof_sources.items()):
        path = Path(name)
        actual = digest(path) if path.is_file() and not path.is_symlink() else None
        source_rows.append({"path": name, "expected_sha256": expected,
                            "actual_sha256": actual, "unchanged": actual == expected})
    link_count = sum(path.is_symlink() for path in entries)
    passed = (len(plan) == link_count == 46 and fresh_count <= 1 and not unexpected
              and all(row["unchanged"] for row in rows + source_rows))
    return {"status": "passed" if passed else "failed", "expected_link_count": 46,
            "actual_link_count": link_count, "fresh_regular_object_count": fresh_count,
            "fresh_object_path": fresh, "unexpected_entries": sorted(unexpected),
            "links": rows, "proof_sources": source_rows}


def main():
    packet = Path(sys.argv[1]).resolve()
    work = Path(sys.argv[2]).resolve()
    work.mkdir(parents=True, exist_ok=False)
    source_root = work / "lean"
    object_root = work / "objects"
    output = work / "evidence"
    for p in (source_root, object_root, output):
        p.mkdir()
    pins = json.loads((packet / "gate_pins.json").read_text())
    record = {"status": "running", "source_commit": os.environ.get("GITHUB_SHA"),
              "module": MODULE, "pins": pins, "stages": [], "native_processes_started": 0}

    def save():
        (output / "run.json").write_text(json.dumps(record, indent=2) + "\n")

    snapshot = None
    link_plan = None
    proof_sources = {}
    import_root = Path(os.environ["P196_R71_IMPORT_ROOT"]).resolve()
    if import_root == work or work in import_root.parents or import_root in work.parents:
        raise RuntimeError("Accepted import objects must be outside the new proof tree")
    save()
    try:
        for name in ("Complete.lean.txt", "ExplicitTypes.lean.txt", "run_gate.py", "restore_imports.py",
                     "accepted_imports38.json", "accepted_imports.json", "accepted_import_receipts.json",
                     "FullGauge_six_exact_bindings.json", "FullGauge_six_original_receipts.json"):
            if digest(packet / name) != pins["files"][name]:
                raise RuntimeError("Exact input mismatch: " + name)
        from restore_imports import preflight_packet, restore_accepted_imports, verify_unchanged
        preflight_packet(packet)
        snapshot = restore_accepted_imports(packet, Path(os.environ["RUNNER_TEMP"]),
                                            import_root, output / "imports")
        record["accepted_import_root"] = str(import_root)
        record["accepted_import_snapshot"] = snapshot
        link_plan = import_link_plan(import_root, output / "imports", snapshot)
        record["accepted_import_links"] = link_plan
        save()
        install_import_links(object_root, link_plan)
        save()
        sysroot = Path(os.environ["LEAN_SYSROOT"]).resolve()
        compiler = sysroot / "bin/lean"
        checker = Path(os.environ["P196_R71_CHECKER"]).resolve()
        if digest(compiler) != pins["compiler_sha256"]:
            raise RuntimeError("Pinned Lean executable mismatch")
        if digest(sysroot / "lib/lean/libleanshared.so") != pins["libleanshared_sha256"]:
            raise RuntimeError("Pinned Lean shared-library mismatch")
        checker_root = Path(os.environ["P196_R71_CHECKER_ROOT"])
        actual_commit = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=checker_root, text=True).strip()
        if actual_commit != pins["checker_source_commit"]:
            raise RuntimeError("Official checker source commit mismatch")
        subprocess.run(["git", "diff", "--exit-code", "HEAD", "--"], cwd=checker_root, check=True)
        if (checker_root / "lean-toolchain").read_text().strip() != "leanprover/lean4:v4.19.0":
            raise RuntimeError("Official checker toolchain mismatch")
        record["checker_binary_sha256"] = digest(checker)
        if record["checker_binary_sha256"] != pins["checker_binary_sha256"]:
            raise RuntimeError("Pinned official checker binary mismatch")
        record["compiler_version"] = subprocess.check_output([str(compiler), "--version"], text=True).strip()
        target = source_root / "P196/X07FiveReturnMinimality/Complete.lean"
        obj = object_root / "P196/X07FiveReturnMinimality/Complete.olean"
        target.parent.mkdir(parents=True, exist_ok=True)
        obj.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(packet / "Complete.lean.txt", target)
        shutil.copyfile(packet / "ExplicitTypes.lean.txt", source_root / "ExplicitTypes.lean")
        shutil.copyfile(packet / "gate_pins.json", output / "gate_pins.json")
        proof_sources = {str(target): pins["files"]["Complete.lean.txt"],
                         str(source_root / "ExplicitTypes.lean"): pins["files"]["ExplicitTypes.lean.txt"]}
        record["proof_source_snapshot"] = proof_sources
        env = dict(os.environ, LEAN_PATH=str(object_root), LEAN_NUM_THREADS="1")
        record["lean_path"] = env["LEAN_PATH"]
        save()

        def stage(name, args):
            log = output / (name + ".log")
            row = {"stage": name, "command": args, "cwd": str(source_root),
                   "status": "running", "log": log.name}
            record["stages"].append(row)
            record["native_processes_started"] += 1
            save()
            started = time.monotonic()
            with log.open("wb") as stream:
                try:
                    p = subprocess.run(args, cwd=source_root, env=env, stdout=stream,
                                       stderr=subprocess.STDOUT, timeout=1200, preexec_fn=limits)
                    row["returncode"] = p.returncode
                except subprocess.TimeoutExpired:
                    row["returncode"] = 124
                    row["timeout"] = True
            row["seconds"] = time.monotonic() - started
            row["log_sha256"] = digest(log)
            row["status"] = "passed" if row["returncode"] == 0 else "failed"
            save()
            print(json.dumps(row), flush=True)
            print(log.read_text(errors="replace"), flush=True)
            if row["returncode"] != 0:
                raise RuntimeError(f"Actual {name} exit {row['returncode']}")
            record["accepted_import_link_postcheck"] = verify_import_links(object_root, link_plan, proof_sources)
            row["import_link_postcheck_status"] = record["accepted_import_link_postcheck"]["status"]
            save()
            if record["accepted_import_link_postcheck"]["status"] != "passed":
                raise RuntimeError("Unified import links or source bytes changed after " + name)

        stage("compile", [str(compiler), "-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true",
                          "-DautoImplicit=false", "-o", str(obj), "P196/X07FiveReturnMinimality/Complete.lean"])
        if not obj.is_file():
            raise RuntimeError("Compiler returned without the required object")
        record["object_sha256"] = digest(obj)
        save()
        stage("official_replay", [str(checker), MODULE])
        if digest(obj) != record["object_sha256"]:
            raise RuntimeError("Object bytes changed during official replay")
        stage("imported_audit", [str(compiler), "-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true",
                                 "-DautoImplicit=false", "ExplicitTypes.lean"])
        record["endpoint_axioms"] = parse_axioms((output / "imported_audit.log").read_text())
        if digest(obj) != record["object_sha256"]:
            raise RuntimeError("New object bytes changed during imported audit")
        record["accepted_import_postcheck"] = verify_unchanged(import_root, snapshot)
        if record["accepted_import_postcheck"]["status"] != "passed":
            raise RuntimeError("Accepted imported object bytes changed")
        record["status"] = "passed"
        record["scope"] = "New Complete strict build, identical-object official replay, imported two-type/axiom audit; forty-six accepted imports reused unchanged without old native work. Canonical repository integration remains separate."
        save()
    except Exception as exc:
        record["status"] = "failed"
        record["failure"] = str(exc)
        if snapshot is not None:
            try:
                record["accepted_import_postcheck"] = verify_unchanged(import_root, snapshot)
            except Exception as postcheck_error:
                record["accepted_import_postcheck"] = {"status": "failed", "failure": str(postcheck_error)}
        if link_plan is not None:
            try:
                record["accepted_import_link_postcheck"] = verify_import_links(object_root, link_plan, proof_sources)
            except Exception as postcheck_error:
                record["accepted_import_link_postcheck"] = {"status": "failed", "failure": str(postcheck_error)}
        save()
        raise


if __name__ == "__main__":
    main()
