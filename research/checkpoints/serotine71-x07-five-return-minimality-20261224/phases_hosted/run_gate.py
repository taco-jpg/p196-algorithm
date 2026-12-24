#!/usr/bin/env python3
"""Finite Phases gate using sixteen exact accepted imports, without main writes."""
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

MODULE = "P196.X07FiveReturnMinimality.Phases"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
ENDPOINTS = [
    "phase_two_formula", "phase_three_formula",
    "phase_two_no_larger_guard", "phase_three_no_larger_guard",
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
    import_root = Path(os.environ["P196_R71_IMPORT_ROOT"]).resolve()
    if import_root == work or work in import_root.parents or import_root in work.parents:
        raise RuntimeError("Accepted import objects must be outside the new proof tree")
    save()
    try:
        for name in ("Phases.lean.txt", "ExplicitTypes.lean.txt", "run_gate.py", "restore_imports.py",
                     "accepted_imports15.json", "accepted_imports.json", "accepted_import_receipts.json"):
            if digest(packet / name) != pins["files"][name]:
                raise RuntimeError("Exact input mismatch: " + name)
        from restore_imports import restore_accepted_imports, verify_unchanged
        snapshot = restore_accepted_imports(packet, Path(os.environ["RUNNER_TEMP"]),
                                            import_root, output / "imports")
        record["accepted_import_root"] = str(import_root)
        record["accepted_import_snapshot"] = snapshot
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
        record["compiler_version"] = subprocess.check_output([str(compiler), "--version"], text=True).strip()
        target = source_root / "P196/X07FiveReturnMinimality/Phases.lean"
        obj = object_root / "P196/X07FiveReturnMinimality/Phases.olean"
        target.parent.mkdir(parents=True)
        obj.parent.mkdir(parents=True)
        shutil.copyfile(packet / "Phases.lean.txt", target)
        shutil.copyfile(packet / "ExplicitTypes.lean.txt", source_root / "ExplicitTypes.lean")
        shutil.copyfile(packet / "gate_pins.json", output / "gate_pins.json")
        env = dict(os.environ, LEAN_PATH=os.pathsep.join((str(object_root), str(import_root))), LEAN_NUM_THREADS="1")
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

        stage("compile", [str(compiler), "-j1", "-s65536", "-DElab.async=false", "-DwarningAsError=true",
                          "-DautoImplicit=false", "-o", str(obj), "P196/X07FiveReturnMinimality/Phases.lean"])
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
        record["scope"] = "New Phases strict build, identical-object official replay, imported four-type/axiom audit; sixteen accepted imports reused unchanged without old native work. Canonical repository integration remains separate."
        save()
    except Exception as exc:
        record["status"] = "failed"
        record["failure"] = str(exc)
        if snapshot is not None:
            try:
                record["accepted_import_postcheck"] = verify_unchanged(import_root, snapshot)
            except Exception as postcheck_error:
                record["accepted_import_postcheck"] = {"status": "failed", "failure": str(postcheck_error)}
        save()
        raise


if __name__ == "__main__":
    main()
