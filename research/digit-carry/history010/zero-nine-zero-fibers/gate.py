#!/usr/bin/env python3
"""Isolated strict Lean 4.19 gate for new root26 modules.

Usage:
  python3 gate.py MODULE ENDPOINT [ENDPOINT ...] --evidence NAME
  python3 gate.py MODULE ENDPOINT --evidence NAME --reuse-compiled RECEIPT

This is a selected-module local gate. It does not claim canonical repository
integration or replace the repository's verification and publication rules.
Every invocation creates a fresh attempt directory and retains failed attempts.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import shutil
import signal
import subprocess
import sys
import time


ROOT = Path(__file__).resolve().parent
LEAN_ROOT = ROOT / "lean"
SYSROOT = Path("/tmp/lean419-r11")
COMPILER = SYSROOT / "bin/lean"
CHECKER = SYSROOT / "lean4checker/.lake/build/bin/lean4checker"
DEPENDENCIES = Path("/tmp/p196-direct196-runtime-x05dfni5/dependencies/lean")
COMPILER_HASH = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
CHECKER_HASH = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
ALLOWED_AXIOMS = {"propext", "Classical.choice", "Quot.sound"}
MEMORY_LIMIT = 8 * 1024**3
CPU_LIMIT = 1200
WALL_LIMIT = 1200


def sha(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def imports(source: Path) -> list[str]:
    result = []
    for line in source.read_text().splitlines():
        match = re.match(r"^\s*import\s+([^\n]+)", line)
        if match:
            result.extend(
                name for name in match.group(1).split()
                if re.fullmatch(r"[A-Za-z0-9_'.]+", name)
                and name.startswith("P196.")
            )
    return result


def dependency_pairs(source: Path) -> dict[str, dict[str, str]]:
    pending = imports(source)
    found = {}
    while pending:
        module = pending.pop()
        if module in found:
            continue
        relative = Path(module.replace(".", "/"))
        selected = None
        for base in (LEAN_ROOT, DEPENDENCIES):
            src = base / relative.with_suffix(".lean")
            obj = base / relative.with_suffix(".olean")
            if src.is_file() and obj.is_file():
                selected = src, obj
                break
        if selected is None:
            raise RuntimeError(f"Missing source/object dependency pair: {module}")
        src, obj = selected
        found[module] = {
            "source": str(src), "object": str(obj),
            "source_sha256": sha(src), "object_sha256": sha(obj),
        }
        pending.extend(imports(src))
    return found


def fresh_attempt(folder: Path) -> Path:
    folder.mkdir(parents=True, exist_ok=True)
    number = 1
    while True:
        target = folder / f"attempt{number:02d}"
        try:
            target.mkdir()
            return target
        except FileExistsError:
            number += 1


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("module")
    parser.add_argument("endpoints", nargs="+")
    parser.add_argument("--evidence", required=True,
                        help="Subdirectory beneath root26/evidence")
    parser.add_argument("--reuse-compiled", type=Path,
                        help="Existing successful compile receipt; skip compilation")
    args = parser.parse_args()
    identifier = r"[A-Za-z_][A-Za-z0-9_']*(?:\.[A-Za-z_][A-Za-z0-9_']*)*"
    if not re.fullmatch(identifier, args.module):
        parser.error("Invalid module name")
    if any(not re.fullmatch(identifier, x) for x in args.endpoints):
        parser.error("Invalid endpoint name")
    evidence_name = Path(args.evidence)
    if evidence_name.is_absolute() or ".." in evidence_name.parts:
        parser.error("Evidence must be a relative subdirectory without '..'")
    folder = fresh_attempt(ROOT / "evidence" / evidence_name)
    receipt = folder / "receipt.json"
    source = LEAN_ROOT / (args.module.replace(".", "/") + ".lean")
    obj = source.with_suffix(".olean")
    cpu = min(os.sched_getaffinity(0))
    env = dict(os.environ,
               LEAN_PATH=str(LEAN_ROOT) + ":" + str(DEPENDENCIES),
               LEAN_SYSROOT=str(SYSROOT), LEAN_NUM_THREADS="1",
               LD_LIBRARY_PATH=str(SYSROOT / "lib/lean") + ":" + str(SYSROOT / "lib"))
    record = {
        "schema": "p196-root26-isolated-gate/v1",
        "gate_script_sha256": sha(Path(__file__).resolve()),
        "scope": "Selected new-module local verification; canonical repository acceptance is separate",
        "status": "running", "module": args.module,
        "endpoints": args.endpoints, "source": str(source), "object": str(obj),
        "memory_limit_bytes": MEMORY_LIMIT, "cpu_limit_seconds": CPU_LIMIT,
        "wall_limit_seconds": WALL_LIMIT, "cpu_affinity": [cpu],
        "environment": {key: env[key] for key in
                        ("LEAN_PATH", "LEAN_SYSROOT", "LEAN_NUM_THREADS", "LD_LIBRARY_PATH")},
        "stages": {},
    }

    def save() -> None:
        receipt.write_text(json.dumps(record, indent=2) + "\n")

    def limits() -> None:
        os.sched_setaffinity(0, {cpu})
        resource.setrlimit(resource.RLIMIT_AS, (MEMORY_LIMIT, MEMORY_LIMIT))
        resource.setrlimit(resource.RLIMIT_CPU, (CPU_LIMIT, CPU_LIMIT))
        resource.setrlimit(resource.RLIMIT_CORE, (0, 0))

    def run(name: str, command: list[Path | str]) -> None:
        log = folder / (name + ".log")
        row = {"command": [str(x) for x in command], "cwd": str(LEAN_ROOT),
               "status": "running", "log": str(log)}
        record["stages"][name] = row
        save()
        started = time.monotonic()
        with log.open("wb") as stream:
            proc = subprocess.Popen(row["command"], cwd=LEAN_ROOT, env=env,
                                    stdout=stream, stderr=subprocess.STDOUT,
                                    preexec_fn=limits, start_new_session=True)
            try:
                code = proc.wait(timeout=WALL_LIMIT)
            except subprocess.TimeoutExpired:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                code = 124
                row["timed_out"] = True
            except BaseException:
                os.killpg(proc.pid, signal.SIGKILL)
                proc.wait()
                raise
        row.update(exit_code=code, wall_seconds=time.monotonic() - started,
                   log_sha256=sha(log), status="passed" if code == 0 else "failed")
        save()
        print(json.dumps({"stage": name, "exit_code": code,
                          "wall_seconds": row["wall_seconds"], "log": str(log)}), flush=True)
        if code != 0:
            raise RuntimeError(f"{name} failed with exit {code}; see {log}")

    try:
        (folder / "executed_gate.py.txt").write_bytes(Path(__file__).read_bytes())
        if source.is_symlink() or obj.is_symlink():
            raise RuntimeError("Refusing to overwrite a symlinked source or dependency object")
        record["source_sha256"] = sha(source)
        (folder / "source.lean.txt").write_bytes(source.read_bytes())
        record["compiler_sha256"] = sha(COMPILER)
        record["checker_sha256"] = sha(CHECKER)
        if record["compiler_sha256"] != COMPILER_HASH or record["checker_sha256"] != CHECKER_HASH:
            raise RuntimeError("Pinned compiler/checker hash mismatch")
        record["dependencies"] = dependency_pairs(source)
        save()
        if args.reuse_compiled:
            prior = json.loads(args.reuse_compiled.read_text())
            prior_code = prior.get("exit_code")
            if prior_code is None:
                prior_code = prior.get("stages", {}).get("strict_compile", {}).get("exit_code")
            if prior_code != 0 or prior.get("source_sha256") != record["source_sha256"]:
                raise RuntimeError("Prior compile receipt does not record success for these source bytes")
            if not obj.is_file():
                raise RuntimeError("Previously compiled object is absent")
            if prior.get("object_sha256") and prior["object_sha256"] != sha(obj):
                raise RuntimeError("Previously compiled object does not match its receipt")
            record["existing_compile_receipt"] = {
                "path": str(args.reuse_compiled), "sha256": sha(args.reuse_compiled),
                "recompiled": False,
            }
        else:
            fresh_object = folder / "compiled.olean"
            run("strict_compile", [COMPILER, "-j1", "-DwarningAsError=true",
                                   "-o", fresh_object, source])
            if sha(source) != record["source_sha256"]:
                raise RuntimeError("Source changed during compilation")
            if obj.exists():
                record["previous_object_sha256"] = sha(obj)
                shutil.copyfile(obj, folder / "previous.olean")
            shutil.copyfile(fresh_object, obj)
        record["object_sha256"] = sha(obj)
        save()
        run("official_same_object_replay", [CHECKER, args.module])
        if sha(obj) != record["object_sha256"]:
            raise RuntimeError("Object changed during official replay")
        audit = folder / "Audit.lean"
        audit.write_text("import " + args.module + "\n" +
                         "\n".join("#print axioms " + x for x in args.endpoints) + "\n")
        run("imported_axiom_audit", [COMPILER, "-j1", "-DwarningAsError=true", audit])
        audit_text = (folder / "imported_axiom_audit.log").read_text()
        axioms = {}
        for endpoint in args.endpoints:
            match = re.search(r"^'" + re.escape(endpoint) +
                              r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)",
                              audit_text, re.M)
            if not match:
                raise RuntimeError("Missing axiom audit for " + endpoint)
            observed = {x.strip() for x in (match.group(1) or "").split(",") if x.strip()}
            if not observed <= ALLOWED_AXIOMS:
                raise RuntimeError("Unapproved axioms for " + endpoint + ": " + repr(observed))
            axioms[endpoint] = sorted(observed)
        if sha(source) != record["source_sha256"] or sha(obj) != record["object_sha256"]:
            raise RuntimeError("Source or object changed during the gate")
        if dependency_pairs(source) != record["dependencies"]:
            raise RuntimeError("A project dependency changed during the gate")
        record.update(status="passed", endpoint_axioms=axioms,
                      same_object_after_replay=True, source_unchanged=True,
                      project_dependencies_unchanged=True)
        save()
        print(json.dumps({"status": "passed", "receipt": str(receipt),
                          "source_sha256": record["source_sha256"],
                          "object_sha256": record["object_sha256"],
                          "endpoint_axioms": axioms}), flush=True)
        return 0
    except BaseException as error:
        record.update(status="failed", error=repr(error))
        save()
        print(json.dumps({"status": "failed", "receipt": str(receipt),
                          "error": repr(error)}), file=sys.stderr, flush=True)
        return 1


if __name__ == "__main__":
    raise SystemExit(main())
