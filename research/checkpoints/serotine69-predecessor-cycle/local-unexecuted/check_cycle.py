#!/usr/bin/env python3
"""Strict one-module verification; accepted imports are inputs, never rebuilt."""
from __future__ import annotations
import argparse
import datetime as dt
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import resource
import signal
import subprocess
import time

ROOT = Path(__file__).resolve().parent
MODULE = "P196.Actual196NongrowthAdjacency.NongrowthPredecessorCycle"
NAMESPACE = MODULE
NAMES = [NAMESPACE + "." + n for n in (
    "triple_paths", "actual_triple", "canonical_triple",
    "third_inverse_not_small", "same_width")]
SOURCE_REL = Path(*MODULE.split(".")).with_suffix(".lean")
SOURCE = ROOT / "lean" / SOURCE_REL
EXPECTED_SOURCE = "e4f3ff4a9fcb545b0edd2313d144047c6e3b01f9b564f2dc49684831c73a2a4e"
MANIFEST = ROOT.parent / "nongrowth_dependency_intake.json"
EXPECTED_MANIFEST = "51b56ebfc6543c4db6b5a006bedf7ffe478a5bfa23b9c104230290a639eecabf"
TOOLCHAIN = Path("/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain")
CHECKER = Path("/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker")
EXPECTED_CHECKER = "4265f596843b1f2e9cce8bcd0a3d2015f1f6dbe4ef578b40fc6489317e2eabf9"
EXPECTED_LEAN = "92c3d35b5bfaa5e0fea413a775d504cf46cd95e1345df61c2274f76779e7e023"
RULES = Path("/workspace/scratch/e2a3b61ec171/p196-followup/tools/lean_source.py")
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}

def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()

def write_json(path, data):
    temp = path.with_suffix(path.suffix + ".tmp")
    temp.write_text(json.dumps(data, indent=2) + "\n")
    temp.replace(path)

def check_inputs():
    assert sha(MANIFEST) == EXPECTED_MANIFEST, "dependency manifest changed"
    manifest = json.loads(MANIFEST.read_text())
    assert sha(SOURCE) == EXPECTED_SOURCE, "frozen theorem source changed"
    assert sha(CHECKER) == EXPECTED_CHECKER, "checker identity changed"
    assert sha(TOOLCHAIN / "bin" / "lean") == EXPECTED_LEAN, "Lean identity changed"
    assert sha(manifest["original_report"]) == manifest["original_report_sha256"]
    spec = importlib.util.spec_from_file_location("p196_lean_source", RULES)
    rules = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(rules)
    clean = rules.strip(SOURCE.read_text())
    assert not list(rules.banned_matches(clean)), "forbidden proof placeholder/axiom"
    assert not list(rules.meta_matches(clean)), "forbidden metaprogramming"
    assert rules.imports(SOURCE.read_text()) == ["P196.Drafts.Agent3TwoHistory.ActualWords"]
    identities = []
    for entry in manifest["records"]:
        for kind in ("source", "object", "trace"):
            assert sha(entry[kind + "_path"]) == entry[kind + "_sha256"], (entry["module"], kind)
        key = hashlib.sha256(manifest["toolchain"].encode()
            + Path(entry["object_path"]).read_bytes()
            + Path(entry["trace_path"]).read_bytes()).hexdigest()
        assert key == entry["original_92af_accepted_replay_key"]
        identities.append({k: v for k, v in entry.items() if k != "imports"})
    return manifest, identities

def audit_axioms(text):
    found = {}
    pattern = r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)"
    for match in re.finditer(pattern, text, re.S):
        name, values = match.groups()
        if name in NAMES:
            assert name not in found, "duplicate endpoint axiom output"
            found[name] = [] if values is None else [s.strip() for s in values.split(",") if s.strip()]
    assert set(found) == set(NAMES), ("missing axiom output", set(NAMES) - set(found))
    assert all(set(values) <= ALLOWED for values in found.values()), found
    return found

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--preflight-only", action="store_true")
    parser.add_argument("--attempt", default="attempt01")
    parser.add_argument("--lease-task")
    parser.add_argument("--lease-fence", type=int)
    args = parser.parse_args()
    manifest, identities = check_inputs()
    if args.preflight_only:
        print(json.dumps({"status": "STATIC_INPUT_PASS", "native_processes_started": 0,
                          "module": MODULE, "source_sha256": sha(SOURCE),
                          "accepted_imports": len(identities), "endpoints": NAMES}))
        return
    assert args.lease_task and args.lease_fence, "record an actual allocated lease before execution"
    assert re.fullmatch(r"[A-Za-z0-9_-]+", args.attempt)
    run = ROOT / "evidence" / args.attempt
    assert not run.exists(), "attempt already exists; preserve it and choose a new explicit attempt"
    run.mkdir(parents=True)
    objects = run / "objects"
    for entry in manifest["records"]:
        for kind, suffix in (("source", ".lean"), ("object", ".olean"), ("trace", ".trace")):
            dest = objects / Path(*entry["module"].split(".")).with_suffix(suffix)
            dest.parent.mkdir(parents=True, exist_ok=True)
            os.link(entry[kind + "_path"], dest)
    obj = objects / SOURCE_REL.with_suffix(".olean")
    obj.parent.mkdir(parents=True, exist_ok=True)
    audit = run / "Audit.lean"
    audit.write_text("import " + MODULE + "\n" + "\n".join(
        "#check " + name + "\n#print axioms " + name for name in NAMES) + "\n")
    env = os.environ.copy()
    env["PATH"] = str(TOOLCHAIN / "bin") + os.pathsep + env.get("PATH", "")
    env["LEAN_PATH"] = str(objects)
    env["LEAN_NUM_THREADS"] = "1"
    cpus = os.sched_getaffinity(0)
    cpu = min(cpus)
    def limits():
        resource.setrlimit(resource.RLIMIT_AS, (2 * 1024**3,) * 2)
        resource.setrlimit(resource.RLIMIT_STACK, (64 * 1024**2,) * 2)
        os.sched_setaffinity(0, {cpu})
    lean = str(TOOLCHAIN / "bin" / "lean")
    commands = [
        ("compile", [lean, "-j1", "-s65536", "-M2048", "-DwarningAsError=true", "-o", str(obj), str(SOURCE_REL)]),
        ("replay", [str(CHECKER), "--verbose", MODULE]),
        ("audit", [lean, "-j1", "-s65536", "-M2048", "-DwarningAsError=true", str(audit)]),
    ]
    receipt = {"schema": "p196-serotine69-cycle-verification-v1", "status": "RUNNING",
        "module": MODULE, "source_sha256": sha(SOURCE), "source_bytes": SOURCE.stat().st_size,
        "source_path": str(SOURCE), "source_snapshot": "source.lean.txt", "endpoints": NAMES,
        "original_source_sha256": EXPECTED_SOURCE,
        "accepted_dependency_manifest_sha256": sha(MANIFEST), "accepted_imports": identities,
        "toolchain": manifest["toolchain"], "lean_binary_sha256": sha(lean),
        "checker_binary_sha256": sha(CHECKER), "checker_source_commit": "e11f65c651edd58d68ba260015d2bfde5102cd7f",
        "source_rules_sha256": sha(RULES), "controller_sha256": sha(__file__),
        "lease": {"task": args.lease_task, "fence": args.lease_fence},
        "limits": {"aggregate_wall_seconds": 60, "address_space_bytes": 2 * 1024**3,
                   "process_stack_bytes": 64 * 1024**2, "threads": 1, "cpu_affinity": [cpu]},
        "environment": {"LEAN_PATH": env["LEAN_PATH"], "LEAN_NUM_THREADS": "1"},
        "started_utc": dt.datetime.now(dt.timezone.utc).isoformat(), "stages": []}
    (run / "source.lean.txt").write_bytes(SOURCE.read_bytes())
    write_json(run / "receipt.json", receipt)
    start = time.monotonic()
    deadline = start + 60
    def interrupted(signum, _frame):
        raise InterruptedError("controller interrupted by signal " + str(signum))
    signal.signal(signal.SIGTERM, interrupted)
    signal.signal(signal.SIGINT, interrupted)
    try:
        for stage, command in commands:
            check_inputs()
            for entry in manifest["records"]:
                for kind, suffix in (("source", ".lean"), ("object", ".olean"), ("trace", ".trace")):
                    copied = objects / Path(*entry["module"].split(".")).with_suffix(suffix)
                    assert sha(copied) == entry[kind + "_sha256"], "staged import changed"
            old_obj = sha(obj) if obj.exists() else None
            if stage != "compile":
                assert old_obj == receipt["object_sha256"], "target object changed between stages"
            remain = deadline - time.monotonic()
            assert remain > 0, "aggregate deadline exhausted before next native stage"
            log = run / (stage + ".log")
            entry = {"stage": stage, "command": command, "cwd": str(ROOT / "lean"),
                     "status": "RUNNING", "started_utc": dt.datetime.now(dt.timezone.utc).isoformat(),
                     "remaining_seconds_at_start": remain}
            receipt["stages"].append(entry)
            write_json(run / "receipt.json", receipt)
            print(json.dumps({"stage": stage, "status": "RUNNING"}), flush=True)
            stage_start = time.monotonic()
            with log.open("w") as handle:
                process = subprocess.Popen(command, cwd=ROOT / "lean", env=env,
                    stdout=handle, stderr=subprocess.STDOUT, preexec_fn=limits, start_new_session=True)
                try:
                    returncode = process.wait(timeout=remain)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    returncode = process.wait()
                    entry["wall_timeout"] = True
                finally:
                    if process.poll() is None:
                        os.killpg(process.pid, signal.SIGKILL)
                        process.wait()
            entry.update(returncode=returncode, seconds=time.monotonic() - stage_start,
                         status="PASSED" if returncode == 0 else "FAILED",
                         log_sha256=sha(log), log_bytes=log.stat().st_size)
            entry["postcheck_deadline_overrun"] = time.monotonic() > deadline
            write_json(run / "receipt.json", receipt)
            assert returncode == 0 and not entry["postcheck_deadline_overrun"], stage + " failed"
            assert obj.exists(), "no emitted object"
            if stage == "compile":
                receipt["object_sha256"] = sha(obj)
                receipt["object_bytes"] = obj.stat().st_size
                entry["axioms"] = audit_axioms(log.read_text())
            else:
                assert sha(obj) == old_obj, "object changed during validation"
            if stage == "replay":
                assert "replaying " + MODULE in log.read_text(), "target replay not observed"
            if stage == "audit":
                entry["axioms"] = audit_axioms(log.read_text())
            check_inputs()
            write_json(run / "receipt.json", receipt)
            print(json.dumps({"stage": stage, "status": "PASSED", "seconds": entry["seconds"]}), flush=True)
        receipt["status"] = "PASSED"
    except BaseException as error:
        receipt["status"] = "FAILED"
        receipt["error"] = str(error)
        raise
    finally:
        receipt["seconds"] = time.monotonic() - start
        receipt["ended_utc"] = dt.datetime.now(dt.timezone.utc).isoformat()
        write_json(run / "receipt.json", receipt)
        print(json.dumps({"status": receipt["status"], "receipt": str(run / "receipt.json"),
                          "seconds": receipt["seconds"]}), flush=True)

if __name__ == "__main__":
    main()
