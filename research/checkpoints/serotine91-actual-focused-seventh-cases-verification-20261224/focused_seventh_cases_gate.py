#!/usr/bin/env python3
"""Verify the exact eighteen-word actual current-case endpoint using forty-seven copied accepted imports."""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shutil
import sys

sys.dont_write_bytecode = True
MODULES = ["P196.Direct196Nongrowth.ActualFocusedSeventhCases"]
CONSOLIDATED_ACCEPTED = [
    "P196.Direct196Nongrowth.ActualTenNineEighthBridge",
    "P196.Direct196Nongrowth.Future0001000SeventhBridge",
    "P196.Direct196Nongrowth.ActualElevenEighthBridge",
]
ADDITIONAL_ACCEPTED = [
    "P196.Direct196Nongrowth.FutureSixLowSeventh",
    "P196.Direct196Nongrowth.FixedIncomingEightTransport",
    "P196.Direct196Nongrowth.Future0001000ClockFamily",
    "P196.Direct196Nongrowth.IncomingFutureTenNineEighth",
    "P196.Direct196Nongrowth.IncomingFutureElevenEighth",
    "P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalBounds",
]
EXTENDED_CLOCK = [
    "P196.Direct196Nongrowth.FocusedSixIncomingClock0111",
    "P196.Direct196Nongrowth.EarlierFiveAncestryCuts",
    "P196.Direct196Nongrowth.EarlierSixAncestryCuts",
    "P196.Direct196Nongrowth.FocusedTenIncomingDeepCases",
    "P196.Direct196Nongrowth.OlderFiveForcedHistory",
    "P196.Direct196Nongrowth.OldestSixLiftedFork",
    "P196.Direct196Nongrowth.FocusedTenOlderRows",
    "P196.Direct196Nongrowth.FocusedTenSixForkCuts",
    "P196.Direct196Nongrowth.FocusedTenIncomingSixHistories",
    "P196.Direct196Nongrowth.FixedIncomingSevenLiftCuts",
]
CLOCK = [
    "P196.Direct196Nongrowth.FocusedSixGrandparents",
    "P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts",
]
INCOMING = [
    "P196.Direct196Nongrowth.FocusedSixIncomingPrefixes",
    "P196.Direct196Nongrowth.NeighborSixGrandparentCuts",
]
COUNTS = [1]
SUPPORT = [
    "P196.Direct196Nongrowth.OuterOneSupportScalar",
    "P196.Direct196Nongrowth.OuterOneSupportWitness",
    "P196.Direct196Nongrowth.OuterOneSupport",
]
SELECTED = [
    "P196.Direct196Nongrowth.OuterOne17159Fifth",
    "P196.Direct196Nongrowth.Prefix10690Ancestry",
    "P196.Direct196Nongrowth.Prefix17159RemainingAncestry",
    "P196.Direct196Nongrowth.Prefix17159AfterFive",
    "P196.Direct196Nongrowth.Prefix10618Ancestry"
]
GENERIC = [
    "P196.Agent104P620Witness.PrefixInverse",
    "P196.Agent104P620Witness.PrefixCertificate",
    "P196.Agent104P620Witness.ActualPrefix",
]
EXTRA = [
    "P196.Direct196Nongrowth.Prefix1715SamePredecessor",
    "P196.Direct196Nongrowth.NeighborFiveRankCertificate",
    "P196.Direct196Nongrowth.NeighborSixImmediateCuts",
    "P196.Direct196Nongrowth.NeighborSixElevenCuts",
]
TERMINAL_HISTORIES = [
    "P196.Direct196Nongrowth.FocusedElevenIncomingClock0000111",
    "P196.Direct196Nongrowth.FocusedElevenIncomingClock10000111",
    "P196.Direct196Nongrowth.FocusedTenSevenLiftHistory",
    "P196.Direct196Nongrowth.FocusedElevenSevenLiftHistory",
]
TERMINAL = "P196.Direct196Nongrowth.FixedIncomingSevenTerminal"
FINITE_TERMINAL = "P196.Direct196Nongrowth.FixedIncomingSeventhTerminalCuts"
ACTUAL_TERMINAL = "P196.Direct196Nongrowth.FocusedIncomingSeventhTerminalHistories"
DIRECT_NATIVE = SUPPORT + SELECTED + EXTRA + INCOMING + CLOCK + EXTENDED_CLOCK + TERMINAL_HISTORIES + [TERMINAL, FINITE_TERMINAL, ACTUAL_TERMINAL] + ADDITIONAL_ACCEPTED + CONSOLIDATED_ACCEPTED
PREFIX = "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
FOUNDATION = "P196.Foundations.LychrelDigitSums"
BRANCH = "research/serotine91-actual-focused-seventh-cases-verify-20261224"

def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def expected_audit(row):
    if row.get("audit_layout", "batched") == "axioms_first":
        return row["audit_header"] + "\n".join(
            "#print axioms " + name for name in row["endpoints"]) + "\n\n" + \
            "\n".join(row["type_examples"])
    if row.get("audit_layout", "batched") == "interleaved":
        return row["audit_header"] + "\n".join(
            example + "\n#print axioms " + name + "\n"
            for example, name in zip(row["type_examples"], row["endpoints"]))
    return row["audit_header"] + "\n".join(row["type_examples"]) + "\n" + \
        "".join("#print axioms " + name + "\n" for name in row["endpoints"])

def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--packet", type=Path, required=True)
    p.add_argument("--expected-control", required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--prepare-only", action="store_true")
    args = p.parse_args()
    packet = args.packet.resolve()
    if digest(packet / "control.json") != args.expected_control:
        raise ValueError("Control hash mismatch")
    control = json.loads((packet / "control.json").read_text())
    actual = {f.relative_to(packet).as_posix() for f in packet.rglob("*") if f.is_file()}
    if actual != set(control["files"]) | {"control.json"}:
        raise ValueError("Packet member set mismatch")
    for rel, pin in control["files"].items():
        f = packet / rel
        if f.is_symlink() or not f.resolve().is_relative_to(packet):
            raise ValueError("Unsafe packet path")
        if f.stat().st_size != pin["bytes"] or digest(f) != pin["sha256"]:
            raise ValueError("Packet identity mismatch: " + rel)
    if digest(__file__) != control["files"]["focused_seventh_cases_gate.py"]["sha256"]:
        raise ValueError("Driver identity mismatch")
    h = load("r91_ancestry_existing_stage_helper", packet / "successor_gate.py")
    policy = load("r91_ancestry_canonical_policy", packet / "lean_source.py")
    rows = control["modules"]
    h.require([r["module"] for r in rows] == MODULES, "Exact actual eighteen-case target required")
    h.require([row.get("audit_layout", "batched") for row in rows] ==
              ["batched"], "Exact frozen audit layouts required")
    h.require("PENDING" not in repr(control), "All frozen sources and imports are required")
    h.require(set(control["dependencies"]) == {PREFIX, FOUNDATION} | set(GENERIC) | set(DIRECT_NATIVE),
              "Exactly forty-seven copied accepted imports required")
    h.require(all(control["dependencies"][name]["status"] ==
                  "ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT"
                  and "trace_sha256" not in control["dependencies"][name] for name in DIRECT_NATIVE),
              "Accepted direct-native imports need actual receipts, not fabricated traces")
    h.require(all("trace_sha256" in control["dependencies"][name]
                  and "accepted_key" in control["dependencies"][name]
                  for name in {PREFIX, FOUNDATION} | set(GENERIC)),
              "Five unchanged original source/object/trace imports required")
    endpoints = [name for row in rows for name in row["endpoints"]]
    h.require(len(endpoints) == len(set(endpoints)) == 1, "Exactly one endpoint required")
    h.require(control["dependency_compilations"] == control["dependency_replays"] == 0,
              "Old dependencies must not execute")
    sources, audits = {}, {}
    available = set(control["dependencies"])
    for row, count in zip(rows, COUNTS):
        name = row["module"]
        rel = Path("work") / (name.replace(".", "/") + ".lean")
        body = (packet / rel).read_bytes()
        h.require(len(body) == row["source_bytes"] and digest(packet / rel) == row["source_sha256"],
                  "Frozen source identity mismatch: " + name)
        h.validate_source(body, policy, row["imports"])
        h.require(len(row["endpoints"]) == count, "Module endpoint scope differs")
        h.require(len(row["type_examples"]) == count, "Explicit imported type examples required")
        project_imports = {m for m in row["imports"] if m.startswith("P196.")}
        h.require(project_imports <= available, "Forward or missing project dependency")
        sources[name] = body
        audit = packet / row["audit_path"]
        h.require(audit.read_text() == expected_audit(row), "Exact type/axiom audit differs")
        h.require(audit.stat().st_size == row["audit_bytes"] and digest(audit) == row["audit_sha256"],
                  "Frozen imported audit identity differs")
        h.validate_source(audit.read_bytes(), policy, [name])
        h.require(sum(line == "example" or line.startswith("example ") or line.startswith("example:")
                      for line in policy.strip(audit.read_text()).splitlines()) == count,
                  "Literal full intended-type examples required")
        audits[name] = audit.read_bytes()
        available.add(name)
        h.require(not (packet / rel).with_suffix(".olean").exists(), "New object present before execution")
    for name, pin in control["dependencies"].items():
        rel = Path("work") / (name.replace(".", "/") + ".lean")
        identities = [(".lean", "source_sha256"), (".olean", "object_sha256")]
        if "trace_sha256" in pin:
            identities.append((".trace", "trace_sha256"))
        for suffix, key in identities:
            h.require(digest((packet / rel).with_suffix(suffix)) == pin[key],
                      "Old dependency identity mismatch: " + name + suffix)
        sources[name] = (packet / rel).read_bytes()
    todo, closure = MODULES[:], set()
    while todo:
        name = todo.pop()
        if name in closure:
            continue
        h.require(name in sources, "Missing project import: " + name)
        closure.add(name)
        todo.extend(m for m in policy.imports(sources[name].decode()) if m.startswith("P196."))
    h.require(closure == set(sources) and len(closure) == 48, "Exact one-new/forty-seven-old closure differs")
    output = args.output.absolute()
    h.require(not output.exists(), "Each attempt needs a fresh output directory")
    output.mkdir(parents=True, mode=0o700)
    snapshots = {str(packet / "control.json"): args.expected_control}
    accepted = []
    current = None
    module_output = None
    records = []
    try:
        work = output / "work"
        for rel, pin in control["files"].items():
            src = packet / rel
            snapshots[str(src)] = pin["sha256"]
            if rel.startswith("work/"):
                dest = output / rel
                dest.parent.mkdir(parents=True, exist_ok=True)
                if dest.suffix in {".olean", ".trace"}:
                    try:
                        os.link(src, dest)
                    except OSError:
                        shutil.copyfile(src, dest)
                else:
                    shutil.copyfile(src, dest)
                snapshots[str(dest)] = pin["sha256"]
        h.save(output / "control.json", control)
        if args.prepare_only:
            h.save(output / "result.json", {
                "status": "PREPARED_ONLY", "modules": MODULES, "endpoints": endpoints,
                "native_processes": 0, "accepted_modules": [],
            })
            return 0
        h.require(os.environ.get("GITHUB_ACTIONS") == "true"
                  and os.environ.get("GITHUB_REF_NAME") == BRANCH,
                  "Only assigned isolated hosted execution is allowed")
        rt = Path("/workspace/scratch/ffba608bf883/native_runtime")
        args.compiler = rt / "runtime/toolchain/bin/lean"
        args.checker = rt / "runtime/checker/.lake/build/bin/lean4checker"
        args.runtime_receipt = rt / "export_evidence/export_receipt.json"
        h.validate_runtime(args, control)
        compiler, checker = str(args.compiler), str(args.checker)
        env = dict(os.environ, PATH=str(args.compiler.parent) + os.pathsep + os.environ.get("PATH", ""),
                   LEAN_PATH=str(work), LEAN_NUM_THREADS="1")
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
        for index, row in enumerate(rows):
            records = []
            current = row["module"]
            module_output = output / "modules" / ("%02d-" % index + current.split(".")[-1])
            module_output.mkdir(parents=True)
            (module_output / "evidence").mkdir()
            source = work / (current.replace(".", "/") + ".lean")
            obj = source.with_suffix(".olean")
            audit = module_output / "ImportedAudit.lean"
            audit.write_bytes(audits[current])
            snapshots[str(audit)] = digest(audit)
            h.require(not obj.exists(), "New target object must be absent")
            reuse = {
                "original_dependencies": control["dependencies"],
                "accepted_prior_targets": [
                    {"module": item["module"], "source_sha256": item["source_sha256"],
                     "object_sha256": item["object_sha256"],
                     "result_sha256": item["result_sha256"]}
                    for item in accepted
                ],
                "dependency_compilations": 0, "dependency_replays": 0,
            }
            h.save(module_output / "evidence/dependency-reuse.json", reuse)
            snapshots[str(module_output / "evidence/dependency-reuse.json")] = digest(
                module_output / "evidence/dependency-reuse.json")
            h.save(module_output / "evidence/control.json", row)
            stage_args = argparse.Namespace(**vars(args))
            stage_args.output = module_output
            records = []
            before = h.NATIVE_PROCESSES
            records.append(h.run_stage("compile",
                [compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(source)],
                work, stage_args, env, source, obj, audit, snapshots))
            h.require(obj.is_file(), "Compilation produced no object")
            object_hash = digest(obj)
            snapshots[str(obj)] = object_hash
            records.append(h.run_stage("replay", [checker, "-v", current],
                work, stage_args, env, source, obj, audit, snapshots))
            records.append(h.run_stage("audit", [compiler, "-DwarningAsError=true", "-j1", str(audit)],
                work, stage_args, env, source, obj, audit, snapshots))
            axioms = h.parse_axioms((module_output / "evidence/audit.log").read_text(), row["endpoints"])
            h.require(digest(obj) == object_hash, "Target object changed between proof stages")
            h.check_snapshots(snapshots)
            h.validate_runtime(args, control)
            result = {
                "status": "STRICT_COMPILE_SAME_OBJECT_REPLAY_IMPORTED_TYPE_AXIOM_AUDIT_PASS",
                "module": current, "source_sha256": digest(source), "object_sha256": object_hash,
                "control_sha256": args.expected_control, "driver_sha256": digest(__file__),
                "original_source_commit": row["original_source_commit"],
                "source_commit": os.environ.get("GITHUB_SHA"),
                "workflow_run": os.environ.get("GITHUB_RUN_ID"),
                "records": records, "endpoints": row["endpoints"], "axioms": axioms,
                "explicit_type_examples": row["type_examples"], "audit_sha256": digest(audit),
                "full_type_examples": len(row["type_examples"]), "object_bytes": obj.stat().st_size,
                "native_processes": h.NATIVE_PROCESSES - before,
                "dependency_compilations": 0, "dependency_replays": 0,
                "scope": "For the SAME supplied canonical actual196 current row with width at least six, the original 0001000 carry clock, a palindrome at time t+7, and explicit membership in the five listed current six-prefixes imply membership of the current seven-prefix in the exact eighteen listed words. No age or first-hit premise, new canonical witness, broader future-case coverage, or global P196 verdict is added.",
            }
            h.require(result["native_processes"] == 3, "Exactly three stages for this target required")
            h.save(module_output / "result.json", result)
            item = dict(result)
            item["result_path"] = (module_output / "result.json").relative_to(output).as_posix()
            item["result_sha256"] = digest(module_output / "result.json")
            accepted.append(item)
            h.save(output / "progress.json", {
                "status": "IN_PROGRESS" if index < len(rows) - 1 else "ALL_MODULES_ACCEPTED",
                "accepted_modules": accepted, "next_module": MODULES[index + 1] if index + 1 < len(rows) else None,
                "native_processes": h.NATIVE_PROCESSES,
            })
            current = None
            module_output = None
        h.require(h.NATIVE_PROCESSES == 3, "Exactly three new native proof stages required")
        h.save(output / "result.json", {
            "status": "ONE_MODULE_ONE_ENDPOINT_PASS",
            "source_commit": os.environ.get("GITHUB_SHA"),
            "workflow_run": os.environ.get("GITHUB_RUN_ID"),
            "accepted_modules": accepted, "endpoints": endpoints,
            "native_processes": h.NATIVE_PROCESSES, "dependency_compilations": 0, "dependency_replays": 0,
            "endpoint_groups": {"actual_same_current_eighteen_cases": endpoints},
            "scope": "For the SAME supplied canonical actual196 current row with width at least six, the original 0001000 carry clock, a palindrome at time t+7, and explicit membership in the five listed current six-prefixes imply membership of the current seven-prefix in the exact eighteen listed words. No age or first-hit premise, new canonical witness, broader future-case coverage, or global P196 verdict is added.",
        })
        print(json.dumps({"status": "ONE_MODULE_ONE_ENDPOINT_PASS", "native_processes": 3}))
        return 0
    except Exception as error:
        if module_output is not None:
            h.save(module_output / "result.json", {
                "status": "FAILED", "module": current, "error": repr(error), "completed_records": records,
                "native_processes_total": h.NATIVE_PROCESSES,
                "source_commit": os.environ.get("GITHUB_SHA"),
                "workflow_run": os.environ.get("GITHUB_RUN_ID"),
            })
        h.save(output / "result.json", {
            "status": "FAILED", "error": repr(error), "failed_module": current,
            "accepted_modules": accepted, "native_processes": h.NATIVE_PROCESSES,
            "source_commit": os.environ.get("GITHUB_SHA"),
            "workflow_run": os.environ.get("GITHUB_RUN_ID"),
            "scope": "Only separately completed module results retain acceptance",
        })
        raise

if __name__ == "__main__":
    sys.exit(main())
