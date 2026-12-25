#!/usr/bin/env python3
"""Verify the exact reviewed Q16 module closure with no old proof execution."""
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
MODULES = ["P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh", "P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts", "P196.Direct196Nongrowth.ElevenSixFourteenFutureNinthCuts", "P196.Direct196Nongrowth.ElevenSixFourteenFutureTenthCuts", "P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport", "P196.Direct196Nongrowth.ElevenSixFourteenFutureEleventhExits", "P196.Direct196Nongrowth.ElevenSixFourteenQSixteenTailAttachment", "P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveExit", "P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveContinuation", "P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveTwoExclusion", "P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourTwelve", "P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourThirteen", "P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineThirteen", "P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveWidth", "P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourNineThirteen", "P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourNineFourteen", "P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineFirstExit", "P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineWidthThirtyOne"]
FORK_PARENTS = ["P196.Direct196Nongrowth.ActualElevenTwoRankRefinedClock00111","P196.Direct196Nongrowth.OldestFiveIncomingFork","P196.Direct196Nongrowth.ElevenOlderIncomingBranches"]
OLDER_FIVE = "P196.Direct196Nongrowth.OlderFiveForcedHistory"
TWO_RANK_PARENTS = ["P196.Direct196Nongrowth.ActualElevenRefinedClock00111","P196.Direct196Nongrowth.ElevenOlderTwoRankCuts"]
REFINEMENT_PARENTS = ["P196.Direct196Nongrowth.ActualElevenFifthIncomingClock00111",
                      "P196.Direct196Nongrowth.ElevenOlderSixRankCuts"]
CLOCK_PARENTS = ["P196.Direct196Nongrowth.ActualElevenFifthIncomingClock0111",
                 "P196.Direct196Nongrowth.ElevenOuterEighteenTwoNongrowth"]
THIRD_GROWTH = "P196.Direct196Nongrowth.ActualElevenFifthThirdGrowth"
GROWTH = "P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts"
EARLIER_FIVE = "P196.Direct196Nongrowth.EarlierFiveAncestryCuts"
RANK = "P196.Direct196Nongrowth.NeighborFiveRankCertificate"
COUNTS = [3, 2, 1, 2, 1, 3, 1, 2, 1, 1, 1, 1, 1, 1, 1, 1, 2, 1]
GENERIC = [
    "P196.Agent104P620Witness.PrefixInverse",
    "P196.Agent104P620Witness.PrefixCertificate",
    "P196.Agent104P620Witness.ActualPrefix"
]
FOUNDATION = "P196.Foundations.LychrelDigitSums"
PREFIX = "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
BRANCH = "research/serotine91-q16-reviewed-closure-verify-20261224"
GROUPS = ["q16_batch_ElevenSixFourteenIncomingEleventh", "q16_batch_ElevenSixFourteenFutureEighthCuts", "q16_batch_ElevenSixFourteenFutureNinthCuts", "q16_batch_ElevenSixFourteenFutureTenthCuts", "q16_batch_ElevenSixFourteenReflectedExitTransport", "q16_batch_ElevenSixFourteenFutureEleventhExits", "q16_batch_ElevenSixFourteenQSixteenTailAttachment", "q16_batch_ElevenSixFourteenIncomingFiveExit", "q16_batch_ElevenSixFourteenQSixteenFiveContinuation", "q16_batch_ElevenSixFourteenQSixteenFiveTwoExclusion", "q16_batch_ElevenSixFourteenQSixteenFiveFourTwelve", "q16_batch_ElevenSixFourteenIncomingFiveFourThirteen", "q16_batch_ElevenSixFourteenQSixteenFiveFourNineThirteen", "q16_batch_ElevenSixFourteenQSixteenFiveWidth", "q16_batch_ElevenSixFourteenIncomingFiveFourNineThirteen", "q16_batch_ElevenSixFourteenIncomingFiveFourNineFourteen", "q16_batch_ElevenSixFourteenQSixteenFiveFourNineFirstExit", "q16_batch_ElevenSixFourteenQSixteenFiveFourNineWidthThirtyOne"]
SCOPES = ["Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenIncomingEleventh; 3 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts; 2 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenFutureNinthCuts; 1 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenFutureTenthCuts; 2 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport; 1 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenFutureEleventhExits; 3 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenQSixteenTailAttachment; 1 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveExit; 2 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveContinuation; 1 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveTwoExclusion; 1 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourTwelve; 1 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourThirteen; 1 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineThirteen; 1 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveWidth; 1 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourNineThirteen; 1 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenIncomingFiveFourNineFourteen; 1 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineFirstExit; 2 complete endpoint(s), with only its stated public premises.", "Frozen source/API/type audit for P196.Direct196Nongrowth.ElevenSixFourteenQSixteenFiveFourNineWidthThirtyOne; 1 complete endpoint(s), with only its stated public premises."]

SELECTED = [
    "P196.Direct196Nongrowth.OuterOne17159Fifth",
    "P196.Direct196Nongrowth.Prefix10690Ancestry",
    "P196.Direct196Nongrowth.Prefix17159RemainingAncestry",
    "P196.Direct196Nongrowth.Prefix17159AfterFive",
    "P196.Direct196Nongrowth.Prefix10618Ancestry",
    "P196.Direct196Nongrowth.Prefix1715SamePredecessor"
]
SUPPORT = ["P196.Direct196Nongrowth.OuterOneSupportScalar",
           "P196.Direct196Nongrowth.OuterOneSupportWitness",
           "P196.Direct196Nongrowth.OuterOneSupport"]
RECENT = [
    "P196.Direct196Nongrowth.ElevenFifthSamePredecessors",
    "P196.Direct196Nongrowth.ElevenGrandparentGrowth",
]
ADDED_NATIVE = ["P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh", "P196.Direct196Nongrowth.ElevenIncomingSixthCorridor", "P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut", "P196.Direct196Nongrowth.ElevenSixFourteenCoupledPrefix", "P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling", "P196.Direct196Nongrowth.Q1127161714FourStepObstruction", "P196.Direct196Nongrowth.ElevenSixFourteenSeventhPalindrome"]
ADDED_BATCH = ["P196.Direct196Nongrowth.ElevenSixFourteenFutureSeventhCuts", "P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth", "P196.Direct196Nongrowth.ElevenSixFourteenIncomingNinth", "P196.Direct196Nongrowth.ElevenSixFourteenIncomingTenth", "P196.Direct196Nongrowth.Q1127161716NineTailCut", "P196.Direct196Nongrowth.Q1127161716NineTailStep", "P196.Direct196Nongrowth.Q1127161716FourTailStep", "P196.Direct196Nongrowth.Q1127161716MirroredNineTailStep"]
DIRECT_NATIVE = SUPPORT + SELECTED + [GROWTH, EARLIER_FIVE, RANK, THIRD_GROWTH] + RECENT + ADDED_NATIVE + ADDED_BATCH

def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def expected_audit(row):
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
    if digest(__file__) != control["files"]["q16_reviewed_closure_gate.py"]["sha256"]:
        raise ValueError("Driver identity mismatch")
    h = load("r91_ancestry_existing_stage_helper", packet / "successor_gate.py")
    policy = load("r91_ancestry_canonical_policy", packet / "lean_source.py")
    rows = control["modules"]
    h.require([r["module"] for r in rows] == MODULES, "Exact reviewed Q16 module order required")
    h.require([row.get("audit_layout", "batched") for row in rows] ==
              ["batched"] * 18, "Exact frozen audit layouts required")
    h.require("PENDING" not in repr(control), "All frozen sources and imports are required")
    h.require(set(control["dependencies"]) == {FOUNDATION, PREFIX} | set(GENERIC + DIRECT_NATIVE)
              and len(control["dependencies"]) == 35,
              "Exactly thirty-five staged original accepted modules required")
    h.require(all("trace_sha256" in pin and "accepted_key" in pin
                  for name, pin in control["dependencies"].items() if name not in DIRECT_NATIVE),
              "Original accepted source/object/trace triples and canonical keys required")
    h.require(all(control["dependencies"][name]["status"] ==
                  "ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT" for name in DIRECT_NATIVE),
              "Genuine original selected native acceptances required")
    endpoints = [name for row in rows for name in row["endpoints"]]
    h.require(len(endpoints) == len(set(endpoints)) == 26, "Exactly twenty-six distinct endpoints required")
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
    h.require(closure == set(sources) == set(MODULES) | {FOUNDATION, PREFIX} | set(GENERIC + DIRECT_NATIVE)
              and len(closure) == 53, "Exact eighteen-new/thirty-five-old reachable closure differs")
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
                "scope": SCOPES[index], "mathematical_group": GROUPS[index],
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
        h.require(h.NATIVE_PROCESSES == 54, "Exactly fifty-four new native proof stages required")
        h.save(output / "result.json", {
            "status": "EIGHTEEN_MODULES_TWENTY_SIX_ENDPOINTS_PASS",
            "source_commit": os.environ.get("GITHUB_SHA"),
            "workflow_run": os.environ.get("GITHUB_RUN_ID"),
            "accepted_modules": accepted, "endpoints": endpoints,
            "native_processes": h.NATIVE_PROCESSES, "dependency_compilations": 0, "dependency_replays": 0,
            "endpoint_groups": {group: row["endpoints"] for group, row in zip(GROUPS, rows)},
            "scope": "Eighteen reviewed modules in exact topological order, with twenty-six complete imported types and fifty-four new proof stages. Reuse thirty-five exact accepted original modules with zero old compilation or replay. The original thirteen-module Q16 actual closure is retained, followed by FiveWidth, the two reviewed incoming descendants, FirstExit and WidthThirtyOne. IncomingTenth and Mirrored R1 are separately accepted external prerequisites, never new batch jobs. Every partial outcome retains the exact accepted-prefix hashes; no later target may bypass a failed predecessor.",
        })
        print(json.dumps({"status": "EIGHTEEN_MODULES_TWENTY_SIX_ENDPOINTS_PASS", "native_processes": 54}))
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
