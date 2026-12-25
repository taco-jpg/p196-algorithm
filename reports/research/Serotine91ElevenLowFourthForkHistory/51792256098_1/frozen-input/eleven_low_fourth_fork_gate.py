#!/usr/bin/env python3
"""Finish three low-fourth fork endpoints with one new audit and two immutable completed stages."""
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
MODULES = ["P196.Direct196Nongrowth.ElevenLowFourthForkHistory"]
GROWTH = "P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts"
EARLIER_FIVE = "P196.Direct196Nongrowth.EarlierFiveAncestryCuts"
LOW_FOURTH = "P196.Direct196Nongrowth.ElevenLowFourthRankCuts"
COUNTS = [3]
GENERIC = [
    "P196.Agent104P620Witness.PrefixInverse",
    "P196.Agent104P620Witness.PrefixCertificate",
    "P196.Agent104P620Witness.ActualPrefix"
]
FOUNDATION = "P196.Foundations.LychrelDigitSums"
PREFIX = "P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction"
BRANCH = "research/serotine91-eleven-low-fourth-fork-history-verify-20261224"
GROUPS = ["eleven_low_fourth_fork_history"]
SCOPES = [
    "Seven complete saved predecessor rows preserve four correlated first-step pairs and thirteen retained second-step pairs. At age at least one, the SAME supplied first predecessor has outer8, carry0 and equal width. At positive-seed age at least eight, the accepted87 rank certificate excludes two sources at the SAME predecessor age at least seven; the second fork retains both outer4/no-growth alternatives and outer17/growth alternatives with exact widths. Both physical endpoints preserve supplied canonical rows and width at least six. No unconditional actual196 endpoint, new inverse or orbit query, or old native execution.",
]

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

def validate_terminal_reuse(packet, control, h):
    """Read-only validation of two completed stages from the immutable failed run."""
    spec = control["terminal_stage_reuse"]
    h.require(spec["schema"] == "p196-r91-terminal-completed-stages-reuse-v1"
              and spec["module"] == MODULES[0] and spec["reused_stages"] == ["compile", "replay"]
              and spec["new_native_stages"] == 1, "Exact low-fourth partial-stage reuse required")
    history = packet / "provenance/terminal-stage-reuse"
    required = {"source.lean", "object.olean", "old-audit.lean", "compile.json", "compile.log",
                "replay.json", "replay.log", "failed-audit.json", "failed-audit.log",
                "dependency-reuse.json", "module-result.json", "run-result.json",
                "control.json", "runtime-receipt.json", "publication-manifest.json", "module-control.json"}
    h.require(set(spec["files"]) == required, "Exact historical file set required")
    for name, pin in spec["files"].items():
        path = history / name
        h.require(pin["commit"] == spec["carrier_commit"] and pin["encoding"] == "raw"
                  and pin["path"].startswith(spec["publication_root"] + "/")
                  and path.is_file() and not path.is_symlink()
                  and path.stat().st_size == pin["bytes"] and digest(path) == pin["sha256"],
                  "Historical bytes or carrier differ: " + name)
    read = lambda name: json.loads((history / name).read_text())
    publication = read("publication-manifest.json")
    h.require(publication["status"] == "FAILED" and publication["accepted_modules"] == []
              and publication["accepted_endpoints"] == []
              and publication["source_commit"] == spec["source_commit"]
              and publication["workflow_run"] == spec["workflow_run"],
              "Original failed publication differs")
    for name, pin in spec["files"].items():
        if name != "publication-manifest.json":
            rel = pin["path"][len(spec["publication_root"]) + 1:]
            h.require(publication["files"][rel] == {"bytes": pin["bytes"], "sha256": pin["sha256"]},
                      "Historical publication member binding differs")
    original = read("control.json")
    h.require(digest(history / "control.json") == spec["original_control_sha256"]
              and original["dependencies"] == control["dependencies"]
              and all(original[k] == control[k] for k in ["toolchain", "checker_commit", "runtime"]),
              "Original control/runtime/dependency identity differs")
    row, old_row = control["modules"][0], original["modules"][0]
    h.require(all(row[k] == old_row[k] for k in
                  ["module", "source_sha256", "source_bytes", "original_source_commit", "imports", "endpoints"]),
              "Low-fourth source or statement inventory drift")
    h.require(digest(history / "source.lean") == row["source_sha256"] == spec["source_sha256"]
              and (history / "source.lean").stat().st_size == row["source_bytes"]
              and digest(history / "object.olean") == spec["object_sha256"]
              and (history / "object.olean").stat().st_size == spec["object_bytes"],
              "Original low-fourth source/object differs")
    old_audit = (history / "old-audit.lean").read_text()
    h.require(old_audit == expected_audit(old_row)
              and digest(history / "old-audit.lean") == spec["original_audit_sha256"],
              "Original audit source differs")
    renamed = old_audit
    old_name = "EarlierFiveAncestryCuts.shortWidthConflict"
    new_name = "P196.Direct196Nongrowth.EarlierFiveAncestryCuts.shortWidthConflict"
    h.require(renamed.count(old_name) == 2, "Exact two low-fourth audit qualifications required")
    renamed = renamed.replace(old_name, new_name)
    h.require(renamed == expected_audit(row)
              and (packet / row["audit_path"]).read_text() == renamed
              and digest(packet / row["audit_path"]) == spec["corrected_audit_sha256"],
              "Corrected audit is not the exact two-occurrence qualification repair")
    h.require(read("module-control.json") == old_row,
              "Original module control differs from the full prepared control")
    dependency = read("dependency-reuse.json")
    h.require(dependency["original_dependencies"] == control["dependencies"]
              and dependency["accepted_prior_targets"] == []
              and dependency["dependency_compilations"] == dependency["dependency_replays"] == 0,
              "Original low-fourth dependency reuse differs")
    runtime = read("runtime-receipt.json")
    h.require(runtime["status"] == "EXACT_ACCEPTED_RUNTIME_HYDRATED_NO_NATIVE_LAUNCH"
              and runtime["native_processes_launched"] == 0
              and all(runtime[k] == control["runtime"][k] for k in
                      ["manifest_sha256", "export_receipt_sha256"]),
              "Original accepted runtime hydration differs")
    records = [read("compile.json"), read("replay.json")]
    old_work = Path(records[0]["cwd"])
    lean = old_work / (MODULES[0].replace(".", "/") + ".lean")
    obj = lean.with_suffix(".olean")
    compiler = "/workspace/scratch/ffba608bf883/native_runtime/runtime/toolchain/bin/lean"
    checker = "/workspace/scratch/ffba608bf883/native_runtime/runtime/checker/.lake/build/bin/lean4checker"
    commands = [[compiler, "-DwarningAsError=true", "-j1", "-o", str(obj), str(lean)],
                [checker, "-v", MODULES[0]]]
    for stage, command, record in zip(["compile", "replay"], commands, records):
        h.require(record["stage"] == stage and record["command"] == command
                  and record["status"] == "PASS" and record["exit_code"] == 0
                  and record["cwd"] == record["LEAN_PATH"] == str(old_work)
                  and record["LEAN_NUM_THREADS"] == "1" and record["limits"] == h.LIMITS
                  and record["source_sha256"] == spec["source_sha256"]
                  and record["object_sha256"] == spec["object_sha256"]
                  and record["object_bytes"] == spec["object_bytes"]
                  and record["audit_source_sha256"] == spec["original_audit_sha256"]
                  and record["dependency_reuse_sha256"] == digest(history / "dependency-reuse.json")
                  and record["log_sha256"] == digest(history / (stage + ".log")),
                  "Original completed stage binding differs: " + stage)
    h.require(records[1]["input_object_sha256"] == spec["object_sha256"],
              "Original replay input object differs")
    failed = read("failed-audit.json")
    h.require(failed["stage"] == "audit" and failed["status"] == "FAIL" and failed["exit_code"] == 1
              and failed["source_sha256"] == spec["source_sha256"]
              and failed["input_object_sha256"] == failed["object_sha256"] == spec["object_sha256"]
              and failed["audit_source_sha256"] == spec["original_audit_sha256"]
              and failed["log_sha256"] == digest(history / "failed-audit.log"),
              "Original failed audit was not retained")
    module_result, run_result = read("module-result.json"), read("run-result.json")
    for result in [module_result, run_result]:
        h.require(result["status"] == "FAILED" and result["source_commit"] == spec["source_commit"]
                  and str(result["workflow_run"]) == str(spec["workflow_run"]),
                  "Original failed run identity differs")
    h.require(module_result["module"] == MODULES[0] and module_result["completed_records"] == records
              and module_result["native_processes_total"] == 3
              and run_result["failed_module"] == MODULES[0] and run_result["accepted_modules"] == []
              and run_result["native_processes"] == 3, "Original partial completion differs")
    return records


def stage_origins(module, control, source_commit, workflow_run, audit_hash):
    origins = {stage: {"kind": "current-run", "source_commit": source_commit,
                       "workflow_run": str(workflow_run), "audit_source_sha256": audit_hash}
               for stage in ["compile", "replay", "audit"]}
    if module == MODULES[0]:
        spec = control["terminal_stage_reuse"]
        for stage in ["compile", "replay"]:
            origins[stage] = {"kind": "reused-completed-stage",
                              "source_commit": spec["source_commit"],
                              "workflow_run": str(spec["workflow_run"]),
                              "control_sha256": spec["original_control_sha256"],
                              "audit_source_sha256": spec["original_audit_sha256"],
                              "receipt": spec["files"][stage + ".json"],
                              "log": spec["files"][stage + ".log"]}
    return origins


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
    if digest(__file__) != control["files"]["eleven_low_fourth_fork_gate.py"]["sha256"]:
        raise ValueError("Driver identity mismatch")
    h = load("r91_ancestry_existing_stage_helper", packet / "successor_gate.py")
    policy = load("r91_ancestry_canonical_policy", packet / "lean_source.py")
    rows = control["modules"]
    h.require([r["module"] for r in rows] == MODULES, "Exactly the frozen low-fourth fork history target required")
    h.require([row.get("audit_layout", "batched") for row in rows] ==
              ["batched"], "Exact frozen audit layout required")
    h.require("PENDING" not in repr(control), "All frozen sources and imports are required")
    h.require(set(control["dependencies"]) == {FOUNDATION, PREFIX, GROWTH, EARLIER_FIVE, LOW_FOURTH} | set(GENERIC),
              "Exactly eight staged original accepted modules required")
    h.require(all("trace_sha256" in pin and "accepted_key" in pin
                  for name, pin in control["dependencies"].items() if name not in {GROWTH, EARLIER_FIVE, LOW_FOURTH}),
              "Original accepted source/object/trace triples and canonical keys required")
    h.require(all(control["dependencies"][name]["status"] ==
                  "ACCEPTED_NATIVE_COMPILE_REPLAY_TYPE_AXIOM_AUDIT"
                  for name in [GROWTH, EARLIER_FIVE, LOW_FOURTH]),
              "Genuine original Growth, EarlierFive and LowFourth native acceptances required")
    endpoints = [name for row in rows for name in row["endpoints"]]
    h.require(len(endpoints) == len(set(endpoints)) == 3, "Exactly three distinct endpoints required")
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
        h.require((packet / rel).with_suffix(".olean").is_file()
                  and digest((packet / rel).with_suffix(".olean")) == control["terminal_stage_reuse"]["object_sha256"],
                  "Exact original target object required before the new audit")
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
    h.require(closure == set(sources) == set(MODULES) | {FOUNDATION, PREFIX, GROWTH, EARLIER_FIVE, LOW_FOURTH} | set(GENERIC)
              and len(closure) == 9, "Exact one-new/eight-old reachable closure differs")
    terminal_records = validate_terminal_reuse(packet, control, h)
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
            h.require(obj.is_file() and digest(obj) == control["terminal_stage_reuse"]["object_sha256"],
                      "Restored original terminal object differs")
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
            records = list(terminal_records)
            for stage in ["compile", "replay"]:
                for suffix in [".json", ".log"]:
                    historical = packet / "provenance/terminal-stage-reuse" / (stage + suffix)
                    destination = module_output / "evidence" / (stage + suffix)
                    shutil.copyfile(historical, destination)
                    snapshots[str(destination)] = digest(historical)
            object_hash = digest(obj)
            snapshots[str(obj)] = object_hash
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
                "reused_stage_count": 2, "logical_stage_count": 3,
                "stage_origins": stage_origins(current, control, os.environ.get("GITHUB_SHA"),
                                               os.environ.get("GITHUB_RUN_ID"), digest(audit)),
                "dependency_compilations": 0, "dependency_replays": 0,
                "scope": SCOPES[index], "mathematical_group": GROUPS[index],
            }
            h.require(result["native_processes"] == 1, "Exactly one new audit for this target required")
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
        h.require(h.NATIVE_PROCESSES == 1, "Exactly one new native audit required")
        h.save(output / "result.json", {
            "status": "ONE_MODULE_THREE_ENDPOINTS_PASS",
            "source_commit": os.environ.get("GITHUB_SHA"),
            "workflow_run": os.environ.get("GITHUB_RUN_ID"),
            "accepted_modules": accepted, "endpoints": endpoints,
            "native_processes": h.NATIVE_PROCESSES, "reused_stage_count": 2, "logical_stage_count": 3,
            "dependency_compilations": 0, "dependency_replays": 0,
            "endpoint_groups": {group: row["endpoints"] for group, row in zip(GROUPS, rows)},
            "scope": "Seven complete saved predecessor rows preserve four correlated first-step pairs and thirteen retained second-step pairs. At age at least one, the SAME supplied first predecessor has outer8, carry0 and equal width. At positive-seed age at least eight, the accepted87 rank certificate excludes two sources at the SAME predecessor age at least seven; the second fork retains both outer4/no-growth alternatives and outer17/growth alternatives with exact widths. Both physical endpoints preserve supplied canonical rows and width at least six. No unconditional actual196 endpoint, new inverse or orbit query, or old native execution.",
        })
        print(json.dumps({"status": "ONE_MODULE_THREE_ENDPOINTS_PASS", "native_processes": 1,
                          "reused_stage_count": 2, "logical_stage_count": 3}))
        return 0
    except Exception as error:
        if module_output is not None:
            h.save(module_output / "result.json", {
                "status": "FAILED", "module": current, "error": repr(error), "completed_records": records,
                "native_processes_total": h.NATIVE_PROCESSES,
                "reused_stage_count": min(2, len(records)),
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
