#!/usr/bin/env python3
"""Verify five new source-reviewed generic modules with exact accepted Foundation and no old proof execution."""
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
MODULES = ['P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveExclusion', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance', 'P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance']
COUNTS = [1, 1, 2, 2, 2]
AUDIT_PRINT_NAMES = [['P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen.physical_all_back_one_upper_sixteen'], ['P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveExclusion.physical_six_incoming_twelve_exit_impossible'], ['P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance.physical_low_one_one_zero_lower_eight', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance.physical_mirrored_fourteen_advance'], ['P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero.actual_reflected_one_zero_following', 'P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero.physical_five_repeat_zero_following'], ['P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance.physical_low_zero_one_one_lower_two', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance.physical_mirrored_thirteen_advance']]
FOUNDATION = "P196.Foundations.LychrelDigitSums"
FOUNDATION_IDENTITY = {"source_sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","object_sha256":"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4","trace_sha256":"9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea","accepted_key":"24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"}
BRANCH = "research/serotine91-mirrored-generic-five-verify-20261224"
SOURCE_AUTHORITIES = {'P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen': {'packet_blob': '6307b4eda7d0aba1fa5bd62fcb13dc608d062964', 'review_blob': '69f1ad3c1401291abbfac60281e910b4789ff9de'}, 'P196.Direct196Nongrowth.ElevenFiveFourMirroredTwelveExclusion': {'packet_blob': 'b10252db9f390d426d80afc13795f68cccf4290b', 'review_blob': '9de187a2d06f78e1666f6a4995f0e079cfa57a5a'}, 'P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance': {'packet_blob': '70a5dcaac5e5b28ac1c30ef15aec2e37f44df0ca', 'review_blob': '6d4fc3b64ef83d712a363f5902553df20056fcc7'}, 'P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero': {'packet_blob': '07c30409b9e0c658643645cca7d9a8386204ba0a', 'review_blob': '7b7cf96b0ccc96171cdf96831d0c1d976e5faabc'}, 'P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance': {'packet_blob': '0710f4148c3a0fb4bc31ef61ff4fe93baa7420ce', 'review_blob': '81bcba404a6998b9a26768c93a21e5c47d77f3ee'}}
GROUPS = ['five_four_mirrored_upper_sixteen1', 'five_four_mirrored_twelve_exclusion1', 'five_four_mirrored_fourteen_advance2', 'five_four_five_repeat_zero2', 'five_four_mirrored_thirteen_advance2']
SCOPES = ['New ElevenFiveFourMirroredUpperSixteen full1, fixed original-run order, exact accepted Foundation copied with zero old native; only previously accepted same-run objects may satisfy its declared imports.', 'New ElevenFiveFourMirroredTwelveExclusion full1, fixed original-run order, exact accepted Foundation copied with zero old native; only previously accepted same-run objects may satisfy its declared imports.', 'New ElevenFiveFourMirroredFourteenAdvance full2, fixed original-run order, exact accepted Foundation copied with zero old native; only previously accepted same-run objects may satisfy its declared imports.', 'New ElevenFiveFourFiveRepeatZero full2, fixed original-run order, exact accepted Foundation copied with zero old native; only previously accepted same-run objects may satisfy its declared imports.', 'New ElevenFiveFourMirroredThirteenAdvance full2, fixed original-run order, exact accepted Foundation copied with zero old native; only previously accepted same-run objects may satisfy its declared imports.']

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
        "".join("#print axioms " + name + "\n" for name in row["audit_print_names"])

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
    if digest(__file__) != control["files"]["mirrored_generic_five_gate.py"]["sha256"]:
        raise ValueError("Driver identity mismatch")
    h = load("r91_ancestry_existing_stage_helper", packet / "successor_gate.py")
    policy = load("r91_ancestry_canonical_policy", packet / "lean_source.py")
    rows = control["modules"]
    h.require([r["module"] for r in rows] == MODULES, "Exactly the five source-reviewed generic modules required")
    h.require([row.get("audit_layout", "batched") for row in rows] ==
              ["batched"] * 5, "Exact frozen audit layouts required")
    h.require("PENDING" not in repr(control), "All frozen sources and imports are required")
    h.require(control["schema"] == "p196-r91-mirrored-generic-five-control-v1",
              "Exact new control schema required")
    h.require(set(control["dependencies"]) == {FOUNDATION}
              and len(control["dependencies"]) == 1,
              "Only the exact accepted Foundation may be staged")
    h.require(control["dependencies"][FOUNDATION] == FOUNDATION_IDENTITY,
              "Accepted Foundation source/object/trace/key differs")
    h.require(control["status"] == "READY_WITH_EXACT_ACCEPTED_FOUNDATION", "Exact ready scope required")
    h.require(set(control["source_origins"]) == set(MODULES), "All five immutable source authorities required")
    h.require([row["audit_print_names"] for row in rows] == AUDIT_PRINT_NAMES,
              "Exact source-reviewed audit print spellings required")
    for name in MODULES:
        h.require(all(control["source_origins"][name][key] == value
                      for key, value in SOURCE_AUTHORITIES[name].items()),
                  "Exact immutable source packet and complete independent endpoint review required")
    h.require(h.NATIVE_PROCESSES == 0, "Data validation cannot execute native proofs")
    endpoints = [name for row in rows for name in row["endpoints"]]
    h.require(len(endpoints) == len(set(endpoints)) == 8, "Exactly eight distinct full endpoints required")
    h.require(control["dependency_compilations"] == control["dependency_replays"] == 0,
              "Old dependencies must not execute")
    sources, audits = {}, {}
    available = set(control["dependencies"])
    for row, count in zip(rows, COUNTS):
        name = row["module"]
        h.require(row["source_origin"] == control["source_origins"][name]
                  and row["original_source_commit"] is None,
                  "Source authority is the exact immutable blob packet, not an invented commit")
        rel = Path("work") / (name.replace(".", "/") + ".lean")
        body = (packet / rel).read_bytes()
        h.require(len(body) == row["source_bytes"] and digest(packet / rel) == row["source_sha256"],
                  "Frozen source identity mismatch: " + name)
        h.validate_source(body, policy, row["imports"])
        h.require(len(row["endpoints"]) == count, "Module endpoint scope differs")
        for printed, endpoint in zip(row["audit_print_names"], row["endpoints"]):
            h.require(printed == endpoint or
                      (endpoint == "P196.Direct196Nongrowth." + printed and
                       "\nopen P196.Direct196Nongrowth\n" in row["audit_header"]),
                      "Original audit print name resolves to a different endpoint")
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
    h.require(closure == set(sources) == set(MODULES) | {FOUNDATION}
              and len(closure) == 6, "Exact five-new/one-old reachable closure differs")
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
                "original_source_packet_blob": row["source_origin"]["packet_blob"],
                "independent_source_review_blob": row["source_origin"]["review_blob"],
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
        h.require(h.NATIVE_PROCESSES == 15, "Exactly fifteen new native proof stages required")
        h.save(output / "result.json", {
            "status": "FIVE_MODULES_EIGHT_ENDPOINTS_PASS",
            "source_commit": os.environ.get("GITHUB_SHA"),
            "workflow_run": os.environ.get("GITHUB_RUN_ID"),
            "accepted_modules": accepted, "endpoints": endpoints,
            "native_processes": h.NATIVE_PROCESSES, "dependency_compilations": 0, "dependency_replays": 0,
            "endpoint_groups": {group: row["endpoints"] for group, row in zip(GROUPS, rows)},
            "scope": "Five new source-reviewed generic modules in fixed order, eight complete endpoint audits and fifteen new proof stages. Only exact accepted Foundation is copied with zero old native. NoTwelve uses the exact UpperSixteen object from this original run. Each later target is blocked if any prior stage fails, preserving every original partial outcome.",
        })
        print(json.dumps({"status": "FIVE_MODULES_EIGHT_ENDPOINTS_PASS", "native_processes": 15}))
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
