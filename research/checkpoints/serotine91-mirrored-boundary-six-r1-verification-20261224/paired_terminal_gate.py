#!/usr/bin/env python3
"""Verify only six generic boundary targets, reusing exactly five accepted imports without old native execution."""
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
MODULES = ['P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTwelve', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete']
COUNTS = [2, 3, 2, 3, 2, 3]
AUDIT_QUERY_ORDERS = ['examples_then_queries', 'examples_then_queries', 'examples_then_queries', 'examples_then_queries', 'examples_then_queries', 'examples_then_queries']
FOUNDATION = "P196.Foundations.LychrelDigitSums"
FOUNDATION_IDENTITY = {"source_sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","object_sha256":"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4","trace_sha256":"9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea","accepted_key":"24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"}
BRANCH = 'research/serotine91-mirrored-boundary-six-r1-verify-20261224'
OLD_MODULES = ['P196.Foundations.LychrelDigitSums', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredSevenFiveReturn', 'P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit']
SOURCE_AUTHORITIES = {'P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenFollowing': {'packet_blob': '165348dcc95380e36b6ab4016d51c4e51f7ed2fa', 'review_blob': 'e72be9a574fd4935cbfc09fac91e6d8de81a134f', 'review_blobs': ['e72be9a574fd4935cbfc09fac91e6d8de81a134f']}, 'P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroNineBoundary': {'packet_blob': '81f81d3691ea590ef874f634d5f014f4afa05452', 'review_blob': '457a7fa56aafcbacf39756dbf73a44718e3bc01f', 'review_blobs': ['457a7fa56aafcbacf39756dbf73a44718e3bc01f']}, 'P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTwelve': {'packet_blob': '9c9324735832597075b1cafac0d61316298f13dc', 'review_blob': '0cc23c0c67e8f24561c51d854f484c0ffbeb9d5d', 'review_blobs': ['0cc23c0c67e8f24561c51d854f484c0ffbeb9d5d']}, 'P196.Direct196Nongrowth.ElevenFiveFourMirroredOneOneOneFourteen': {'packet_blob': '134f080cf1603e680d61944ec45006214304e8c8', 'review_blob': 'fb22adc128bbee53449279c8e49263d63012e3cf', 'review_blobs': ['fb22adc128bbee53449279c8e49263d63012e3cf']}, 'P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTen': {'packet_blob': '458a32ad75472b87043a6c0bd471534b069ba9fc', 'review_blob': 'e923988a43d8c9a4c0944d06f904528133943b79', 'review_blobs': ['e923988a43d8c9a4c0944d06f904528133943b79']}, 'P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneComplete': {'packet_blob': '0cb50233e445ab24c8fc8d574de1ff0d1a49d4c6', 'review_blob': 'b974e2a2dffee68a6305342bba20aba27f9baff0', 'review_blobs': ['b974e2a2dffee68a6305342bba20aba27f9baff0']}}
BINDING_PINS = {'accepted_imports': {'bytes': 30285, 'sha256': 'ec66251cd8605f2597460be5a861f9147d0fc2044861ed485fde97d66136847c', 'git_blob': '8f599a0c491c0a368bc6ac53e92ffdbe3c09e14e'}, 'source_authorities': {'bytes': 81354, 'sha256': '30b4278350b0caf3f06997a930d0c335957739446b1886ff660bcd7e78e8ecf0', 'git_blob': 'cfba4e51c8c60a6c3467e7c0f7ffba0f56319e91'}}
GROUPS = ['mirrored_boundary_six_ElevenFiveFourMirroredThirteenFollowing_full2', 'mirrored_boundary_six_ElevenFiveFourMirroredZeroNineBoundary_full3', 'mirrored_boundary_six_ElevenFiveFourMirroredZeroOneOneNoTwelve_full2', 'mirrored_boundary_six_ElevenFiveFourMirroredOneOneOneFourteen_full3', 'mirrored_boundary_six_ElevenFiveFourMirroredZeroOneOneNoTen_full2', 'mirrored_boundary_six_ElevenFiveFourMirroredZeroOneOneComplete_full3']
SCOPES = ['One new independently reviewed ElevenFiveFourMirroredThirteenFollowing full2 target; exact accepted Foundation, Inlet, FourNine, SevenFive and FirstExit are copied with zero old native. Earlier current targets are reused only after their own three stages.', 'One new independently reviewed ElevenFiveFourMirroredZeroNineBoundary full3 target; exact accepted Foundation, Inlet, FourNine, SevenFive and FirstExit are copied with zero old native. Earlier current targets are reused only after their own three stages.', 'One new independently reviewed ElevenFiveFourMirroredZeroOneOneNoTwelve full2 target; exact accepted Foundation, Inlet, FourNine, SevenFive and FirstExit are copied with zero old native. Earlier current targets are reused only after their own three stages.', 'One new independently reviewed ElevenFiveFourMirroredOneOneOneFourteen full3 target; exact accepted Foundation, Inlet, FourNine, SevenFive and FirstExit are copied with zero old native. Earlier current targets are reused only after their own three stages.', 'One new independently reviewed ElevenFiveFourMirroredZeroOneOneNoTen full2 target; exact accepted Foundation, Inlet, FourNine, SevenFive and FirstExit are copied with zero old native. Earlier current targets are reused only after their own three stages.', 'One new independently reviewed ElevenFiveFourMirroredZeroOneOneComplete full3 target; exact accepted Foundation, Inlet, FourNine, SevenFive and FirstExit are copied with zero old native. Earlier current targets are reused only after their own three stages.']

def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()

def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    obj = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(obj)
    return obj

def expected_audit(row):
    if row.get("audit_query_order") == "queries_then_examples":
        return row["audit_header"] + "".join("#print axioms " + name + "\n" for name in row["endpoints"]) + "\n" + "\n".join(row["type_examples"])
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
    if digest(__file__) != control["files"]["paired_terminal_gate.py"]["sha256"]:
        raise ValueError("Driver identity mismatch")
    h = load("r91_ancestry_existing_stage_helper", packet / "successor_gate.py")
    policy = load("r91_ancestry_canonical_policy", packet / "lean_source.py")
    rows = control["modules"]
    h.require([r["module"] for r in rows] == MODULES, "Exactly the six frozen boundary modules required")
    h.require([row.get("audit_layout", "batched") for row in rows] ==
              ["batched"] * 6, "Exact frozen audit layouts required")
    h.require([row["audit_query_order"] for row in rows] == AUDIT_QUERY_ORDERS, "Exact audit query orders required")
    h.require("PENDING" not in repr(control), "All frozen sources and imports are required")
    h.require(control["schema"] == "p196-r91-mirrored-boundary-six-control-v1",
              "Exact new control schema required")
    h.require(set(control["dependencies"]) == set(OLD_MODULES)
              and len(control["dependencies"]) == 5,
              "Exactly five accepted semantic imports may be copied")
    h.require(control["dependencies"][FOUNDATION] == FOUNDATION_IDENTITY,
              "Accepted Foundation source/object/trace/key differs")
    h.require(set(control["source_origins"]) == set(MODULES), "The exact six source authorities are required")
    for name in MODULES:
        h.require(all(control["source_origins"][name][key] == value
                      for key, value in SOURCE_AUTHORITIES[name].items()), "Exact source/review authority differs")
    old_raw = (packet / "provenance/ACCEPTED_IMPORTS.json").read_bytes()
    source_raw = (packet / "provenance/SOURCE_AUTHORITIES.json").read_bytes()
    old_adapter = load("r91_paired_terminal_copy_only_contexts", packet / "accepted_six_contexts.py")
    base_adapter = load("r91_paired_terminal_base_contexts", packet / "accepted_context_binding.py")
    e17_adapter = load("r91_paired_terminal_e17_context", packet / "e17_context_binding.py")
    source_adapter = load("r91_paired_terminal_source_review_binding", packet / "source_authority_binding.py")
    prior_adapter = load("r91_six_prior_generic_contexts", packet / "accepted_generic_contexts.py")
    first_adapter = load("r91_six_first_exit_context", packet / "first_exit_context_binding.py")
    h.require(old_adapter.pin(old_raw) == BINDING_PINS["accepted_imports"]
              and source_adapter.pin(source_raw) == BINDING_PINS["source_authorities"],
              "Exact original-context and source-review bindings differ")
    old_spec, source_spec = json.loads(old_raw), json.loads(source_raw)
    h.require(control["accepted_imports"] == {"spec_file": "ACCEPTED_IMPORTS.json", "spec": BINDING_PINS["accepted_imports"]}
              and control["source_authorities"] == {"spec_file": "SOURCE_AUTHORITIES.json", "spec": BINDING_PINS["source_authorities"]},
              "Current control authority projection differs")
    h.require(old_spec["semantic_order"] == OLD_MODULES
              and control["dependencies"] == old_spec["dependencies"],
              "Exact original accepted dependency identities differ")
    h.require(control["runtime"] == old_spec["runtime"] and control["toolchain"] == old_spec["toolchain"]
              and control["checker_commit"] == old_spec["checker_commit"],
              "Original accepted runtime authority differs")
    old_evidence = {name: (packet / "provenance" / name).read_bytes()
                    for name in old_adapter.required_files(old_spec)}
    original_context = old_adapter.validate_contexts(old_spec, old_evidence, h, base_adapter, e17_adapter, prior_adapter, first_adapter)
    old_materials = {
        name: {suffix: (packet / "work" / (name.replace(".", "/") + suffix)).read_bytes()
               for suffix in old_spec["materials"][name]["material"]}
        for name in OLD_MODULES
    }
    copied = old_adapter.make_copy_receipt(old_spec, original_context, old_materials)
    h.require(json.loads((packet / "provenance/ACCEPTED_CONTEXT_VALIDATION.json").read_bytes()) == original_context
              and json.loads((packet / "provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json").read_bytes()) == copied,
              "Actual copy-only context and byte receipts differ")
    source_material = {}
    for name in source_adapter.required_files(source_spec):
        if name.startswith("sources/"):
            item = next(item for item in source_spec["modules"] if item["source_file"] == name)
            path = packet / "work" / (item["module"].replace(".", "/") + ".lean")
        elif name.startswith("audits/"):
            path = packet / name
        else:
            path = packet / "provenance" / name
        source_material[name] = path.read_bytes()
    reviewed = source_adapter.validate_sources(
        source_spec, source_material, rows, control["source_origins"], h, policy)
    h.require(json.loads((packet / "provenance/SOURCE_VALIDATION.json").read_bytes()) == reviewed,
              "Current source review receipt differs")
    h.require(h.NATIVE_PROCESSES == 0, "Data validation cannot execute native proofs")
    endpoints = [name for row in rows for name in row["endpoints"]]
    h.require(len(endpoints) == len(set(endpoints)) == 15, "Exactly fifteen distinct full endpoints required")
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
    h.require(closure == set(sources) == set(MODULES) | set(OLD_MODULES)
              and len(closure) == 11, "Exact six-new/five-old reachable closure differs")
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
                "independent_source_review_blobs": row["source_origin"]["review_blobs"],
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
        h.require(h.NATIVE_PROCESSES == 18, "Exactly eighteen new native proof stages required")
        h.save(output / "result.json", {
            "status": "SIX_MODULES_FIFTEEN_ENDPOINTS_PASS",
            "source_commit": os.environ.get("GITHUB_SHA"),
            "workflow_run": os.environ.get("GITHUB_RUN_ID"),
            "accepted_modules": accepted, "endpoints": endpoints,
            "native_processes": h.NATIVE_PROCESSES, "dependency_compilations": 0, "dependency_replays": 0,
            "endpoint_groups": {group: row["endpoints"] for group, row in zip(GROUPS, rows)},
            "scope": "Six new generic boundary modules, fifteen complete endpoint audits and eighteen new stages. Exactly five Root-accepted imports are copied with zero old native. Original suffix3/full6/old4 and Generic3/full4/old5 contexts remain complete; QNine, MirroredNext, EightOne, E17 and the two other generic terminal targets are validation-only.",
        })
        print(json.dumps({"status": "SIX_MODULES_FIFTEEN_ENDPOINTS_PASS", "native_processes": 18}))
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
