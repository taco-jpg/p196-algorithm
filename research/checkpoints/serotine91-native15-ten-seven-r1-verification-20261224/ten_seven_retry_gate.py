#!/usr/bin/env python3
"""Verify only the repaired TenSeven target; copy all Root-admitted original prefix and old imports without native replay."""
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
MODULES = ["P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven"]
COUNTS = [1]
AUDIT_QUERY_ORDERS = ["examples_then_queries"]
FOUNDATION = "P196.Foundations.LychrelDigitSums"
FOUNDATION_IDENTITY = {"source_sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","object_sha256":"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4","trace_sha256":"9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea","accepted_key":"24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"}
BRANCH = "research/serotine91-native15-ten-seven-r1-verify-20261224"
BASE_OLD_MODULES = ["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.OuterOneSupportScalar","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Direct196Nongrowth.OuterOneSupportWitness","P196.Direct196Nongrowth.OuterOneSupport","P196.Direct196Nongrowth.Prefix10618Ancestry","P196.Direct196Nongrowth.OuterOne17159Fifth","P196.Direct196Nongrowth.Prefix10690Ancestry","P196.Direct196Nongrowth.Prefix17159RemainingAncestry","P196.Direct196Nongrowth.Prefix17159AfterFive","P196.Direct196Nongrowth.Prefix1715SamePredecessor","P196.Direct196Nongrowth.ElevenFifthSamePredecessors","P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse","P196.Agent104P620Witness.ActualPrefix","P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts","P196.Direct196Nongrowth.EarlierFiveAncestryCuts","P196.Direct196Nongrowth.NeighborFiveRankCertificate","P196.Direct196Nongrowth.ElevenGrandparentGrowth","P196.Direct196Nongrowth.ActualElevenFifthThirdGrowth","P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh","P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth","P196.Direct196Nongrowth.ElevenIncomingSixthCorridor","P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut","P196.Direct196Nongrowth.ElevenSixFourteenCoupledPrefix","P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling","P196.Direct196Nongrowth.Q1127161714FourStepObstruction","P196.Direct196Nongrowth.ElevenSixFourteenSeventhPalindrome","P196.Direct196Nongrowth.ElevenSixFourteenFutureSeventhCuts","P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts","P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport","P196.Direct196Nongrowth.Q1127161716NineTailStep","P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix","P196.Direct196Nongrowth.Q1127161716FourTailStep","P196.Direct196Nongrowth.ElevenFiveFourFiveIncomingCore","P196.Direct196Nongrowth.ElevenFiveFourFiveCenterGap","P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar","P196.Direct196Nongrowth.ElevenFiveFourFiveNextPhysical","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming","P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter","P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming"]
PREFIX_MODULES = ["P196.Direct196Nongrowth.Q1127161716TwoTailExclusion","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun","P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun","P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourCenterGap","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveCenterGap","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveNineRows","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZero","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered"]
OLD_MODULES = ["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.OuterOneSupportScalar","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Direct196Nongrowth.OuterOneSupportWitness","P196.Direct196Nongrowth.OuterOneSupport","P196.Direct196Nongrowth.Prefix10618Ancestry","P196.Direct196Nongrowth.OuterOne17159Fifth","P196.Direct196Nongrowth.Prefix10690Ancestry","P196.Direct196Nongrowth.Prefix17159RemainingAncestry","P196.Direct196Nongrowth.Prefix17159AfterFive","P196.Direct196Nongrowth.Prefix1715SamePredecessor","P196.Direct196Nongrowth.ElevenFifthSamePredecessors","P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse","P196.Agent104P620Witness.ActualPrefix","P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts","P196.Direct196Nongrowth.EarlierFiveAncestryCuts","P196.Direct196Nongrowth.NeighborFiveRankCertificate","P196.Direct196Nongrowth.ElevenGrandparentGrowth","P196.Direct196Nongrowth.ActualElevenFifthThirdGrowth","P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh","P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth","P196.Direct196Nongrowth.ElevenIncomingSixthCorridor","P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut","P196.Direct196Nongrowth.ElevenSixFourteenCoupledPrefix","P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling","P196.Direct196Nongrowth.Q1127161714FourStepObstruction","P196.Direct196Nongrowth.ElevenSixFourteenSeventhPalindrome","P196.Direct196Nongrowth.ElevenSixFourteenFutureSeventhCuts","P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts","P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport","P196.Direct196Nongrowth.Q1127161716NineTailStep","P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix","P196.Direct196Nongrowth.Q1127161716FourTailStep","P196.Direct196Nongrowth.ElevenFiveFourFiveIncomingCore","P196.Direct196Nongrowth.ElevenFiveFourFiveCenterGap","P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar","P196.Direct196Nongrowth.ElevenFiveFourFiveNextPhysical","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming","P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter","P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming","P196.Direct196Nongrowth.Q1127161716TwoTailExclusion","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun","P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun","P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourCenterGap","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveCenterGap","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveNineRows","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZero","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered"]
SOURCE_AUTHORITIES = {"P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven":{"packet_blob":"449dc54b352ee90fc09d7dd58fc22e9299257f0d","review_blob":"4ecc2085f82c2c880a43e1ef476429dd4607fb05","review_blobs":["117d6c384434d66b1f6f3405819d7d821e8887ac","4ecc2085f82c2c880a43e1ef476429dd4607fb05"]}}
BINDING_PINS = {"accepted_imports":{"bytes":332797,"sha256":"48e715f114dee43d2a07c2a934e69176a426445495b7dab7433a175bd062a35f","git_blob":"4a9faedda59aa34867b534165c117d257d88d543"},"source_authorities":{"bytes":23949,"sha256":"a716d93a20f197a4bff5c980a486b6930b2383c235ac250510b3597426214748","git_blob":"57727b8b0d755d5aee990faac43e9bd2bd1047d0"},"accepted_prefix":{"bytes":128960,"sha256":"baf2e9139ff6b058a61fa7c900219ae9553efa2c3ec7b0b325ea2dde1aebfc4c","git_blob":"eb0c6b7474676d0fcd05e3de0cbfa5fc9271ba57"}}
GROUPS = ["native15_ten_seven_r1_full1"]
SCOPES = ["Only the failed TenSeven module runs three new stages; original prefix14 and original old43 are exact accepted copies, with zero old native."]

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
    if digest(__file__) != control["files"]["ten_seven_retry_gate.py"]["sha256"]:
        raise ValueError("Driver identity mismatch")
    h = load("r91_ancestry_existing_stage_helper", packet / "successor_gate.py")
    policy = load("r91_ancestry_canonical_policy", packet / "lean_source.py")
    rows = control["modules"]
    h.require([r["module"] for r in rows] == MODULES, "Exactly the single repaired TenSeven module required")
    h.require([row.get("audit_layout", "batched") for row in rows] ==
              ["batched"] * 1, "Exact frozen audit layouts required")
    h.require([row["audit_query_order"] for row in rows] == AUDIT_QUERY_ORDERS, "Exact audit query orders required")
    h.require("PENDING" not in repr(control), "All frozen sources and imports are required")
    h.require(control["schema"] == "p196-r91-native15-ten-seven-r1-control-v1",
              "Exact new control schema required")
    h.require(set(control["dependencies"]) == set(OLD_MODULES)
              and len(control["dependencies"]) == 57,
              "Exactly original43 plus admitted prefix14 imports may be copied")
    h.require(control["dependencies"][FOUNDATION] == FOUNDATION_IDENTITY,
              "Accepted Foundation source/object/trace/key differs")
    h.require(set(control["source_origins"]) == set(MODULES), "The exact current TenSeven source authority is required")
    for name in MODULES:
        h.require(all(control["source_origins"][name][key] == value
                      for key, value in SOURCE_AUTHORITIES[name].items()), "Exact source/review authority differs")
    old_raw = (packet / "provenance/ACCEPTED_CONTEXTS.json").read_bytes()
    source_raw = (packet / "provenance/SOURCE_AUTHORITIES.json").read_bytes()
    prefix_raw = (packet / "provenance/ACCEPTED_PREFIX.json").read_bytes()
    prefix_adapter = load("r91_ten_seven_original_prefix", packet / "native15_prefix_binding.py")
    old_adapter = load("r91_fifteen_copy_only_contexts", packet / "accepted_context_binding.py")
    source_adapter = load("r91_fifteen_source_review_binding", packet / "source_authority_binding.py")
    h.require(old_adapter.pin(old_raw) == BINDING_PINS["accepted_imports"]
              and source_adapter.pin(source_raw) == BINDING_PINS["source_authorities"]
              and prefix_adapter.pin(prefix_raw) == BINDING_PINS["accepted_prefix"],
              "Exact original-context and source-review bindings differ")
    old_spec, source_spec = json.loads(old_raw), json.loads(source_raw)
    prefix_spec = json.loads(prefix_raw)
    h.require(control["accepted_imports"] == {"spec_file": "ACCEPTED_CONTEXTS.json", "spec": BINDING_PINS["accepted_imports"]}
              and control["source_authorities"] == {"spec_file": "SOURCE_AUTHORITIES.json", "spec": BINDING_PINS["source_authorities"]}
              and control["accepted_prefix"] == {"spec_file": "ACCEPTED_PREFIX.json", "spec": BINDING_PINS["accepted_prefix"]},
              "Current control authority projection differs")
    h.require(old_spec["semantic_order"] == BASE_OLD_MODULES
              and prefix_spec["prefix_order"] == PREFIX_MODULES
              and control["dependencies"] == {**old_spec["dependencies"], **prefix_spec["dependencies"]},
              "Exact original accepted dependency identities differ")
    h.require(control["runtime"] == old_spec["runtime"] and control["toolchain"] == old_spec["toolchain"]
              and control["checker_commit"] == old_spec["checker_commit"],
              "Original accepted runtime authority differs")
    old_evidence = {name: (packet / "provenance" / name).read_bytes() for name in old_spec["evidence"]}
    old_materials = {
        name: {suffix: (packet / "work" / (name.replace(".", "/") + suffix)).read_bytes()
               for suffix in old_spec["materials"][name]["material"]}
        for name in BASE_OLD_MODULES
    }
    original_context = old_adapter.validate_contexts(
        old_spec, old_evidence, {name: old_materials[name][".lean"] for name in BASE_OLD_MODULES}, h.parse_axioms)
    copied = old_adapter.make_copy_receipt(old_spec, original_context, old_materials)
    h.require(json.loads((packet / "provenance/ACCEPTED_CONTEXT_VALIDATION.json").read_bytes()) == original_context
              and json.loads((packet / "provenance/ACCEPTED_IMPORT_COPY_RECEIPT.json").read_bytes()) == copied,
              "Actual copy-only context and byte receipts differ")
    prefix_evidence = {name: (packet / "provenance" / name).read_bytes()
                       for name in prefix_adapter.required_files(prefix_spec)}
    prefix_materials = {
        name: {suffix: (packet / "work" / (name.replace(".", "/") + suffix)).read_bytes()
               for suffix in (".lean", ".olean")}
        for name in PREFIX_MODULES
    }
    prefix_validation = prefix_adapter.validate_prefix(
        prefix_spec, prefix_evidence, prefix_materials, old_spec, original_context, h.parse_axioms)
    prefix_copied = prefix_adapter.make_copy_receipt(prefix_spec, prefix_validation, prefix_materials)
    h.require(json.loads((packet / "provenance/NATIVE15_PREFIX_VALIDATION.json").read_bytes()) == prefix_validation
              and json.loads((packet / "provenance/NATIVE15_PREFIX_COPY_RECEIPT.json").read_bytes()) == prefix_copied,
              "Actual admitted original-prefix validation/copy receipts differ")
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
    h.require(len(endpoints) == len(set(endpoints)) == 1, "Exactly one full repaired endpoint required")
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
              and len(closure) == 58, "Exact one-new/fifty-seven-old reachable closure differs")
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
        h.require(h.NATIVE_PROCESSES == 3, "Exactly three new native proof stages required")
        h.save(output / "result.json", {
            "status": "TEN_SEVEN_RETRY_ONE_MODULE_FULL1_PASS",
            "source_commit": os.environ.get("GITHUB_SHA"),
            "workflow_run": os.environ.get("GITHUB_RUN_ID"),
            "accepted_modules": accepted, "endpoints": endpoints,
            "native_processes": h.NATIVE_PROCESSES, "dependency_compilations": 0, "dependency_replays": 0,
            "endpoint_groups": {group: row["endpoints"] for group, row in zip(GROUPS, rows)},
            "scope": "One repaired TenSeven module, one full imported endpoint audit, and three new stages. Original old43 and the separately Root-admitted original14/full18 prefix are copied with zero old native; all original contexts and historical failures remain explicit.",
        })
        print(json.dumps({"status": "TEN_SEVEN_RETRY_ONE_MODULE_FULL1_PASS", "native_processes": 3}))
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
