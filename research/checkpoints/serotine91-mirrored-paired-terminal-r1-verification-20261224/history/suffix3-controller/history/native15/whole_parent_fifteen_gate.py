#!/usr/bin/env python3
"""Verify fifteen new whole-parent modules with nineteen full endpoints and forty-three exact accepted imports."""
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
MODULES = ["P196.Direct196Nongrowth.Q1127161716TwoTailExclusion","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun","P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun","P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourCenterGap","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveCenterGap","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveNineRows","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZero","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered","P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven"]
COUNTS = [1,3,3,1,1,1,1,1,1,1,1,1,1,1,1]
AUDIT_QUERY_ORDERS = ["examples_then_queries","examples_then_queries","examples_then_queries","examples_then_queries","examples_then_queries","examples_then_queries","examples_then_queries","examples_then_queries","examples_then_queries","examples_then_queries","examples_then_queries","examples_then_queries","examples_then_queries","examples_then_queries","examples_then_queries"]
FOUNDATION = "P196.Foundations.LychrelDigitSums"
FOUNDATION_IDENTITY = {"source_sha256":"ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57","object_sha256":"a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4","trace_sha256":"9af53c037aa6845257c9320960ec6bda44cdcbae6968922b9ec5cfb065966eea","accepted_key":"24c10ae43ccc9c0a2d3ef3462ba96227cb7ffeff3b78bf0d09cd9cbf9d7289b7"}
BRANCH = "research/serotine91-q5-whole-parent-fifteen-verify-20261224"
OLD_MODULES = ["P196.Foundations.LychrelDigitSums","P196.Direct196Nongrowth.OuterOneSupportScalar","P196.Drafts.ResearchMainExistenceAttempt.PrefixObstruction","P196.Direct196Nongrowth.OuterOneSupportWitness","P196.Direct196Nongrowth.OuterOneSupport","P196.Direct196Nongrowth.Prefix10618Ancestry","P196.Direct196Nongrowth.OuterOne17159Fifth","P196.Direct196Nongrowth.Prefix10690Ancestry","P196.Direct196Nongrowth.Prefix17159RemainingAncestry","P196.Direct196Nongrowth.Prefix17159AfterFive","P196.Direct196Nongrowth.Prefix1715SamePredecessor","P196.Direct196Nongrowth.ElevenFifthSamePredecessors","P196.Agent104P620Witness.PrefixCertificate","P196.Agent104P620Witness.PrefixInverse","P196.Agent104P620Witness.ActualPrefix","P196.Direct196Nongrowth.GrandparentNongrowthFiveCuts","P196.Direct196Nongrowth.EarlierFiveAncestryCuts","P196.Direct196Nongrowth.NeighborFiveRankCertificate","P196.Direct196Nongrowth.ElevenGrandparentGrowth","P196.Direct196Nongrowth.ActualElevenFifthThirdGrowth","P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh","P196.Direct196Nongrowth.ElevenSixFourteenIncomingEighth","P196.Direct196Nongrowth.ElevenIncomingSixthCorridor","P196.Direct196Nongrowth.ElevenUpperSixthReflectedCut","P196.Direct196Nongrowth.ElevenSixFourteenCoupledPrefix","P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling","P196.Direct196Nongrowth.Q1127161714FourStepObstruction","P196.Direct196Nongrowth.ElevenSixFourteenSeventhPalindrome","P196.Direct196Nongrowth.ElevenSixFourteenFutureSeventhCuts","P196.Direct196Nongrowth.ElevenSixFourteenFutureEighthCuts","P196.Direct196Nongrowth.ElevenSixFourteenReflectedExitTransport","P196.Direct196Nongrowth.Q1127161716NineTailStep","P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix","P196.Direct196Nongrowth.Q1127161716FourTailStep","P196.Direct196Nongrowth.ElevenFiveFourFiveIncomingCore","P196.Direct196Nongrowth.ElevenFiveFourFiveCenterGap","P196.Direct196Nongrowth.ElevenFiveFourFiveNextScalar","P196.Direct196Nongrowth.ElevenFiveFourFiveNextPhysical","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZero","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroCenterGap","P196.Direct196Nongrowth.ElevenFiveFourFiveRepeatZeroIncoming","P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter","P196.Direct196Nongrowth.ElevenFiveFourTenSevenIncoming"]
SOURCE_AUTHORITIES = {"P196.Direct196Nongrowth.Q1127161716TwoTailExclusion":{"packet_blob":"76cb9cdf66c00ee969e87184523df206983b1f61","review_blob":"633c297a864e87b46db746c514daf30084efc5c4","review_blobs":["633c297a864e87b46db746c514daf30084efc5c4"]},"P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun":{"packet_blob":"dbd24bf362de0f3a33443e4ab8bbd1a3d4d37aa3","review_blob":"f1b256cec5cccd3e68c1e92d774cee9341adde21","review_blobs":["f1b256cec5cccd3e68c1e92d774cee9341adde21"]},"P196.Direct196Nongrowth.ElevenSixFourteenUniformNineRun":{"packet_blob":"b7265077bf92aaeccfa7e111a0b0bd8ec4b96e27","review_blob":"dcf03e03309b1ee4aac381a67d34b23337b93cd1","review_blobs":["26c677d9e2a35ec896a9f9d8830ce7ac1da2da1e","dcf03e03309b1ee4aac381a67d34b23337b93cd1"]},"P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion":{"packet_blob":"ea70d8a119879f94f2e2e34e5feffa88a4cb3886","review_blob":"2fe5e685f9cbc3420e6ad176f45ef17fa2f39b11","review_blobs":["2fe5e685f9cbc3420e6ad176f45ef17fa2f39b11"]},"P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn":{"packet_blob":"4e469d3573aacf27cc63099df2b7fa5ce5c99b3a","review_blob":"08ad6413dc53d2afb131baf0016bd337111faf7a","review_blobs":["08ad6413dc53d2afb131baf0016bd337111faf7a"]},"P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing":{"packet_blob":"66b7cda9aa5911f7d12afd41cc333ae76da8b0eb","review_blob":"00451b247b10efbb4ee48a53311369960f7c7669","review_blobs":["00451b247b10efbb4ee48a53311369960f7c7669"]},"P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourCenterGap":{"packet_blob":"97a82f885e9696b9766944c09ccb5a0010801b46","review_blob":"079db83b650e6033a0e7cfdcfad3236c6e87eb5b","review_blobs":["fc9c41201fe8b08fa49eafab7e27e73a65e14013","55723859d5bec13aead7b37dcb3b9134b3afae74","079db83b650e6033a0e7cfdcfad3236c6e87eb5b"]},"P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveCenterGap":{"packet_blob":"3043f55399f19d6fa266554ee5a0fe34295f48fb","review_blob":"c20a6404b1c2cc723714dc05c52f515cdb182a16","review_blobs":["c20a6404b1c2cc723714dc05c52f515cdb182a16"]},"P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveNineRows":{"packet_blob":"bf571ee7314911aeeb7744997b2b940c04863acb","review_blob":"7f1d8a614db113631e03cc00958aa87c56056888","review_blobs":["7f1d8a614db113631e03cc00958aa87c56056888"]},"P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZero":{"packet_blob":"71134622fa27787004ba9fbaf87b3e7140f22542","review_blob":"76c79336ffdca6e01c5df84eb543bee52ca283b8","review_blobs":["76c79336ffdca6e01c5df84eb543bee52ca283b8"]},"P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs":{"packet_blob":"c6a07b9a6c3d6fcd81b673dca29b1c9f4a979bcf","review_blob":"6d89642f7ace3d76ab99abbee45c5025dfff5adf","review_blobs":["6d89642f7ace3d76ab99abbee45c5025dfff5adf"]},"P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap":{"packet_blob":"0d3121b9cf9bf97b139da452285824a89cdd1709","review_blob":"73bfdbe4478a96c94e149700c267ac9bd6bbc206","review_blobs":["73bfdbe4478a96c94e149700c267ac9bd6bbc206"]},"P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing":{"packet_blob":"69efff79428e14706ae6234f895e109c7b09eda5","review_blob":"47cc58c8123136ecb5c4a2e04af130114c4f90bb","review_blobs":["47cc58c8123136ecb5c4a2e04af130114c4f90bb"]},"P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered":{"packet_blob":"12fbb2ddc8216a17988a9d2fb9a0be813fc6facf","review_blob":"4ca54b5ce9ca9c4270e0a25f0fb707dc355fe4a7","review_blobs":["4ca54b5ce9ca9c4270e0a25f0fb707dc355fe4a7"]},"P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven":{"packet_blob":"41029ac9fad5a91dfc0f22b937578e682b6017d3","review_blob":"117d6c384434d66b1f6f3405819d7d821e8887ac","review_blobs":["117d6c384434d66b1f6f3405819d7d821e8887ac"]}}
BINDING_PINS = {"accepted_imports":{"bytes":332797,"sha256":"48e715f114dee43d2a07c2a934e69176a426445495b7dab7433a175bd062a35f","git_blob":"4a9faedda59aa34867b534165c117d257d88d543"},"source_authorities":{"bytes":240772,"sha256":"e6521db7486e8c09e62745ccd5e3298ef2d077a115860aaf392a961ad3c5f8a3","git_blob":"e2326fcd151f5b7b7d604d03a1e9ab426bd8bb66"}}
GROUPS = ["whole_parent_fifteen_Q1127161716TwoTailExclusion_full1","whole_parent_fifteen_ElevenSixFourteenSwappedRNineRun_full3","whole_parent_fifteen_ElevenSixFourteenUniformNineRun_full3","whole_parent_fifteen_Q1127161716OrdinaryTwoExitExclusion_full1","whole_parent_fifteen_ElevenSixFourteenSwappedRFiveNineReturn_full1","whole_parent_fifteen_ElevenSixFourteenSwappedRFiveFourFollowing_full1","whole_parent_fifteen_ElevenSixFourteenSwappedRFiveFourCenterGap_full1","whole_parent_fifteen_ElevenSixFourteenSwappedRFiveFourFiveCenterGap_full1","whole_parent_fifteen_ElevenSixFourteenSwappedRFiveFourFiveNineRows_full1","whole_parent_fifteen_ElevenSixFourteenSwappedRFiveFourFiveRepeatZero_full1","whole_parent_fifteen_ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs_full1","whole_parent_fifteen_ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap_full1","whole_parent_fifteen_ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing_full1","whole_parent_fifteen_ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered_full1","whole_parent_fifteen_ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven_full1"]
SCOPES = ["One new independently reviewed Q1127161716TwoTailExclusion full1 target; accepted imports are copied and earlier new targets are reused only after their own three stages.","One new independently reviewed ElevenSixFourteenSwappedRNineRun full3 target; accepted imports are copied and earlier new targets are reused only after their own three stages.","One new independently reviewed ElevenSixFourteenUniformNineRun full3 target; accepted imports are copied and earlier new targets are reused only after their own three stages.","One new independently reviewed Q1127161716OrdinaryTwoExitExclusion full1 target; accepted imports are copied and earlier new targets are reused only after their own three stages.","One new independently reviewed ElevenSixFourteenSwappedRFiveNineReturn full1 target; accepted imports are copied and earlier new targets are reused only after their own three stages.","One new independently reviewed ElevenSixFourteenSwappedRFiveFourFollowing full1 target; accepted imports are copied and earlier new targets are reused only after their own three stages.","One new independently reviewed ElevenSixFourteenSwappedRFiveFourCenterGap full1 target; accepted imports are copied and earlier new targets are reused only after their own three stages.","One new independently reviewed ElevenSixFourteenSwappedRFiveFourFiveCenterGap full1 target; accepted imports are copied and earlier new targets are reused only after their own three stages.","One new independently reviewed ElevenSixFourteenSwappedRFiveFourFiveNineRows full1 target; accepted imports are copied and earlier new targets are reused only after their own three stages.","One new independently reviewed ElevenSixFourteenSwappedRFiveFourFiveRepeatZero full1 target; accepted imports are copied and earlier new targets are reused only after their own three stages.","One new independently reviewed ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroOutputs full1 target; accepted imports are copied and earlier new targets are reused only after their own three stages.","One new independently reviewed ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroCenterGap full1 target; accepted imports are copied and earlier new targets are reused only after their own three stages.","One new independently reviewed ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFollowing full1 target; accepted imports are copied and earlier new targets are reused only after their own three stages.","One new independently reviewed ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroFiltered full1 target; accepted imports are copied and earlier new targets are reused only after their own three stages.","One new independently reviewed ElevenSixFourteenSwappedRFiveFourFiveRepeatZeroTenSeven full1 target; accepted imports are copied and earlier new targets are reused only after their own three stages."]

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
    if digest(__file__) != control["files"]["whole_parent_fifteen_gate.py"]["sha256"]:
        raise ValueError("Driver identity mismatch")
    h = load("r91_ancestry_existing_stage_helper", packet / "successor_gate.py")
    policy = load("r91_ancestry_canonical_policy", packet / "lean_source.py")
    rows = control["modules"]
    h.require([r["module"] for r in rows] == MODULES, "Exactly the fifteen frozen whole-parent modules required")
    h.require([row.get("audit_layout", "batched") for row in rows] ==
              ["batched"] * 15, "Exact frozen audit layouts required")
    h.require([row["audit_query_order"] for row in rows] == AUDIT_QUERY_ORDERS, "Exact audit query orders required")
    h.require("PENDING" not in repr(control), "All frozen sources and imports are required")
    h.require(control["schema"] == "p196-r91-q5-whole-parent-fifteen-control-v1",
              "Exact new control schema required")
    h.require(set(control["dependencies"]) == set(OLD_MODULES)
              and len(control["dependencies"]) == 43,
              "Exactly forty-three accepted imports may be copied")
    h.require(control["dependencies"][FOUNDATION] == FOUNDATION_IDENTITY,
              "Accepted Foundation source/object/trace/key differs")
    h.require(set(control["source_origins"]) == set(MODULES), "The exact fifteen source authorities are required")
    for name in MODULES:
        h.require(all(control["source_origins"][name][key] == value
                      for key, value in SOURCE_AUTHORITIES[name].items()), "Exact source/review authority differs")
    old_raw = (packet / "provenance/ACCEPTED_CONTEXTS.json").read_bytes()
    source_raw = (packet / "provenance/SOURCE_AUTHORITIES.json").read_bytes()
    old_adapter = load("r91_fifteen_copy_only_contexts", packet / "accepted_context_binding.py")
    source_adapter = load("r91_fifteen_source_review_binding", packet / "source_authority_binding.py")
    h.require(old_adapter.pin(old_raw) == BINDING_PINS["accepted_imports"]
              and source_adapter.pin(source_raw) == BINDING_PINS["source_authorities"],
              "Exact original-context and source-review bindings differ")
    old_spec, source_spec = json.loads(old_raw), json.loads(source_raw)
    h.require(control["accepted_imports"] == {"spec_file": "ACCEPTED_CONTEXTS.json", "spec": BINDING_PINS["accepted_imports"]}
              and control["source_authorities"] == {"spec_file": "SOURCE_AUTHORITIES.json", "spec": BINDING_PINS["source_authorities"]},
              "Current control authority projection differs")
    h.require(old_spec["semantic_order"] == OLD_MODULES and old_spec["dependencies"] == control["dependencies"],
              "Exact original accepted dependency identities differ")
    h.require(control["runtime"] == old_spec["runtime"] and control["toolchain"] == old_spec["toolchain"]
              and control["checker_commit"] == old_spec["checker_commit"],
              "Original accepted runtime authority differs")
    old_evidence = {name: (packet / "provenance" / name).read_bytes() for name in old_spec["evidence"]}
    old_materials = {
        name: {suffix: (packet / "work" / (name.replace(".", "/") + suffix)).read_bytes()
               for suffix in old_spec["materials"][name]["material"]}
        for name in OLD_MODULES
    }
    original_context = old_adapter.validate_contexts(
        old_spec, old_evidence, {name: old_materials[name][".lean"] for name in OLD_MODULES}, h.parse_axioms)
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
    h.require(len(endpoints) == len(set(endpoints)) == 19, "Exactly nineteen distinct full endpoints required")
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
              and len(closure) == 58, "Exact fifteen-new/forty-three-old reachable closure differs")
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
        h.require(h.NATIVE_PROCESSES == 45, "Exactly forty-five new native proof stages required")
        h.save(output / "result.json", {
            "status": "FIFTEEN_MODULES_NINETEEN_ENDPOINTS_PASS",
            "source_commit": os.environ.get("GITHUB_SHA"),
            "workflow_run": os.environ.get("GITHUB_RUN_ID"),
            "accepted_modules": accepted, "endpoints": endpoints,
            "native_processes": h.NATIVE_PROCESSES, "dependency_compilations": 0, "dependency_replays": 0,
            "endpoint_groups": {group: row["endpoints"] for group, row in zip(GROUPS, rows)},
            "scope": "Fifteen new reviewed whole-parent modules, nineteen complete endpoint audits and forty-five new stages. Forty-three exact accepted imports are copied with zero old native. Seven original contexts and seven validation-only historical modules remain explicit.",
        })
        print(json.dumps({"status": "FIFTEEN_MODULES_NINETEEN_ENDPOINTS_PASS", "native_processes": 45}))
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
