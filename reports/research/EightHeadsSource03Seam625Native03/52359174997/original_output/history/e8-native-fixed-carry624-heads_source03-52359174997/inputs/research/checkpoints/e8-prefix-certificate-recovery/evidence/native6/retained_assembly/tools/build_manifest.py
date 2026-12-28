#!/usr/bin/env python3
"""Prepare the exact D2 retained assembly manifest from terminal accepted evidence.

This metadata builder does not run the assembler, intake recovery, Lean, a
checker, a certificate predicate, or a query. The unchanged e1ce assembler
must subsequently run its own b00 recovered validation before emitting Lean.
"""
from pathlib import Path
import argparse
import hashlib
import importlib.util
import json
import os
import re
import sys

sys.dont_write_bytecode = True
EXPECTED_SHA = "1e0033dd8980506eef086fb9c8f2aa44f10d3b2fd78efe354d5c7a7e952ba2e0"
ASSEMBLER_SHA = "e1ce547da19a9ee36860ccb5d47b178f9361769b0e243ce0e089089642ecf03d"
INTAKE_SHA = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
UTILITY_SHA = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
D2 = "P196.NeutralNineCap.EightBulkDepthTwoProduction"
DATA = "P196.NeutralNineCap.RankDataRecovered.Depth2"
DATA_SHA = "0774f49dca6f1cfadfc37f778c6ee0ccc9b7221d6bc716508068d63351eebf74"
DATA_OBJECT = "f261054e3737312fb6b3e841a1015ff987bb9f88b3d3a17fce4d9f22e2cae1ea"
HEX = re.compile(r"[0-9a-f]{64}")

def need(test, message):
    if not test:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def parse(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            need(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=unique)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--expected-leaves", required=True)
    ap.add_argument("--assembler", required=True)
    ap.add_argument("--repo", required=True)
    ap.add_argument("--evidence-root", required=True)
    ap.add_argument("--accepted-directory", required=True)
    ap.add_argument("--intake-source-plan-sha256", required=True)
    ap.add_argument("--intake-receipt-sha256", required=True)
    ap.add_argument("--intake-modules-sha256", required=True)
    ap.add_argument("--intake-pairs", required=True, type=int)
    ap.add_argument("--native4-gate", required=True)
    ap.add_argument("--native5-gate", required=True)
    ap.add_argument("--out", required=True)
    args = ap.parse_args()
    need(not sys.flags.optimize, "Python optimization is not permitted")
    root, repo = Path(args.evidence_root).resolve(), Path(args.repo).resolve()
    assembler_path, expected_path = Path(args.assembler).resolve(), Path(args.expected_leaves).resolve()
    assembler_raw, expected_raw = assembler_path.read_bytes(), expected_path.read_bytes()
    need(sha(assembler_raw) == ASSEMBLER_SHA and len(assembler_raw) == 20870,
         "Unreviewed assembler")
    need(sha(expected_raw) == EXPECTED_SHA, "Expected leaf inventory changed")
    expected = parse(expected_raw)
    need(expected["leaf_count"] == 65 and len(expected["leaves"]) == 65
         and expected["total"] == 4156, "Wrong fixed coverage")

    spec = importlib.util.spec_from_file_location("retained_assembler_metadata_api", assembler_path)
    asm = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(asm)
    observed = {
        str(assembler_path): (ASSEMBLER_SHA, len(assembler_raw)),
        str(expected_path): (EXPECTED_SHA, len(expected_raw))
    }

    def pin(base, rel):
        path = asm.path_at(base, rel)
        raw = path.read_bytes()
        record = {"path": rel, "sha256": sha(raw), "bytes": len(raw)}
        asm.pinned(base, record, observed)
        return record

    def checked_json(rel, wanted=None):
        record = pin(root, rel)
        if wanted is not None:
            need(HEX.fullmatch(wanted) is not None and record["sha256"] == wanted,
                 "Supplied completed intake pin mismatch")
        return asm.pinned_json(root, record, observed), record

    accepted_dir = asm.relative(args.accepted_directory).as_posix()
    # Enforce a regular directory chain; e1ce applies this same requirement.
    current = root
    for part in asm.relative(accepted_dir).parts:
        current = current / part
        need(current.is_dir() and not current.is_symlink(), "Linked or missing intake directory")
    input_plan, plan_pin = checked_json(accepted_dir + "/source_pins.json", args.intake_source_plan_sha256)
    _, receipt_pin = checked_json(accepted_dir + "/intake_receipt.json", args.intake_receipt_sha256)
    modules, modules_pin = checked_json(accepted_dir + "/modules.json", args.intake_modules_sha256)
    need(type(args.intake_pairs) is int and args.intake_pairs >= 233
         and len(modules) == args.intake_pairs, "Incorrect actual common intake count")
    need(input_plan["intake_sha256"] == INTAKE_SHA
         and input_plan["utility_sha256"] == UTILITY_SHA, "Wrong original intake implementation")
    helper_pin = pin(repo, input_plan["intake_path"])
    utility_pin = pin(repo, input_plan["utility_path"])
    need(helper_pin["sha256"] == INTAKE_SHA and utility_pin["sha256"] == UTILITY_SHA,
         "Intake or utility bytes changed")
    need(expected["output_module"] not in modules, "Output module already accepted")
    production = asm.pair_binding(D2, modules)
    need(production["source_sha256"] == expected["predicate_source_sha256"]
         and production["object_sha256"] == expected["predicate_object_sha256"],
         "Production pair changed")
    data = asm.pair_binding(DATA, modules)
    need(data["source_sha256"] == DATA_SHA and data["object_sha256"] == DATA_OBJECT,
         "Accepted literal pair changed")
    packed = asm.pair_binding(asm.PACKED, modules)
    need(packed["source_sha256"] == asm.PACKED_SOURCE_SHA
         and packed["object_sha256"] == asm.PACKED_OBJECT_SHA, "PackedRankData changed")

    gates = {}
    for run_id, directory in (("e8-native-0004", args.native4_gate),
                              ("e8-native-0005", args.native5_gate)):
        directory = asm.relative(directory).as_posix()
        master, master_pin = checked_json(directory + "/execution.json")
        context, context_pin = checked_json(directory + "/native_context.json")
        source_plan, source_plan_pin = checked_json(directory + "/source_pins.json")
        need(master["native_run_id"] == run_id and master["status"] in ("passed", "failed"),
             "A required native master is not terminal")
        need(context == master["native_context"]
             and context["native_run_id"] == run_id, "Original native context mismatch")
        gates[run_id] = {
            "directory": directory, "master": master, "master_pin": master_pin,
            "context_pin": context_pin, "source_plan_pin": source_plan_pin
        }

    leaves = []
    cursor = 0
    for record in expected["leaves"]:
        start, count, name = record["start"], record["count"], record["module"]
        need(start == cursor and count > 0 and start + count <= 4156,
             "Fixed inventory has a gap or overlap")
        binding = asm.pair_binding(name, modules)
        provenance = binding["provenance"]
        need(binding["source_sha256"] == record["source_sha256"]
             and provenance["native_run_id"] == record["expected_native_run_id"],
             "Leaf source or originating run differs")
        need(binding["endpoints"] == [record["endpoint"]], "Expected interval endpoint changed")
        need(provenance["original_source_binding"]["bytes"] == record["bytes"],
             "Generated source byte count changed")
        if start == 0:
            need(binding["object_sha256"] == record["object_sha256"]
                 and provenance["master_sha256"] == record["original_master_sha256"]
                 and provenance["target_receipt_sha256"] == record["original_receipt_sha256"],
                 "Original accepted first64 binding changed")
        gate = gates[record["expected_native_run_id"]]
        original = gate["master"]["targets"].get(name)
        need(isinstance(original, dict), "Required retained leaf is absent from its original master")
        match = re.fullmatch(r"strict-build-([0-9]+)", original.get("build", {}).get("name", ""))
        need(match is not None, "Missing original strict-build index")
        number = str(int(match.group(1)))
        target_pin = pin(root, gate["directory"] + "/target-" + number + ".json")
        logs = {}
        for key, prefix in (("build", "strict-build-"), ("replay", "official-same-object-replay-"),
                            ("endpoint_audit", "audit-imported-endpoints-")):
            need(original[key]["name"] == prefix + number, "Inconsistent original stage index")
            logs[key] = pin(root, gate["directory"] + "/" + prefix + number + ".log")
        leaf = {
            "start": start, "count": count, "module": name, "endpoint": record["endpoint"],
            "predicate": expected["predicate"], "parameter": None,
            "source_sha256": binding["source_sha256"], "object_sha256": binding["object_sha256"],
            "receipt": target_pin, "master": gate["master_pin"],
            "native_context": gate["context_pin"], "source_plan": gate["source_plan_pin"], "logs": logs
        }
        # Reuse the exact existing receipt/provenance/dependency comparison API.
        # This does not call asm.main, intake.recovered, render, or any subprocess.
        asm.accepted_receipt(root, leaf, modules, observed, INTAKE_SHA)
        leaves.append(leaf)
        cursor += count
    need(cursor == 4156 and len(leaves) == 65, "Incomplete retained coverage")
    manifest = {
        "schema": "e8-validrange-passed-leaves-v1",
        "profile": expected["profile"], "namespace": expected["namespace"],
        "predicate": expected["predicate"], "parameter": None, "total": 4156,
        "predicate_source_sha256": expected["predicate_source_sha256"],
        "predicate_object_sha256": expected["predicate_object_sha256"],
        "accepted": {
            "directory": accepted_dir, "helper": helper_pin,
            "source_plan_sha256": plan_pin["sha256"], "receipt_sha256": receipt_pin["sha256"],
            "modules_sha256": modules_pin["sha256"], "pairs": args.intake_pairs
        },
        "leaves": leaves
    }
    for name, (wanted, size) in observed.items():
        raw = Path(name).read_bytes()
        need(len(raw) == size and sha(raw) == wanted, "Input changed during preparation")
    out = Path(args.out).absolute()
    need(not os.path.lexists(out), "Refuse to overwrite an existing preparation")
    out.mkdir(parents=True)
    body = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    target = out / "input_manifest.json"
    with target.open("xb") as stream:
        stream.write(body)
    need(target.read_bytes() == body, "Manifest readback mismatch")
    target.chmod(0o444)
    report = {
        "schema": "e8-depth2-retained-assembly-manifest-build-v1",
        "status": "METADATA_PREPARED_ASSEMBLER_AND_INTAKE_RECOVERY_NOT_RUN",
        "builder_sha256": sha(Path(__file__).read_bytes()),
        "assembler_sha256": ASSEMBLER_SHA, "expected_leaves_sha256": EXPECTED_SHA,
        "input_manifest": {"path": str(target), "sha256": sha(body), "bytes": len(body)},
        "accepted_directory": accepted_dir, "leaf_count": 65, "total": 4156,
        "common_intake_plan_sha256": plan_pin["sha256"],
        "common_intake_receipt_sha256": receipt_pin["sha256"],
        "common_intake_modules_sha256": modules_pin["sha256"],
        "common_intake_pairs": args.intake_pairs,
        "assembler_cwd": str(repo),
        "exact_input_files": {name: {"sha256": value[0], "bytes": value[1]}
                              for name, value in sorted(observed.items())},
        "assembler_invocations": 0, "intake_recovery_invocations": 0,
        "predicate_evaluations": 0, "compiler_calls": 0, "checker_calls": 0, "graph_queries": 0,
        "next_requirement": "Run unchanged e1ce with this manifest and evidence root. Its original b00 recovered validation remains mandatory before any Lean source is emitted."
    }
    report_raw = (json.dumps(report, indent=2, sort_keys=True) + "\n").encode()
    with (out / "manifest_build_receipt.json").open("xb") as stream:
        stream.write(report_raw)
    (out / "manifest_build_receipt.json").chmod(0o444)
    print(json.dumps({"status": report["status"], "manifest": report["input_manifest"],
                      "receipt_sha256": sha(report_raw)}))

if __name__ == "__main__":
    main()
