#!/usr/bin/env python3
"""Bind the80 frozen D3 source identities to real passed native evidence.
This prepares metadata only. The unchanged87ff assembler must separately
validate its actual b00 intake before it emits any Lean assembly source.
"""
from pathlib import Path
import argparse, hashlib, importlib.util, json, re, sys
sys.dont_write_bytecode = True
EXPECTED = "1ce26c6fb2a108c71ae996cbd9bc50695bcc9515afa675154a4b1a410cf60fd2"
ASSEMBLER = "87ff37c8fd347728da9c5e016d2a528da7051775412d57c6e14351e577db1be0"
INTAKE = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
D3 = "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3"
PARAMETER = "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
NEW_SOURCE = "daff4c8869d7e5b08a2a485dac6af5411666ae6c"
NEW_TREE = "17ff1810635afe75b270c3bfdd1bf8fa20f89205"
NEW_PLAN = "bc9288f6ef2522e5672ebb4e11ad4350bde30eb3befd80664254080687169f4d"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(b):
    return hashlib.sha256(b).hexdigest()

def parse(b):
    def unique(pairs):
        result = {}
        for k, v in pairs:
            need(k not in result, "Duplicate JSON key")
            result[k] = v
        return result
    return json.loads(b, object_pairs_hook=unique)

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    for name in ("expected-leaves", "assembler", "repo", "evidence-root",
                 "accepted-directory", "intake-source-plan-sha256",
                 "intake-receipt-sha256", "intake-modules-sha256",
                 "gate-index", "gate-index-sha256", "out"):
        ap.add_argument("--" + name, required=True)
    ap.add_argument("--accepted-pairs", required=True, type=int)
    args = ap.parse_args()
    need(not sys.flags.optimize, "Optimized Python is not permitted")
    repo, root = Path(args.repo).resolve(), Path(args.evidence_root).resolve()
    ep, ag, gi = map(lambda x: Path(x).absolute(),
                     (args.expected_leaves, args.assembler, args.gate_index))
    for p in (ep, ag, gi):
        need(p == p.resolve() and p.is_file() and not p.is_symlink(), "Linked input")
    er, ar, gr = ep.read_bytes(), ag.read_bytes(), gi.read_bytes()
    need(sha(er) == EXPECTED and sha(ar) == ASSEMBLER and len(ar) == 26866,
         "Expected source inventory or original assembler changed")
    need(re.fullmatch(r"[0-9a-f]{64}", args.gate_index_sha256)
         and sha(gr) == args.gate_index_sha256, "Gate index pin mismatch")
    expected, index = parse(er), parse(gr)
    need(expected["leaf_count"] == 80 and expected["total"] == 78964
         and expected["accepted_leaves"] == 3 and expected["unaccepted_leaves"] == 77
         and expected["profile"] == "depth3_source" and expected["parameter"] == PARAMETER,
         "Wrong expected source partition")
    need(index["schema"] == "e8-original-gate-directory-index-v1"
         and isinstance(index["gates"], list), "Wrong gate index schema")
    spec = importlib.util.spec_from_file_location("original_87ff_metadata_api", ag)
    asm = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(asm)
    observed = {str(p): (sha(v), len(v)) for p,v in ((ep,er),(ag,ar),(gi,gr))}

    def pin(base, rel, wanted=None):
        p = asm.path_at(base, rel)
        b = p.read_bytes()
        record = {"path": rel, "sha256": sha(b), "bytes": len(b)}
        need(wanted is None or wanted == record["sha256"], "Evidence pin mismatch")
        asm.pinned(base, record, observed)
        return record

    def read(rel, wanted=None):
        record = pin(root, rel, wanted)
        return asm.pinned_json(root, record, observed), record

    ad = asm.relative(args.accepted_directory).as_posix()
    directory = root
    for part in asm.relative(ad).parts:
        directory = directory / part
        need(directory.is_dir() and not directory.is_symlink(), "Linked accepted directory")
    plan, pp = read(ad + "/source_pins.json", args.intake_source_plan_sha256)
    receipt, rp = read(ad + "/intake_receipt.json", args.intake_receipt_sha256)
    modules, mp = read(ad + "/modules.json", args.intake_modules_sha256)
    need(args.accepted_pairs > 0 and len(modules) == receipt["pairs"] == args.accepted_pairs,
         "Caller-supplied actual pair count must match the completed intake and map")
    need(receipt["status"] == "EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"
         and receipt["modules_sha256"] == mp["sha256"]
         and receipt["source_plan_sha256"] == pp["sha256"], "Completed intake receipt required")
    need(plan["intake_sha256"] == INTAKE and plan["utility_sha256"] == UTILITY,
         "Original intake controls changed")
    hp = pin(repo, plan["intake_path"], INTAKE)
    pin(repo, plan["utility_path"], UTILITY)
    need("P196." + expected["namespace"] not in modules, "Output already accepted")
    production = asm.pair_binding(D3, modules)
    for key in ("source_sha256", "object_sha256"):
        need(production[key] == expected["predicate_" + key], "Production pair mismatch")
    packed = asm.pair_binding(asm.PACKED, modules)
    need(packed["source_sha256"] == asm.PACKED_SOURCE_SHA
         and packed["object_sha256"] == asm.PACKED_OBJECT_SHA, "Packed API changed")
    gates = {}
    for item in index["gates"]:
        need(set(item) == {"directory", "master_sha256", "context_sha256", "source_plan_sha256"},
             "Unexpected gate index fields")
        rel = asm.relative(item["directory"]).as_posix()
        master, ma = read(rel + "/execution.json", item["master_sha256"])
        context, co = read(rel + "/native_context.json", item["context_sha256"])
        source_plan, sp = read(rel + "/source_pins.json", item["source_plan_sha256"])
        need(master["status"] in ("passed", "failed") and context == master["native_context"],
             "Nonterminal master or context mismatch")
        key = ma["sha256"]
        need(key not in gates, "Duplicate original master")
        gates[key] = dict(directory=rel, master=master, master_pin=ma,
                          context_pin=co, source_plan_pin=sp, source_plan=source_plan)
    leaves, cursor, new_count, used = [], 0, 0, set()
    for e in expected["leaves"]:
        start, count, name = e["start"], e["count"], e["module"]
        need(start == cursor and count > 0 and start + count <= 78964, "Source coverage mismatch")
        need(e["parameter"] == PARAMETER, "Frozen universal proof parameter changed")
        b = asm.pair_binding(name, modules)
        pv = b["provenance"]
        need(b["source_sha256"] == e["source_sha256"] and b["endpoints"] == [e["endpoint"]]
             and pv["source_commit"] == e["expected_source_commit"], "Frozen source identity mismatch")
        need(pv["original_source_binding"]["bytes"] == e["bytes"], "Frozen source length mismatch")
        if e["status"] == "ALREADY_ACCEPTED_FROM_ACTUAL516":
            need(b["object_sha256"] == e["object_sha256"]
                 and pv["master_sha256"] == e["master_sha256"]
                 and pv["target_receipt_sha256"] == e["target_receipt_sha256"]
                 and pv["native_run_id"] == e["expected_native_run_id"], "Old accepted evidence changed")
        else:
            need(e["status"] == "SOURCE_FROZEN_NATIVE10_UNCOMPILED"
                 and not any(k in e for k in ("object_sha256", "master_sha256", "target_receipt_sha256")),
                 "Future acceptance evidence must not appear in source expectations")
            need(pv["source_commit"] == NEW_SOURCE and pv["source_tree"] == NEW_TREE,
                 "New leaf does not originate from the frozen source")
            new_count += 1
        need(pv["master_sha256"] in gates, "Missing actual original master")
        gate = gates[pv["master_sha256"]]
        used.add(pv["master_sha256"])
        if e["status"] == "SOURCE_FROZEN_NATIVE10_UNCOMPILED":
            need(gate["source_plan_pin"]["sha256"] == NEW_PLAN,
                 "New leaf original source plan differs")
        target = gate["master"]["targets"].get(name)
        need(isinstance(target, dict), "Leaf missing from original master")
        match = re.fullmatch(r"strict-build-([0-9]+)", target.get("build",{}).get("name",""))
        need(match is not None, "Original stage index missing")
        number = str(int(match.group(1)))
        tp = pin(root, gate["directory"] + "/target-" + number + ".json")
        logs = {}
        for kind, prefix in (("build","strict-build-"),("replay","official-same-object-replay-"),
                             ("endpoint_audit","audit-imported-endpoints-")):
            need(target[kind]["name"] == prefix + number, "Inconsistent original stage index")
            logs[kind] = pin(root, gate["directory"] + "/" + prefix + number + ".log")
        leaf = dict(start=start,count=count,module=name,endpoint=e["endpoint"],
                    predicate=expected["predicate"],parameter=PARAMETER,
                    source_sha256=b["source_sha256"],object_sha256=b["object_sha256"],
                    receipt=tp,master=gate["master_pin"],native_context=gate["context_pin"],
                    source_plan=gate["source_plan_pin"],logs=logs)
        asm.accepted_receipt(root, leaf, modules, observed, INTAKE)
        leaves.append(leaf)
        cursor += count
    need(cursor == 78964 and len(leaves) == 80 and new_count == 77, "Incomplete actual leaf acceptance")
    need(used == set(gates), "Unrelated original gate supplied")
    manifest = dict(schema="e8-validrange-passed-leaves-v1",profile="depth3_source",
                    namespace=expected["namespace"],predicate=expected["predicate"],
                    parameter=PARAMETER,total=78964,
                    predicate_source_sha256=production["source_sha256"],
                    predicate_object_sha256=production["object_sha256"],
                    accepted=dict(directory=ad,helper=hp,source_plan_sha256=pp["sha256"],
                                  receipt_sha256=rp["sha256"],modules_sha256=mp["sha256"],pairs=len(modules)),
                    leaves=leaves)
    for name,(wanted,size) in observed.items():
        v=Path(name).read_bytes()
        need(len(v)==size and sha(v)==wanted,"Input changed during preparation")
    out=Path(args.out).absolute()
    need(out==out.resolve() and not out.exists() and not out.is_symlink(),"Output must be fresh")
    out.mkdir(parents=True)
    raw=(json.dumps(manifest,indent=2,sort_keys=True)+"\n").encode()
    target=out/"input_manifest.json"
    with target.open("xb") as f:f.write(raw)
    need(target.read_bytes()==raw,"Output readback mismatch")
    report=dict(schema="e8-complete-d3-passed-manifest-preparation-v1",
                status="ACTUAL80_ACCEPTED_LEAVES_BOUND_ASSEMBLER_NOT_RUN",
                producer_sha256=sha(Path(__file__).read_bytes()),assembler_sha256=ASSEMBLER,
                expected_sources_sha256=EXPECTED,gate_index_sha256=sha(gr),
                manifest_sha256=sha(raw),manifest_bytes=len(raw),leaf_count=80,
                common_intake_pairs=len(modules),assembler_invocations=0,intake_invocations=0,
                compiler_or_checker_calls=0,predicate_or_graph_queries=0,
                exact_input_files={k:dict(sha256=v[0],bytes=v[1]) for k,v in sorted(observed.items())})
    with (out/"manifest_build_receipt.json").open("x") as f:
        json.dump(report,f,indent=2,sort_keys=True);f.write("\n")
    print(json.dumps({k:v for k,v in report.items() if k!="exact_input_files"}))

if __name__ == "__main__":
    main()
