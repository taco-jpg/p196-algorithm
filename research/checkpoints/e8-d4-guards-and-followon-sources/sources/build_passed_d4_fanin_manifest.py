#!/usr/bin/env python3
"""Bind the233 frozen D4 source identities to actual passed fan-in evidence.
This prepares metadata only. The pinned32e assembler must separately call
the fixed1ecad recovered API before it emits any Lean assembly source.
"""
from pathlib import Path
import argparse, hashlib, importlib.util, json, re, sys
sys.dont_write_bytecode = True
EXPECTED = "62660ad9f48c10f7798314532e68098725a9495ebbf1a5e13e2f36388f360590"
EXPECTED_BYTES = 300625
ASSEMBLER = "32e71b15b0c64058f49d097ff24ed8834a9dac5790bc6fd47ec0696136ad1874"
ASSEMBLER_BYTES = 26990
INTAKE = "1ecad6b7d83448c5185b0948ba10ea759337789564cb248c7948e63ccecb14fb"
INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_d4_fanin.py"
ORIGINAL_INTAKE = "b00ded0f016cd8bf14b60db3b61597580caf707e00c4d7cff387ed5b037edd4d"
ORIGINAL_INTAKE_PATH = "research/ci/e8_prefix_certificate_recovery/intake_native_targets.py"
UTILITY = "3207a1388235d7cb4f44a6e573226b261992a640b61e5eb9d2bf7cadae0940a9"
UTILITY_PATH = "research/ci/d13_spatial4_periodfree/gate.py"
D4 = "P196.NeutralNineCap.EightBulkDepthChainProduction.Depth4"
D4_SOURCE = "100d226a5b260c9a29a746599762c9a55bbc9ca92c0a7c7218a98cd8678e62b7"
RETAINED2 = "P196.NeutralNineCap.RangeAssemblies.DepthTwoRetained"
PARAMETER = "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
PROFILE = "depth4_source"
PREDICATE = "NeutralNineCap.EightBulkDepthChainProduction.sourceCheck4"
NAMESPACE = "NeutralNineCap.RangeAssemblies.DepthFourSource"
TOTAL, LEAF_COUNT = 237443, 233
COMMON_PARENT_KIND = "UNCHANGED_COMMON_PARENT_BINDING"
COHORT_KIND = "UNCHANGED_ORIGINAL_PASSED_NATIVE_TARGET"
NATIVE_KIND = "INDIVIDUAL_PASSED_TARGET_FROM_PINNED_NATIVE_BATCH"
FANIN_STATUS = "EXACT_MULTIPARENT_D3_D4_BINDINGS_RESTORED_NO_PROOF_EXECUTION"
ORIGINAL_STATUS = "EXACT_SOURCE_BOUND_PASSED_TARGETS_RESTORED_NO_PROOF_EXECUTION"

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
                 "intake-membership-sha256", "gate-index", "gate-index-sha256", "out"):
        ap.add_argument("--" + name, required=True)
    ap.add_argument("--accepted-pairs", required=True, type=int)
    args = ap.parse_args()
    need(not sys.flags.optimize, "Optimized Python is not permitted")
    repo, root = Path(args.repo).resolve(), Path(args.evidence_root).resolve()
    need(Path(args.repo).absolute() == repo and repo.is_dir()
         and Path(args.evidence_root).absolute() == root and root.is_dir(),
         "Canonical existing repository and evidence roots required")
    ep, ag, gi = map(lambda x: Path(x).absolute(),
                     (args.expected_leaves, args.assembler, args.gate_index))
    for p in (ep, ag, gi):
        need(p == p.resolve() and p.is_file() and not p.is_symlink(), "Linked input")
    er, ar, gr = ep.read_bytes(), ag.read_bytes(), gi.read_bytes()
    need(sha(er) == EXPECTED and len(er) == EXPECTED_BYTES
         and sha(ar) == ASSEMBLER and len(ar) == ASSEMBLER_BYTES,
         "Frozen D4 source inventory or reviewed assembler changed")
    for value in (args.gate_index_sha256, args.intake_source_plan_sha256,
                  args.intake_receipt_sha256, args.intake_modules_sha256,
                  args.intake_membership_sha256):
        need(re.fullmatch(r"[0-9a-f]{64}", value), "Malformed actual input digest")
    need(sha(gr) == args.gate_index_sha256, "Gate index pin mismatch")
    expected, index = parse(er), parse(gr)
    need(expected["schema"] == "e8-existing233-d4-source-cohort-inventory-v1"
         and expected["status"] == "SOURCE_METADATA_ONLY_NO_ACCEPTANCE"
         and expected["modules"] == LEAF_COUNT and expected["indices"] == TOTAL
         and len(expected["records"]) == LEAF_COUNT, "Wrong frozen D4 source universe")
    need(index["schema"] == "e8-original-gate-directory-index-v1"
         and isinstance(index["gates"], list) and 0 < len(index["gates"]) <= LEAF_COUNT,
         "Wrong or unbounded original gate index")
    spec = importlib.util.spec_from_file_location("reviewed_32e_metadata_api", ag)
    asm = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(asm)
    observed = {str(p): (sha(v), len(v)) for p,v in ((ep,er),(ag,ar),(gi,gr))}
    self_path = Path(__file__).resolve()
    self_raw = self_path.read_bytes()
    observed[str(self_path)] = (sha(self_raw), len(self_raw))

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
    membership, me = read(ad + "/membership.json", args.intake_membership_sha256)
    need(isinstance(modules, dict) and isinstance(membership, dict)
         and set(membership) == set(modules), "Exact combined map/membership required")
    need(args.accepted_pairs > 0 and len(modules) == receipt["pairs"] == args.accepted_pairs,
         "Caller-supplied actual pair count must match the completed intake and map")
    need(receipt["schema"] == "e8-native-d3-d4-fanin-receipt-v1"
         and receipt["status"] == FANIN_STATUS and receipt["execution_mode"] == "metadata_only"
         and receipt["modules_sha256"] == mp["sha256"]
         and receipt["source_plan_sha256"] == pp["sha256"], "Completed fan-in receipt required")
    need(receipt["compilers_invoked"] == receipt["checkers_invoked"]
         == receipt["graph_queries_invoked"] == 0
         and receipt["new_mathematical_results_in_this_intake"] == 0
         and receipt["all_original_chains_preserved"] is True
         and receipt["original_entries_unchanged"] is True,
         "Fan-in cannot claim a new proof or replace original entries")
    need(not any(k in receipt for k in ("master", "chain_length", "completed_targets", "workflow_run")),
         "Synthetic fan-in master or serial chain is forbidden")
    own = receipt["own_file_bindings"]
    for filename, record in (("source_pins.json", pp), ("modules.json", mp), ("membership.json", me)):
        need(own[filename] == {"bytes": record["bytes"], "sha256": record["sha256"]},
             "Actual receipt does not bind own metadata bytes: " + filename)
    need(plan["schema"] == "e8-native-d3-d4-fanin-plan-v1"
         and plan["execution_mode"] == "metadata_only"
         and plan["status"] == "ACTUAL_ORIGINAL_RECORDS_BOUND_PENDING_FANIN",
         "Actual fixed fan-in plan required")
    need(plan["intake_path"] == INTAKE_PATH and plan["intake_sha256"] == INTAKE
         and plan["utility_path"] == UTILITY_PATH and plan["utility_sha256"] == UTILITY,
         "Reviewed fan-in or original utility changed")
    need(plan["original_native_intake"] == {
             "path": ORIGINAL_INTAKE_PATH, "sha256": ORIGINAL_INTAKE, "bytes": 49311},
         "Original b00 implementation changed")
    need(plan["d4_source_inventory"]["sha256"] == EXPECTED
         and plan["d4_source_inventory"]["bytes"] == EXPECTED_BYTES,
         "Fan-in plan uses another D4 inventory")
    hp = pin(repo, plan["intake_path"], INTAKE)
    original_hp = pin(repo, ORIGINAL_INTAKE_PATH, ORIGINAL_INTAKE)
    need(original_hp["bytes"] == 49311, "Original b00 length changed")
    pin(repo, plan["utility_path"], UTILITY)
    need("P196." + NAMESPACE not in modules, "Output already accepted")
    production = asm.pair_binding(D4, modules)
    need(production["source_sha256"] == D4_SOURCE
         and asm.PROFILES[PROFILE] == (D4, PREDICATE, TOTAL, True)
         and asm.SPLIT_SOURCE_SHA256[D4] == D4_SOURCE, "Production source/profile mismatch")
    packed = asm.pair_binding(asm.PACKED, modules)
    need(packed["source_sha256"] == asm.PACKED_SOURCE_SHA
         and packed["object_sha256"] == asm.PACKED_OBJECT_SHA, "Packed API changed")

    # Read the preserved original parent metadata, never reconstruct it.
    common = plan["common_parent"]
    need(set(common) == {"pairs", "source_plan_sha256", "intake_receipt_sha256", "modules_sha256"}
         and type(common["pairs"]) is int and common["pairs"] > 0, "Exact original parent tuple required")
    parent_prefix = ad + "/provenance/common_parent"
    parent_plan, parent_pp = read(parent_prefix + "/source_pins.json", common["source_plan_sha256"])
    parent_receipt, parent_rp = read(parent_prefix + "/intake_receipt.json", common["intake_receipt_sha256"])
    parent_modules, parent_mp = read(parent_prefix + "/modules.json", common["modules_sha256"])
    need(parent_plan["intake_path"] == ORIGINAL_INTAKE_PATH
         and parent_plan["intake_sha256"] == ORIGINAL_INTAKE
         and parent_receipt["status"] == ORIGINAL_STATUS
         and parent_receipt["source_plan_sha256"] == parent_pp["sha256"]
         and parent_receipt["modules_sha256"] == parent_mp["sha256"]
         and parent_receipt["pairs"] == len(parent_modules) == common["pairs"],
         "Original completed common-parent metadata differs")
    need(receipt["original_common_parent"] == common
         and receipt["reused_existing_pair_count"] == len(parent_modules)
         and receipt["accepted_target_count"] == len(modules) - len(parent_modules),
         "Actual parent/new union counts differ")
    need(set(parent_modules) <= set(modules)
         and all(modules[n] == b and membership[n] == {"kind": COMMON_PARENT_KIND}
                 for n,b in parent_modules.items()),
         "Common-parent entries must remain verbatim, with original membership")
    need(all(membership[n].get("kind") == COHORT_KIND for n in set(modules) - set(parent_modules)),
         "Nonparent entry has an unknown membership kind")
    cohorts = {}
    need(isinstance(plan["cohorts"], list) and 2 <= len(plan["cohorts"]) <= 239,
         "Fixed fan-in cohort bounds changed")
    for cohort in plan["cohorts"]:
        need(set(cohort) == {"id", "intake", "transport_artifact", "target_order"},
             "Unexpected original cohort fields")
        cid = cohort["id"]
        need(isinstance(cid, str) and re.fullmatch(r"[a-z][a-z0-9_]{0,63}", cid)
             and cid != "parent" and cid not in cohorts, "Invalid or duplicate cohort id")
        need(isinstance(cohort["target_order"], list)
             and 0 < len(cohort["target_order"]) <= 239
             and len(set(cohort["target_order"])) == len(cohort["target_order"]),
             "Original cohort order changed")
        cohorts[cid] = cohort
    shared = plan["shared_source"]
    need(set(shared) == {"base_commit", "source_commit", "source_tree", "bundle_sha256", "bundle_bytes"}
         and shared["base_commit"] == asm.NATIVE_BASE
         and receipt["shared_source"] == shared
         and receipt["original_intake_direct_validation_calls"] == len(cohorts) + 1,
         "Actual shared freeze or original-validation count differs")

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
        gates[key] = dict(directory=rel, master=master, master_pin=ma, context=context,
                          context_pin=co, source_plan_pin=sp, source_plan=source_plan)
    leaves, cursor, inherited_count, new_count, used = [], 0, 0, 0, set()
    seen_names, seen_endpoints, origins = set(), set(), {}
    membership_keys = {"kind", "cohort_id", "native_run_id", "original_target_index",
                       "original_master_sha256", "original_source_plan_sha256",
                       "original_context_sha256", "original_target_receipt_sha256"}
    for ordinal, e in enumerate(expected["records"]):
        r, name = e["range"], e["module"]
        start, count = asm.nat(r["start"]), asm.nat(r["count"])
        need(e["index"] == ordinal and start == cursor and count > 0 and start + count <= TOTAL,
             "Frozen source coverage/order mismatch")
        need(r == {"kind": "source", "depth": 4, "start": start, "count": count, "parameter": PARAMETER},
             "Frozen predicate depth or universal proof parameter changed")
        need(name == f"P196.NeutralNineCap.DepthChainProduction.Depth4.Source{start:06d}Count{count:06d}"
             and e["endpoint"] == name[5:] + ".valid"
             and name not in seen_names and e["endpoint"] not in seen_endpoints,
             "Frozen source/endpoint name or unique interval binding differs")
        need(e["status"] == "UNCOMPILED_SOURCE_ONLY"
             and not any(k in e for k in ("object_sha256", "master_sha256", "target_receipt_sha256")),
             "Historical inventory must remain source-only")
        seen_names.add(name); seen_endpoints.add(e["endpoint"])
        b = asm.pair_binding(name, modules)
        pv, member = b["provenance"], membership[name]
        need(b["source_sha256"] == e["source"]["sha256"]
             and b["imports"] == [D4, RETAINED2] and b["endpoints"] == [e["endpoint"]],
             "Frozen source/import/endpoint identity mismatch")
        sb = pv["original_source_binding"]
        need(sb["module"] == name and sb["path"] == e["source_plan_path"]
             and sb["sha256"] == e["source"]["sha256"] and sb["bytes"] == e["source"]["bytes"]
             and sb["imports"] == b["imports"] and sb["endpoints"] == b["endpoints"]
             and sb["range"] == r and sb["private_intervals"] == e["private_intervals"],
             "Original source-plan binding differs from the fixed inventory")
        need(pv["master_sha256"] in gates, "Missing actual original master")
        gate = gates[pv["master_sha256"]]
        used.add(pv["master_sha256"])
        target = gate["master"]["targets"].get(name)
        need(isinstance(target, dict), "Leaf missing from original master")
        match = re.fullmatch(r"strict-build-([0-9]+)", target.get("build",{}).get("name",""))
        need(match is not None, "Original stage index missing")
        target_index = int(match.group(1))
        number = str(target_index)
        tp = pin(root, gate["directory"] + "/target-" + number + ".json")
        logs = {}
        for kind, prefix in (("build","strict-build-"),("replay","official-same-object-replay-"),
                             ("endpoint_audit","audit-imported-endpoints-")):
            need(target[kind]["name"] == prefix + number, "Inconsistent original stage index")
            logs[kind] = pin(root, gate["directory"] + "/" + prefix + number + ".log")
        order, completed = gate["source_plan"]["target_order"], gate["master"]["completed_targets"]
        need(completed == order[:len(completed)] and target_index < len(completed)
             and completed[target_index] == name, "Leaf is not the original indexed passed prefix")
        leaf = dict(start=start,count=count,module=name,endpoint=e["endpoint"],
                    predicate=PREDICATE,parameter=PARAMETER,
                    source_sha256=b["source_sha256"],object_sha256=b["object_sha256"],
                    receipt=tp,master=gate["master_pin"],native_context=gate["context_pin"],
                    source_plan=gate["source_plan_pin"],logs=logs)
        # This exact existing API retains every original stage/log/axiom,
        # source/context/receipt, same-object, and predecessor dependency check.
        asm.accepted_receipt(root, leaf, modules, observed, INTAKE)
        if name in parent_modules:
            need(b == parent_modules[name] and member == {"kind": COMMON_PARENT_KIND},
                 "Inherited leaf differs from its actual original parent")
            inherited_count += 1
        else:
            need(set(member) == membership_keys and member["kind"] == COHORT_KIND
                 and member["cohort_id"] in cohorts and pv["kind"] == NATIVE_KIND,
                 "Unknown new-cohort membership/provenance")
            cohort = cohorts[member["cohort_id"]]
            artifact = cohort["transport_artifact"]
            master, context, proof_plan = gate["master"], gate["context"], gate["source_plan"]
            need(type(member["original_target_index"]) is int
                 and member["original_target_index"] == target_index
                 and member["native_run_id"] == master["native_run_id"] == pv["native_run_id"]
                 and member["original_master_sha256"] == gate["master_pin"]["sha256"] == pv["master_sha256"]
                 and member["original_context_sha256"] == gate["context_pin"]["sha256"] == pv["native_context_sha256"]
                 and member["original_source_plan_sha256"] == gate["source_plan_pin"]["sha256"]
                 and member["original_target_receipt_sha256"] == tp["sha256"] == pv["target_receipt_sha256"],
                 "New leaf membership differs from its actual original evidence")
            need(order == cohort["target_order"] and completed == artifact["accepted_target_order"]
                 and artifact["execution_mode"] == "native"
                 and artifact["execution_sha256"] == member["original_master_sha256"]
                 and artifact["native_context_sha256"] == member["original_context_sha256"]
                 and artifact["source_plan_sha256"] == member["original_source_plan_sha256"]
                 and artifact["accepted_targets"][name]["receipt_sha256"] == tp["sha256"],
                 "Original cohort transport/order/receipt binding differs")
            need(master["verified_import_bindings"] == parent_modules
                 and master["native_input_contract"] == proof_plan["native_input"] == common
                 and {"pairs": artifact["baseline_pair_count"],
                      "source_plan_sha256": artifact["baseline_source_plan_sha256"],
                      "intake_receipt_sha256": artifact["baseline_intake_receipt_sha256"],
                      "modules_sha256": artifact["baseline_modules_sha256"]} == common,
                 "New leaf was not checked against the same actual common parent")
            need(proof_plan["intake_path"] == ORIGINAL_INTAKE_PATH
                 and proof_plan["intake_sha256"] == ORIGINAL_INTAKE
                 and proof_plan["utility_sha256"] == UTILITY,
                 "Original cohort input controls changed")
            for key in ("source_commit", "source_tree"):
                need(master[key] == context[key] == pv[key] == artifact[key] == shared[key],
                     "New leaf shared source freeze differs: " + key)
            need(context["source_bundle_base_commit"] == shared["base_commit"]
                 and context["source_bundle_sha256"] == shared["bundle_sha256"]
                 and pv["native_source_binding"]["bundle_sha256"] == shared["bundle_sha256"]
                 and artifact["native_source_packet"]["bundle_sha256"] == shared["bundle_sha256"]
                 and artifact["native_source_packet"]["bundle_bytes"] == shared["bundle_bytes"],
                 "New leaf original source-bundle binding differs")
            new_count += 1
        origins[name] = dict(member)
        leaves.append(leaf)
        cursor += count
    need(cursor == TOTAL and len(leaves) == LEAF_COUNT
         and inherited_count + new_count == LEAF_COUNT, "Incomplete actual D4 leaf acceptance")
    need(used == set(gates), "Unrelated original gate supplied")
    manifest = dict(schema="e8-validrange-passed-leaves-v1",profile=PROFILE,
                    namespace=NAMESPACE,predicate=PREDICATE,
                    parameter=PARAMETER,total=TOTAL,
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
    need(not out.is_relative_to(directory) and not directory.is_relative_to(out)
         and not out.is_relative_to(repo), "Output overlaps accepted evidence or the frozen repository")
    out.mkdir(parents=True)
    raw=(json.dumps(manifest,indent=2,sort_keys=True)+"\n").encode()
    target=out/"input_manifest.json"
    with target.open("xb") as f:f.write(raw)
    need(target.read_bytes()==raw,"Output readback mismatch")
    report=dict(schema="e8-complete-d4-fanin-passed-manifest-preparation-v1",
                status="ACTUAL233_ACCEPTED_D4_LEAVES_BOUND_ASSEMBLER_NOT_RUN",
                producer_sha256=sha(self_raw),assembler_sha256=ASSEMBLER,intake_sha256=INTAKE,
                expected_sources_sha256=EXPECTED,gate_index_sha256=sha(gr),
                membership_sha256=me["sha256"],original_common_parent=common,
                manifest_sha256=sha(raw),manifest_bytes=len(raw),leaf_count=LEAF_COUNT,total=TOTAL,
                inherited_parent_leaf_count=inherited_count,new_cohort_leaf_count=new_count,
                original_gate_count=len(gates),original_leaf_membership=origins,
                combined_intake_pairs=len(modules),assembler_invocations=0,intake_invocations=0,
                compiler_or_checker_calls=0,predicate_or_graph_queries=0,
                typed_aggregate_created=False,
                exact_input_files={k:dict(sha256=v[0],bytes=v[1]) for k,v in sorted(observed.items())})
    with (out/"manifest_build_receipt.json").open("x") as f:
        json.dump(report,f,indent=2,sort_keys=True);f.write("\n")
    print(json.dumps({k:v for k,v in report.items()
                      if k not in ("exact_input_files", "original_leaf_membership")}))

if __name__ == "__main__":
    main()
