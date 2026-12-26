#!/usr/bin/env python3
"""Freeze new source contracts and existing import pins without proof execution."""
import hashlib
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parent
WORK = ROOT.parent
NATIVE = WORK / "anchored_successor_normalization/native/lean"
MODULE = "P196.FoldedDFAMonitor.AnchoredReachableOrder.ProfileCollectorReverse"
DEPENDENCY = "P196.FoldedDFAMonitor.AnchoredReachableOrder.InactiveTailProfileWitness"
NAMESPACE = "Agent104.DFASafety.AnchoredReachableOrder.InactiveTail.ProfileWitness.CollectorReverse"
SOURCE_SHA = "1b820d4a810bfbe939b41f72a18b2f6efc5713ce88b243731efc14070a0fd06c"
REPORT_SHA = "b37586a340671fb9ee2326552162bc09349ea8f4411a0e267246d86b026a31ee"
COUNTS_SHA = "463033af3da544510209ca7895e4b2af56209543fe255a432f370ecba9fb4689"
TABLE_SHA = "5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86"
ENDPOINTS = [NAMESPACE + "." + s for s in ("group_reverse_clause_iff",
    "route_reverse_clause_iff", "canonical_reverse_rows", "concrete_profile_reverse_witness")]

def need(value, message):
    if not value:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def describe(raw):
    return {"bytes": len(raw), "sha256": sha(raw), "git_blob":
        hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}

def encode(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def main():
    packet = ROOT / "source_packet"
    need(not packet.exists(), "Preserve the first source packet")
    source = (ROOT / "lean" / (MODULE.replace(".", "/") + ".lean")).read_bytes()
    need(sha(source) == SOURCE_SHA, "New source differs")
    need(re.findall(r"^#print axioms (\w+)$", source.decode(), re.M) ==
         [e.rsplit(".", 1)[1] for e in ENDPOINTS], "Endpoint order differs")
    need(re.findall(r"^import (\S+)$", source.decode(), re.M) == [DEPENDENCY], "Import differs")
    need(not re.search(r"\b(sorry|admit|native_decide)\b", source.decode()), "Unsupported token")
    report_raw = (WORK / "inactive_tail_concrete_witness/verification.json").read_bytes()
    need(sha(report_raw) == REPORT_SHA, "Accepted report differs")
    report = json.loads(report_raw)
    need((report["status"], report["module_count"], report["fresh_kernel_replays"],
          report["fresh_endpoint_audits"], report["incomplete_modules"]) ==
         ("PASS", 1, 1, 9, 0), "Accepted ProfileWitness receipt missing")
    own = report["modules"][0]
    need(own["module"] == DEPENDENCY, "Direct dependency differs")
    pins = dict(report["accepted_module_pins"])
    need(len(pins) == 76 and DEPENDENCY not in pins, "Inherited pins differ")
    pins[DEPENDENCY] = {"source": own["source_sha256"], "object": own["object_sha256"]}
    rows, imports = [], {}
    for module, pin in sorted(pins.items()):
        path = NATIVE / (module.replace(".", "/") + ".lean")
        raw, obj = path.read_bytes(), path.with_suffix(".olean").read_bytes()
        need(sha(raw) == pin["source"] and sha(obj) == pin["object"] and len(obj) >= 64,
             "Accepted source/object mismatch: " + module)
        deps = re.findall(r"^import (P196\.\S+)$", raw.decode(), re.M)
        imports[module] = deps
        rows.append({"module": module, "source": str(path.relative_to(WORK)),
            "source_sha256": sha(raw), "source_bytes": len(raw),
            "source_git_blob": describe(raw)["git_blob"],
            "object": str(path.with_suffix(".olean").relative_to(WORK)),
            "object_sha256": sha(obj), "object_bytes": len(obj), "direct_p196_imports": deps})
    reached = set()
    def visit(module):
        need(module in imports, "Unbound import: " + module)
        if module not in reached:
            reached.add(module)
            for dep in imports[module]:
                visit(dep)
    visit(DEPENDENCY)
    need(reached == set(pins) and len(reached) == 77, "Exact accepted closure differs")
    counts_raw = (ROOT / "saved_table_counts.json").read_bytes()
    table_raw = (WORK / "root_profile_quotient_encoder/quotient_table.json").read_bytes()
    need(sha(counts_raw) == COUNTS_SHA and sha(table_raw) == TABLE_SHA, "Saved data differs")
    counts = json.loads(counts_raw)
    payloads = {"ProfileCollectorReverse.lean.txt": source,
        "accepted_api/profile_witness_verification.json": report_raw,
        "saved_table/quotient_table.json": table_raw,
        "saved_table/saved_table_counts.json": counts_raw,
        "count_saved_table.py": (ROOT / "count_saved_table.py").read_bytes(),
        "dedup_record.json": (ROOT / "dedup_record.json").read_bytes(),
        "prepare_source_packet.py": Path(__file__).read_bytes(),
        "native_sources/incoming_profile_adapter.py.txt":
            (WORK / "root_profile_quotient_encoder/incoming_profile_adapter.py").read_bytes()}
    api_modules = [DEPENDENCY] + ["P196.FoldedDFAMonitor.NativeEncodingCompleteness." + s
        for s in ("SourceUnionNativeClosure", "SourceUnionFactorTable",
                  "IncomingProfileQuotient", "IncomingProfileQuotientTable")]
    apis = []
    for module in api_modules:
        raw = (NATIVE / (module.replace(".", "/") + ".lean")).read_bytes()
        name = "accepted_api/" + module.rsplit(".", 1)[1] + ".lean.txt"
        payloads[name] = raw
        apis.append({"module": module, "snapshot": name, **describe(raw),
                     "object_sha256": pins[module]["object"]})
    payloads["import_inventory.json"] = encode({
        "schema": "p196-profile-collector-reverse-import-inventory-v1",
        "status": "EXACT_ACCEPTED_SOURCE_OBJECT_READBACK_NO_PROOF_EXECUTION",
        "direct_imports": [DEPENDENCY], "accepted_dependency_modules": 77,
        "prospective_total_module_closure": 78, "modules": rows,
        "primary_report": {"path": "accepted_api/profile_witness_verification.json",
                           **describe(report_raw)},
        "accepted_dependency_compiles": 0, "accepted_dependency_replays": 0, "ledger_writes": 0})
    payloads["endpoint_plan.json"] = encode({
        "schema": "p196-profile-collector-reverse-source-endpoint-plan-v1",
        "status": "UNCOMPILED_SOURCE_PREPARATION", "module": MODULE,
        "namespace": NAMESPACE, "module_count": 1, "endpoint_count": 4, "endpoints": ENDPOINTS,
        "source": {"path": "ProfileCollectorReverse.lean.txt", **describe(source)},
        "direct_imports": [DEPENDENCY], "accepted_apis": apis,
        "accepted_dependency_modules": 77, "prospective_total_module_closure": 78,
        "new_finite_table_checks": 0, "new_proof_calls": 0, "old_proof_replays": 0,
        "solver_calls": 0, "allowed_axioms": ["propext", "Classical.choice", "Quot.sound"],
        "first_gate": "PENDING_INDEPENDENT_SOURCE_AND_NEW_EXECUTION_BOUNDARY_REVIEW",
        "invariant_existence_asserted": False, "full_native_cnf_equivalence_claimed": False,
        "p196_status": "UNRESOLVED"})
    payloads["semantic_contract.json"] = encode({
        "schema": "p196-profile-collector-reverse-semantic-contract-v1",
        "status": "SOURCE_REVIEW_PENDING_FIRST_LEAN_VERIFICATION",
        "module": MODULE, "source_sha256": SOURCE_SHA,
        "group_clause": "not group(sources,a,b) OR exists i in sources, rc(i,a,b)",
        "route_clause": "not y(target,letter,a,b) OR exists (sources,out) in targetApplications(target,letter), z(sources,out,a,b)",
        "allocated_families": {
            "group": "sources in Table.sourceGroups and length(sources) != 1",
            "route": "(target,letter) in Table.targetInputPairs and length(Table.targetApplications(target,letter)) != 1"},
        "coordinates": "All ordered a,b in Fin N; diagonal and inactive coordinates included",
        "canonical_group": "SourceUnion.groupFromRc rc",
        "canonical_route": "IncomingProfile.Quotient.routesFromZ Table.rep z",
        "canonical_route_finite_bridge": "IncomingProfile.Quotient.Table.collectedRoute_iff",
        "same_witness_source": "ProfileWitness.concrete_profile_witness",
        "original_premises": ["ReachableNormal M K", "Closed M", "Safe M"],
        "same_witness_conclusions_retained": ["CanonicalTail(resetTail M K,K)",
            "IncomingProfile.Quotient.Rows including all45 original finish sources",
            "ProfileSupport K", "checkSafetyRows(booleanOfDFA(resetTail M K),raw)=true",
            "ProfileGuards K", "CutoffGuard K for every raw entry"],
        "same_N_K_Rc_Z_last_raw": True, "cutoff_fixed_in_advance": False,
        "existing_26_group_singletons_unchanged": True,
        "existing_4_route_singletons_unchanged": True,
        "root_owned_numeric_adapter": "reverse_profile_collectors/",
        "existing_ID_contract": {
            "group_key": "('SuGroup',a,b,sources)",
            "group_source_key": "('Rc',a,b,states[rep[i]])",
            "route_key": "('SuY',a,b,states[target],letter)",
            "route_source_key": "('SuZ',a,b,sources,out)",
            "allocation": "Lookup pre-existing IDs only; no variable allocator call",
            "singleton_aliases": "Keep original aliases; emit no omitted collector row",
            "group_order": "Source tuples sorted, source indices in the saved tuple order",
            "route_order": "Targets/input sorted, then output ascending",
            "logical_order_scope": "The semantic clause uses finite membership/existence; literal permutation preserves its meaning"},
        "saved_table_count_receipt": {"path": "saved_table/saved_table_counts.json",
                                      **describe(counts_raw)},
        "formula_counts": {"group_clauses": "12*N^2", "route_clauses": "58*N^2",
            "total_clauses": "70*N^2", "total_literals": "405*N^2",
            "new_variables": 0, "maximum_clause_length": 12},
        "at_states36": counts["at_states36"],
        "limits": ["Not an assertion about arbitrary previously selected collector assignments",
            "Not a full numeric-DIMACS or native-CNF equivalence theorem",
            "No seed or invariant-existence premise is discharged here",
            "Table counts are a saved-data projection, not a new finite Lean reduction",
            "Final constructor source/ID correspondence and execution guard need separate review"]})
    payloads["README.md"] = ("# ProfileCollectorReverse source preparation\n\n"
        "Status: UNCOMPILED; one new module and four planned endpoints.\n\n"
        "The source adds semantic reverse-OR rows for allocated non-singleton SuGroup and SuY collectors. "
        "The accepted groupFromRc definition and collectedRoute_iff supply their meanings. "
        "The final theorem appends both row families to the same accepted concrete_profile_witness, "
        "retaining N, K, Rc, Z, last, raw, support, safety, guards and all45 finish sources.\n\n"
        "The saved-table projection gives70*N^2 clauses,405*N^2 literals, no new variables, and maximum "
        "clause length12. At N36 this is90720 clauses and524880 literals. No adapter, solver, proof or "
        "control ran to prepare this packet.\n\n"
        "The endpoint plan and semantic contract fix the new scope. The import inventory binds77 "
        "existing accepted source/object pairs without recompilation or replay. The historical table "
        "status remains unchanged; the actual ProfileWitness report separately binds its accepted "
        "table dependency. Numeric-ID integration and first verification are separate pending gates.\n").encode()
    payloads["source_manifest.json"] = encode({
        "schema": "p196-profile-collector-reverse-source-manifest-v1",
        "status": "SOURCE_ONLY_UNCOMPILED", "module": MODULE,
        "module_count": 1, "endpoint_count": 4, "source_sha256": SOURCE_SHA,
        "files": {name: describe(raw) for name, raw in sorted(payloads.items())},
        "new_proof_calls": 0, "accepted_proof_replays": 0, "native_queries": 0,
        "clause_emissions": 0, "controls_repeated": 0})
    for name, raw in sorted(payloads.items()):
        target = packet / name
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as handle:
            handle.write(raw)
    for name, raw in payloads.items():
        need((packet / name).read_bytes() == raw, "Packet readback differs: " + name)
    readback = {"schema": "p196-profile-collector-reverse-source-readback-v1",
        "status": "PASS_SOURCE_BYTES_AND_ACCEPTED_IMPORT_BINDINGS_PENDING_NEW_PROOF",
        "module_count": 1, "endpoint_count": 4, "accepted_dependency_modules": 77,
        "files": {name: describe(raw) for name, raw in sorted(payloads.items())},
        "file_count": len(payloads), "total_bytes": sum(map(len, payloads.values())),
        "new_proof_calls": 0, "accepted_proof_replays": 0, "native_queries": 0,
        "clause_emissions": 0, "old_controls_repeated": 0}
    with (ROOT / "source_readback.json").open("xb") as handle:
        handle.write(encode(readback))
    print(json.dumps({"status": readback["status"], "files": len(payloads),
        "bytes": readback["total_bytes"], "source_sha256": SOURCE_SHA,
        **{k + "_sha256": sha(payloads[k + ".json"]) for k in
            ("endpoint_plan", "source_manifest", "import_inventory", "semantic_contract")},
        "readback_sha256": sha(encode(readback))}, sort_keys=True))

if __name__ == "__main__":
    main()
