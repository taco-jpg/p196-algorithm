"""Require completed universal closure proofs before any new constructor query."""
import hashlib
import json
import os
from pathlib import Path
import re

PROJECT = "NativeClosureFactoring"
MODULES = ["P196.FoldedDFAMonitor.NativeEncodingCompleteness.FactoredNativeClosure","P196.FoldedDFAMonitor.NativeEncodingCompleteness.OutputFirstNativeClosure","P196.FoldedDFAMonitor.NativeEncodingCompleteness.NativeClosureFactorTable","P196.FoldedDFAMonitor.NativeEncodingCompleteness.SourceUnionNativeClosure","P196.FoldedDFAMonitor.NativeEncodingCompleteness.SourceUnionFactorTable"]
ENDPOINTS = ["Agent104.DFASafety.NativeVendor.Factored.native_of_factored","Agent104.DFASafety.NativeVendor.Factored.factored_of_native","Agent104.DFASafety.NativeVendor.Factored.factored_iff_native","Agent104.DFASafety.NativeVendor.Factored.closed_factored_closure_witness","Agent104.DFASafety.NativeVendor.OutputFirst.native_of_output_factored","Agent104.DFASafety.NativeVendor.OutputFirst.output_factored_of_native","Agent104.DFASafety.NativeVendor.OutputFirst.native_iff_output_factored","Agent104.DFASafety.NativeVendor.OutputFirst.closed_output_factored_witness","Agent104.DFASafety.NativeVendor.Factored.Table.sourcePairs_mem_iff","Agent104.DFASafety.NativeVendor.Factored.Table.edgeTargets_mem_iff","Agent104.DFASafety.NativeVendor.Factored.Table.collected_singleton_eq","Agent104.DFASafety.NativeVendor.Factored.Table.exact_factor_counts","Agent104.DFASafety.NativeVendor.Factored.Table.factored_clause_count","Agent104.DFASafety.NativeVendor.Factored.Table.outputSources_mem_iff","Agent104.DFASafety.NativeVendor.Factored.Table.sourceOutputPairs_mem_iff","Agent104.DFASafety.NativeVendor.Factored.Table.targetInputPairs_mem_iff","Agent104.DFASafety.NativeVendor.Factored.Table.outputCollected_singleton_eq","Agent104.DFASafety.NativeVendor.Factored.Table.exact_output_factor_counts","Agent104.DFASafety.NativeVendor.Factored.Table.output_factored_clause_count","Agent104.DFASafety.NativeVendor.SourceUnion.sourceSet_mem_iff","Agent104.DFASafety.NativeVendor.SourceUnion.output_of_source_union","Agent104.DFASafety.NativeVendor.SourceUnion.source_union_of_output","Agent104.DFASafety.NativeVendor.SourceUnion.output_iff_source_union","Agent104.DFASafety.NativeVendor.SourceUnion.native_iff_source_union","Agent104.DFASafety.NativeVendor.SourceUnion.closed_source_union_witness","Agent104.DFASafety.NativeVendor.SourceUnion.canonical_collectors","Agent104.DFASafety.NativeVendor.SourceUnion.Table.triples_mem_iff","Agent104.DFASafety.NativeVendor.SourceUnion.Table.applications_mem_iff","Agent104.DFASafety.NativeVendor.SourceUnion.Table.sourceGroups_mem_iff","Agent104.DFASafety.NativeVendor.SourceUnion.Table.targetApplications_mem_iff","Agent104.DFASafety.NativeVendor.SourceUnion.Table.collectedRoute_iff","Agent104.DFASafety.NativeVendor.SourceUnion.Table.group_singleton_eq","Agent104.DFASafety.NativeVendor.SourceUnion.Table.route_singleton_eq","Agent104.DFASafety.NativeVendor.SourceUnion.Table.exact_source_union_counts","Agent104.DFASafety.NativeVendor.SourceUnion.Table.source_union_clause_count"]
ALLOWED_AXIOMS = {"Classical.choice", "Quot.sound", "propext"}

def need(ok, message):
    if not ok:
        raise ValueError(message)

def bound_json(root, entry):
    relative = Path(entry["path"])
    need(not relative.is_absolute() and ".." not in relative.parts, "Unsafe proof receipt path")
    path = root / relative
    need(path.resolve().is_relative_to(root.resolve()), "Proof receipt leaves workspace")
    raw = path.read_bytes()
    need(len(raw) == entry["bytes"] and hashlib.sha256(raw).hexdigest() == entry["sha256"],
         "Exact proof receipt bytes differ")
    return json.loads(raw)

def check_gate(root, pin):
    root = Path(root).resolve()
    need(pin["status"] == "CANONICAL_PASS" and pin["project"] == PROJECT,
         "Universal closure equivalence/table gate is not accepted")
    need(set(pin["source_sha256"]) == set(MODULES), "Wrong five-source scope")
    report = bound_json(root, pin["primary_report"])
    need(report["status"] == "passed" and not report["errors"] and
         report["source_commit"] == pin["source_commit"] and
         report["toolchain"] == "leanprover/lean4:v4.19.0",
         "Primary proof receipt did not pass the pinned toolchain/source")
    need(report["verification_script_sha256"] == pin["verification_script_sha256"],
         "Official verifier identity differs")
    need(set(report["allowed_axioms"]) == ALLOWED_AXIOMS, "Axiom policy differs")
    for module in MODULES:
        need(report["source_modules_sha256"].get(module) == pin["source_sha256"][module],
             "Proof source fingerprint differs: " + module)
    phases = report["phases"]
    build, replay, axioms = phases["build"], phases["kernel_replay"], phases["axioms"]
    need(build["status"] == "passed" and build["selected_module_count"] == 5 and
         set(report["requested_build_modules"]) == set(MODULES), "Five-source compilation incomplete")
    need(replay["status"] == "passed" and replay["module_count"] == 5 and
         replay["incomplete_count"] == 0 and
         replay["requested_replay_count"] + replay["accepted_unchanged_count"] == 5,
         "Complete official kernel replay is required")

    need(set(replay["accepted_module_keys"]) == set(MODULES) and
         all(re.fullmatch("[0-9a-f]{64}", value) for value in replay["accepted_module_keys"].values()),
         "Accepted keys do not cover the exact source set")
    need(axioms["status"] == "passed" and axioms["endpoint_entries_checked"] == 35 and
         PROJECT in report["requested_audit_projects"], "Thirty-five endpoint audits are required")
    audit = report["endpoint_audits"][PROJECT]
    need(len(audit["requested"]) == 35 and set(audit["requested"]) == set(ENDPOINTS) and
         set(audit["observed_axioms"]) == set(ENDPOINTS), "Exact endpoint coverage differs")
    need(all(set(observed) <= ALLOWED_AXIOMS for observed in audit["observed_axioms"].values()),
         "Unapproved axiom in a closure endpoint")
    semantic = bound_json(root, pin["semantic_audit"])
    need(semantic["status"] == "PASS_BOUNDED_SYMBOLIC_CNF_SEMANTICS_NOT_A_LEAN_PROOF" and
         semantic["encoder_sha256"] == pin["encoder_sha256"] and
         semantic["clause_count"] == 6413 and semantic["true_cases"] >= 12 and
         semantic["false_cases"] >= 4 and semantic["completion_guard_pass"] is True and
         semantic["solver_imports"] == semantic["sat_calls"] == semantic["p196_constructor_queries"] ==
         semantic["arithmetic_trajectory_probes"] == semantic["lean_invocations"] == 0,
         "Bounded semantic audit is absent or belongs to another encoder")
    return {"status": "PASS_BOUND_UNIVERSAL_EQUIVALENCE_AND_FINITE_TABLE",
            "project": PROJECT, "source_commit": report["source_commit"],
            "primary_report_sha256": pin["primary_report"]["sha256"],
            "semantic_audit_sha256": pin["semantic_audit"]["sha256"],
            "encoder_sha256": pin["encoder_sha256"],
            "modules": 5, "endpoints": 35, "lean_replayed_here": False,
            "constructor_queries": 0}

def copy_gate_receipts(root, run_dir, pin):
    root, run_dir = Path(root), Path(run_dir)
    check_gate(root, pin)
    for key, name in (("primary_report", "closure_lean_gate.json"),
                      ("semantic_audit", "closure_semantic_audit.json")):
        raw = (root / pin[key]["path"]).read_bytes()
        need(hashlib.sha256(raw).hexdigest() == pin[key]["sha256"], "Proof receipt changed during copy")
        with (run_dir / name).open("xb") as handle:
            handle.write(raw)
            handle.flush()
            os.fsync(handle.fileno())

def check_run_gate(run_dir, pin):
    local = json.loads(json.dumps(pin))
    local["primary_report"]["path"] = "closure_lean_gate.json"
    local["semantic_audit"]["path"] = "closure_semantic_audit.json"
    return check_gate(Path(run_dir), local)
