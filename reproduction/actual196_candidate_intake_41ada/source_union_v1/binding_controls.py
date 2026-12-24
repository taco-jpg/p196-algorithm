#!/usr/bin/env python3
"""New source-summary binding controls only: no candidate, query, exporter or Lean."""
import ast
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import shutil
import sys

ROOT = Path(__file__).resolve().parent
EXPECTED_HELPER = "7d31529397ca4c173281dad346d1795a89802b2e974f08469006d045c7c46c11"
EXPECTED_OLD = "b67c79bcf248276d1c7cbe44c5bb19a7876f9b199882be213afbe3c166b0660e"
RECORDS = "1328e710e44ca83421e6ad049536973b80cc5932fb61ee96f14f1401e1c5b1e2"
GUARD = "b47f8d2f9c165de9958e45b27947c5e4c1099198d254e5728e7c7e7577e33726"
RESULT = ROOT / "binding_controls_result.json"

def need(ok, message):
    if not ok:
        raise ValueError(message)

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    need(__debug__, "Optimized Python is unsupported")
    need(not RESULT.exists(), "Controls already completed; reuse the receipt")
    helper_path = ROOT / "prepare_actual_candidate_source_union.py"
    before = (ROOT / "prepare_actual_candidate.before.py").read_bytes()
    after = helper_path.read_bytes()
    need(sha(before) == EXPECTED_OLD and sha(after) == EXPECTED_HELPER, "Helper source pin")
    changes = json.loads((ROOT / "patch.json").read_text())
    restored = after.decode()
    for change in reversed(changes):
        need(restored.count(change["after"]) == 1, "Patch inverse occurrence")
        restored = restored.replace(change["after"], change["before"])
    need(restored.encode() == before, "Complete old helper reconstruction")
    old_ast, new_ast = ast.parse(before), ast.parse(after)
    old_functions = {n.name: ast.dump(n, include_attributes=False) for n in old_ast.body
                     if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}
    new_functions = {n.name: ast.dump(n, include_attributes=False) for n in new_ast.body
                     if isinstance(n, (ast.FunctionDef, ast.AsyncFunctionDef))}
    changed = {name for name in old_functions if old_functions[name] != new_functions[name]}
    need(changed == {"pin_native_sources", "prepare"}, "Unexpected old function change")
    need(set(new_functions) - set(old_functions) == {"pin_source_union_evidence"}, "Unexpected addition")
    for name in ("require_candidate_terminal", "canonical_gate", "load_pinned"):
        need(old_functions[name] == new_functions[name], "Original rejection/acceptance helper changed")

    spec = importlib.util.spec_from_file_location("source_union_intake_binding_control", helper_path)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    fixture = ROOT / "fixture"
    binding = json.loads((fixture / "source_union_binding.json").read_text())
    summary = json.loads((fixture / "source_union_summary.json").read_text())
    need(binding == helper.SOURCE_UNION_PIN, "Actual accepted binding differs")
    need(sha((fixture / binding["primary_report"]["path"]).read_bytes()) ==
         "ebf278d043ec46d3600922adecdcb6023be58ec4f66afeb1f6da14a63ba1d7ea",
         "Actual full five-module receipt differs")
    cfg = {"sources": {
        "record_checker": {"path": "dfa196_search/direct35_records.py", "sha256": RECORDS},
        "source_union_gate_guard": {"path": "dfa196_search/source_union_gate.py", "sha256": GUARD},
        "independent_checker": {"files": [{"path": "vendor/check.py",
             "git_blob": "37cda11cfdb34e909dfa0174626a79e8a7c3a0be"}]},
        "source_union_lean_gate": summary},
        "source_union_gate": binding}
    run = {"records_checker_sha256": RECORDS}
    cases = []

    def invoke(config, work=fixture):
        return helper.pin_native_sources(work, config, work / "dfa196_search/direct35_records.py",
                                         RECORDS, run)

    pins = invoke(copy.deepcopy(cfg))
    expected_paths = {"dfa196_search/direct35_records.py", "dfa196_search/source_union_gate.py",
                      "dfa196_search/vendor/check.py",
                      "dfa196_search/source_union_lean_gate.json",
                      "dfa196_search/source_union_semantic_logged_summary.json"}
    need({str(p.relative_to(fixture)) for p in pins} == expected_paths, "Complete evidence pin coverage")
    need(helper.SOURCE_UNION_EVIDENCE_PATHS <= expected_paths, "Receipt preservation set")
    cases.append({"case": "actual_completed_five_source_receipt_and_summary", "status": "PASS"})
    old_schema = copy.deepcopy(cfg)
    del old_schema["source_union_gate"]
    del old_schema["sources"]["source_union_lean_gate"]
    old_pins = invoke(old_schema)
    need({str(p.relative_to(fixture)) for p in old_pins} ==
         expected_paths - helper.SOURCE_UNION_EVIDENCE_PATHS, "Ordinary source-map behavior changed")
    cases.append({"case": "ordinary_path_hash_sources_without_new_group", "status": "PASS"})

    def reject(name, mutate, file_mutation=None):
        config = copy.deepcopy(cfg)
        mutate(config)
        work = fixture
        if file_mutation is not None:
            work = ROOT / "negative_fixtures" / name
            need(not work.exists(), "Negative fixture already exists")
            shutil.copytree(fixture, work)
            file_mutation(work)
        try:
            invoke(config, work)
        except (ValueError, KeyError, TypeError) as error:
            cases.append({"case": name, "status": "REJECTED", "error": str(error)})
        else:
            raise ValueError("Corrupt input accepted: " + name)

    reject("summary_boolean_type_changed", lambda c: c["sources"]["source_union_lean_gate"].update(constructor_queries=False))
    reject("summary_endpoint_count", lambda c: c["sources"]["source_union_lean_gate"].update(endpoints=34))
    reject("summary_missing", lambda c: c["sources"].pop("source_union_lean_gate"))
    reject("complete_binding_missing", lambda c: c.pop("source_union_gate"))
    reject("source_commit_changed", lambda c: c["source_union_gate"].update(source_commit="0"*40))
    reject("module_source_hash_changed", lambda c: c["source_union_gate"]["source_sha256"].update(
        {"P196.FoldedDFAMonitor.NativeEncodingCompleteness.SourceUnionNativeClosure": "0"*64}))
    reject("primary_receipt_pin_changed", lambda c: c["source_union_gate"]["primary_report"].update(sha256="0"*64))
    reject("guard_pin_changed", lambda c: c["sources"]["source_union_gate_guard"].update(sha256="0"*64))
    reject("ordinary_source_pin_changed", lambda c: c["sources"]["record_checker"].update(sha256="0"*64))
    reject("independent_blob_changed", lambda c: c["sources"]["independent_checker"]["files"][0].update(git_blob="0"*40))
    reject("unknown_structured_group", lambda c: c["sources"].update({"unknown_group": {"status": "passed"}}))
    reject("non_object_summary", lambda c: c["sources"].update(source_union_lean_gate=[]))
    reject("proof_path_escape", lambda c: c["source_union_gate"]["primary_report"].update(path="../other.json"))
    reject("primary_receipt_bytes_changed", lambda c: None,
           lambda work: (work / binding["primary_report"]["path"]).write_bytes(
               (work / binding["primary_report"]["path"]).read_bytes() + b"\n"))
    reject("semantic_receipt_bytes_changed", lambda c: None,
           lambda work: (work / binding["semantic_audit"]["path"]).write_bytes(
               (work / binding["semantic_audit"]["path"]).read_bytes() + b"\n"))
    need(not any(name.startswith(("pysat", "pysolvers", "z3")) for name in sys.modules),
         "Unexpected solver import")
    result = {
        "schema": "p196-candidate-source-union-binding-controls-v1",
        "status": "PASS_NEW_METADATA_BINDING_CONTROLS",
        "old_helper_sha256": EXPECTED_OLD, "new_helper_sha256": EXPECTED_HELPER,
        "test_source_sha256": sha(Path(__file__).read_bytes()),
        "exact_inverse": True, "changed_original_functions": sorted(changed),
        "unchanged_terminal_rejection_and_canonical_gate_ast": True,
        "positive_cases": 2, "negative_cases": 15, "cases": cases,
        "accepted_primary_report_sha256": binding["primary_report"]["sha256"],
        "accepted_proof_source_commit": binding["source_commit"],
        "source_union_guard_sha256": GUARD,
        "actual_candidate_supplied": False, "synthetic_candidate_supplied": False,
        "record_checker_invocations": 0, "exporter_invocations": 0,
        "semantic_controls_repeated": 0, "solver_calls": 0, "lean_invocations": 0,
        "scope": "Source-summary binding only. The fixture has no candidate or terminal and cannot be an accepted native run."
    }
    need(len(cases) == 17, "Control count mismatch")
    with RESULT.open("x") as f:
        json.dump(result, f, indent=2, sort_keys=True)
        f.write("\n")
    print(json.dumps({"status": result["status"], "positive": 2, "negative": 15,
                      "receipt": str(RESULT), "receipt_sha256": sha(RESULT.read_bytes())}))

if __name__ == "__main__":
    main()
