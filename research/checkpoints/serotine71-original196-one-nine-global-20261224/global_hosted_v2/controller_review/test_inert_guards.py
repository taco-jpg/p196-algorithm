#!/usr/bin/env python3
"""Focused INERT metadata tests. No Lean/checker, API, or actual Global acceptance."""
import argparse
import ast
import contextlib
import copy
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import tempfile

HERE = Path(__file__).resolve().parent
CONTROLLER = HERE / "run_gate.py"
ORIGINAL = Path("/tmp/p196-global71/global_hosted/run_gate.py")
ORIGINAL_SHA = "2db8a3964d1bb4be2a3d04e4fac3b7b140fe8c8349a703601baeb3b64624069b"
SUCCESS_RECEIPT_SHA = "9d493f16bbdfe8c4a3bbfbf86ab205ee71f9732d72e128fd6f025db53c829a82"

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--receipt", type=Path, required=True)
    parser.add_argument("--review", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    controller_raw, original_raw = CONTROLLER.read_bytes(), ORIGINAL.read_bytes()
    assert digest(original_raw) == ORIGINAL_SHA
    ast.parse(controller_raw)
    spec = importlib.util.spec_from_file_location("inert_global_v2_controller", CONTROLLER)
    gate = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(gate)
    def forbidden(*_args, **_kwargs):
        raise AssertionError("INERT TEST attempted a native process")
    gate.subprocess.Popen = forbidden
    gate.subprocess.check_output = forbidden
    receipt_raw, review_raw = args.receipt.read_bytes(), args.review.read_bytes()
    assert digest(receipt_raw) == SUCCESS_RECEIPT_SHA
    original_receipt, original_review = json.loads(receipt_raw), json.loads(review_raw)
    assert original_review["status"] == "PASS_ACTUAL_TWO_CONSUMER_COMPATIBILITY"
    assert original_review["compatibility_accepted"] is True
    assert original_review["run_receipt_sha256"] == SUCCESS_RECEIPT_SHA
    actual_pins = json.loads(Path("/tmp/p196-global71/global_hosted/gate_pins.json").read_text())
    pins = {"closure": {"expected_import_count": 207}, "runtime": copy.deepcopy(actual_pins["runtime"])}
    indexed = {}
    for row in gate.COMPATIBILITY_SELECTION:
        indexed[row["module"]] = {
            "module": row["module"], "source_sha256": row["source_sha256"],
            "object_sha256": row["object_sha256"], "imports": list(row["imports"])}
    # Inert count-only rows: no files, Lean modules, or acceptance records are created.
    for index in range(200):
        name = "InertMetadataOnly.Module" + str(index)
        indexed[name] = {"module": name, "source_sha256": "0"*64,
                         "object_sha256": "0"*64, "imports": []}
    snapshot = {gate.module_path(n, ".olean").as_posix(): row["object_sha256"]
                for n, row in indexed.items()}
    base_binding = {
        "status": "accepted_same_object_context", "unresolved_conflicts": [],
        "expected_selected_modules": copy.deepcopy(gate.COMPATIBILITY_SELECTION),
        "expected_selected_count": 7,
        "expected_replayed_modules": list(gate.COMPATIBILITY_TARGETS),
        "expected_final_accepted_import_count": 207}
    tests = []
    with tempfile.TemporaryDirectory(prefix="p196-global-v2-INERT-metadata-") as tmp:
        evidence = Path(tmp).resolve()
        def invoke(mutate=None, expect_pass=False, preserve_review_receipt_hash=False, duplicate_key=False):
            receipt, review = copy.deepcopy(original_receipt), copy.deepcopy(original_review)
            rows, objects, conf = copy.deepcopy(indexed), dict(snapshot), copy.deepcopy(base_binding)
            if mutate is not None:
                mutate(receipt, review, rows, objects, conf)
            raw = (json.dumps(receipt, indent=2)+"\n").encode()
            if duplicate_key:
                raw = b'{"status":"passed",' + raw.lstrip()[1:]
            (evidence/"inert-receipt.json").write_bytes(raw)
            if not preserve_review_receipt_hash:
                review["run_receipt_sha256"] = digest(raw)
            rev = (json.dumps(review, indent=2)+"\n").encode()
            (evidence/"inert-review.json").write_bytes(rev)
            conf["acceptance_receipt"] = {"file":"inert-receipt.json","sha256":digest(raw)}
            conf["independent_review"] = {"file":"inert-review.json","sha256":digest(rev)}
            conf["records"] = [dict(conf["acceptance_receipt"]),dict(conf["independent_review"])]
            frozen = {}
            try:
                result = gate.validate_accepted_compatibility(
                    pins, {"context_compatibility":conf}, rows, objects, evidence, frozen)
            except (RuntimeError, KeyError, TypeError, ValueError) as exc:
                if expect_pass:
                    raise
                return {"outcome":"rejected","error":str(exc)}
            if not expect_pass:
                raise AssertionError("Invalid metadata was accepted")
            assert result["status"] == "passed" and result["restored_import_count"] == 207
            assert len(frozen) == 2
            return {"outcome":"accepted_structural_fixture_only"}

        def case(name, mutation=None, **kwargs):
            tests.append({"name":name, **invoke(mutation, **kwargs)})

        case("actual_success_receipt_and_review_structural_binding", expect_pass=True)
        first = gate.COMPATIBILITY_SELECTION[0]["module"]
        variant = gate.COMPATIBILITY_SELECTION[1]["module"]
        case("missing_final_import", lambda r,v,i,s,b: s.pop(next(k for k in s if k.startswith("InertMetadataOnly/"))))
        case("wrong_selected_source", lambda r,v,i,s,b: i[first].update(source_sha256="0"*64))
        def wrong_variant(r,v,i,s,b):
            value = "c5444a2db065f31066dbf78271f35dfe53428ec8b6a853a1c01298c319e4604b"
            i[variant]["object_sha256"] = value
            s[gate.module_path(variant,".olean").as_posix()] = value
        case("same_source_wrong_original_object_variant", wrong_variant)
        case("extra_selected_object", lambda r,v,i,s,b: r["selected_object_hashes"].update({"Inert.Extra.olean":"0"*64}))
        case("standard_library_wrongly_added_to_project_graph", lambda r,v,i,s,b: r["source_graph"][first].append("Std"))
        case("one_native_process", lambda r,v,i,s,b: r.update(native_processes_started=1))
        case("second_replay_nonzero_exit", lambda r,v,i,s,b: r["stages"][1].update(returncode=1,status="failed"))
        case("boolean_is_not_native_exit_zero", lambda r,v,i,s,b: r["stages"][1].update(returncode=False))
        case("runtime_change_after_replay", lambda r,v,i,s,b: r["final_postcheck"]["runtime"]["changed"].append("runtime/checker/Main.lean"))
        def parent_changed(r,v,i,s,b):
            parent = next(iter(r["stages"][1]["postcheck"]["runtime"]["hydrator_parent_directories"].values()))
            parent["mode"] ^= 0o100
        case("hydrator_parent_mode_changed", parent_changed)
        case("original_keys_relabelled", lambda r,v,i,s,b: r["context_compatibility"].update(original_keys_relabelled=True))
        case("new_theorem_credit_claimed", lambda r,v,i,s,b: r.update(new_theorem_credit=1))
        case("old_overlay_search_root", lambda r,v,i,s,b: r.update(lean_path="/home/runner/work/_temp/r71-compatibility/objects"))
        case("independent_review_does_not_accept", lambda r,v,i,s,b: v.update(compatibility_accepted=False))
        case("review_binds_different_receipt", lambda r,v,i,s,b: v.update(run_receipt_sha256="0"*64), preserve_review_receipt_hash=True)
        case("unresolved_context", lambda r,v,i,s,b: b.update(unresolved_conflicts=[{"module":variant}]))
        case("duplicate_receipt_key", duplicate_key=True)
        disabled = evidence/"disabled"; disabled.mkdir()
        (disabled/"gate_pins.json").write_text('{"enabled":false}\n')
        old_argv = list(gate.sys.argv)
        try:
            gate.sys.argv = ["run_gate.py",str(disabled),str(evidence/"unused-work")]
            with contextlib.redirect_stdout(io.StringIO()):
                assert gate.main() == 2
        finally:
            gate.sys.argv = old_argv
        assert not (evidence/"unused-work").exists()
        tests.append({"name":"disabled_entrypoint_has_no_restoration_or_native","outcome":"passed"})

    first_root, second_root = Path("/inert-unified-objects"), Path("/inert-original-imports")
    assert gate.global_project_search_path(first_root,second_root).split(gate.os.pathsep) == [str(first_root),str(second_root)]
    tests.append({"name":"new_target_overlay_precedes_physical_originals","outcome":"passed"})
    original_tree, new_tree = ast.parse(original_raw), ast.parse(controller_raw)
    def defs(tree):
        return {n.name:ast.dump(n,include_attributes=False) for n in tree.body if isinstance(n,ast.FunctionDef)}
    before, after = defs(original_tree), defs(new_tree)
    unchanged = sorted(set(before)-{"main","bind_imports"})
    assert all(before[n] == after[n] for n in unchanged)
    assert gate.EXACT_TARGETS == tuple((x["module"],x["source_sha256"],x["audit_sha256"]) for x in actual_pins["targets"])
    assert gate.EXPECTED_COUNTS == (4,1,4)
    assert gate.MEMORY_BYTES == 8*1024**3 and gate.WALL_SECONDS == 1200
    assert not any(isinstance(n,ast.Attribute) and n.attr=="check_output"
                   for n in ast.walk(next(n for n in new_tree.body if isinstance(n,ast.FunctionDef) and n.name=="main")))
    assert ORIGINAL.read_bytes() == original_raw
    assert args.receipt.read_bytes() == receipt_raw and args.review.read_bytes() == review_raw
    result = {
        "status":"INERT_METADATA_GUARD_TESTS_PASS_NO_GLOBAL_ACCEPTANCE",
        "controller_sha256":digest(controller_raw),
        "original_helper_unchanged_sha256":ORIGINAL_SHA,
        "actual_compatibility_receipt_sha256":SUCCESS_RECEIPT_SHA,
        "actual_independent_review_sha256":digest(review_raw),
        "tests":tests,"test_count":len(tests),
        "unchanged_original_function_bodies":unchanged,
        "original_six_source_audit_pins_unchanged":True,
        "version_probes":0,
        "scope":"Actual accepted compatibility metadata plus 200 ephemeral inert count-only rows; no final Global207 restoration asserted.",
        "actual_joint_acceptance_used":False,"actual_global_acceptance_claimed":False,
        "native_proof_processes":0,"network_requests":0,"all_original_inputs_unchanged":True}
    args.output.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({"path":str(args.output),"sha256":digest(args.output.read_bytes()),"tests":len(tests),"status":result["status"]}))

if __name__ == "__main__":
    main()
