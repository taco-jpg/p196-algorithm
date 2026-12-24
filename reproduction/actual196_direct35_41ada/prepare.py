"""Prepare one distinct35-state query after its universal Lean gate has passed.

No solver, native query, old control, trajectory probe, or Lean replay is run.
"""
import argparse
import ast
import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import sys

PARENT_MANIFEST = "e4688c492bd558753cd4c2db5958455546d3affc366f663f3387a5bf366d0b67"
PARENT_PREPARATION = "e8fcd17665c370844d3471ce224a4714c2132d9bfc5d22e6bb2d317d36b16ca3"
PARENT_REVIEW = "fa0fe128790e9dcd958616b479d9372cc8330beaee5e8c9943e0dfe4f96ebafe"
PREDECESSOR_READBACK = "315176539906ccb4578c1b2acb2a7696e54f8f46130ee717b64d5885330e1c0c"
CAPTURE = "a04de27d55cb72e1c87575107af25051fa6db24074f6aa12a382bb384005f3ea"
ENCODER = "6ef2e1453d4e4bbc6eb651d506782861c9e46bbe0017608ec832cc17f47b8ea9"

def sha(raw):
    return hashlib.sha256(raw).hexdigest()

def need(ok, message):
    if not ok:
        raise ValueError(message)

def bound(path, digest):
    raw = path.read_bytes()
    need(sha(raw) == digest, "Pinned bytes differ: " + str(path))
    return raw

def verify_packet(package):
    manifest_raw = (package / "manifest.json").read_bytes()
    manifest = json.loads(manifest_raw)
    need(manifest["status"] == "SOURCE_READY_FOR_RUNTIME_PREPARATION" and
         manifest["states"] == 35 and manifest["closure_clauses"] == 17810276 and
         manifest["global_safety_clauses"] == 75*35**2+12*35+1 and
         manifest["four_case_constraints"] is False and
         manifest["retained_completed_refinements"] == 6805 and
         manifest["closure_representation"] == "shared-native-source-sets-before-output",
         "Wrong complete construction scope, or universal proof receipt is pending")
    need(manifest["prepare_source_sha256"] == sha(Path(__file__).read_bytes()),
         "Preparation script differs")
    parent = package.parent / "actual196_direct27_41ada"
    old_manifest = json.loads(bound(parent / "manifest.json", PARENT_MANIFEST))
    gate = json.loads(bound(parent / "preparation_pass.json", PARENT_PREPARATION))
    review = json.loads(bound(parent / "source_review.json", PARENT_REVIEW))
    need(gate["status"] == "PASS_DIRECT27_EXACT_STATE_DELTA_PREPARATION" and
         gate["manifest_sha256"] == PARENT_MANIFEST and gate["source_sha256"] == old_manifest["files"] and
         gate["p196_native_queries"] == 0 and gate["controls_repeated"] is False,
         "The accepted predecessor preparation differs")
    need(review["status"] == "PASS_DIRECT27_CONSTRUCTION_SOURCE_REVIEW" and
         review["source_sha256"] == {row["path"]: row["sha256"] for row in old_manifest["files"]},
         "The independent predecessor source review differs")
    predecessor = json.loads(bound(package / "predecessor_readback.json", PREDECESSOR_READBACK))
    need(predecessor["source_commit"] == "a23343141ee5599c5fb71212f262c999a5607ae2" and
         predecessor["run_id"] == 51603547445 and predecessor["native_result"] == "UNKNOWN" and
         predecessor["readback_status"] == "PASS_COMPLETE_QUERY_IDENTITY_UNKNOWN_OUTCOME" and
         predecessor["query_sha256"] == "e70511d308434fb00fe72a1e8b8cad3d5e644ae486b1abfd25f32b5038239267" and
         predecessor["solver_calls"] == predecessor["proof_checker_calls"] == predecessor["lean_calls"] == 0,
         "The completed distinct27 query is not preserved")
    old = {}
    for row in old_manifest["files"]:
        raw = bound(parent / "source" / row["path"], row["sha256"])
        need(len(raw) == row["bytes"], "Predecessor source size differs")
        old[row["path"]] = raw.decode()
    expected = {"dfa196_search/" + name for name in
        ("native_proof_capture.py", "source_union_adapter.py", "source_union_gate.py",
         "source_union_semantic_logged_summary.json", "source_union_lean_gate.json",
         "direct35_binding.json", "prefix_exclusion_direct35.py", "direct35_records.py",
         "run_actual196_direct35.py")}
    need(len(manifest["files"]) == 9 and {row["path"] for row in manifest["files"]} == expected,
         "Unexpected source/proof-data overlay")
    new = {}
    for row in manifest["files"]:
        relative = Path(row["path"])
        need(not relative.is_absolute() and ".." not in relative.parts, "Unsafe packet path")
        raw = bound(package / "source" / relative, row["sha256"])
        need(len(raw) == row["bytes"], "Packet source size differs")
        new[row["path"]] = raw.decode()
        if relative.suffix == ".py":
            ast.parse(raw, filename=str(relative))
    need(new["dfa196_search/native_proof_capture.py"] == old["dfa196_search/native_proof_capture.py"] and
         sha(new["dfa196_search/native_proof_capture.py"].encode()) == CAPTURE,
         "Previously controlled native proof capture changed")
    need(sha(new["dfa196_search/source_union_adapter.py"].encode()) == ENCODER,
         "Independently reviewed source-set encoder changed")

    expected_binding = json.loads(old["dfa196_search/direct27_binding.json"])
    new_binding = json.loads(new["dfa196_search/direct35_binding.json"])
    expected_binding.update(states=35, predecessor_construction={
        "run": 51603547445, "source_commit": "a23343141ee5599c5fb71212f262c999a5607ae2",
        "outcome": "UNKNOWN", "repeated": False, "artifact": 17777233447,
        "artifact_sha256": "bb1f01677ba8ab759671473e219ea6d46db953200160a79b634f2952d9c09ac8",
        "independent_readback_commit": "bee535d83a18b4213177d0c9a24789c7f1dc03eb",
        "independent_proof_check": "NOT_APPLICABLE_UNKNOWN"},
        closure_representation="shared-native-source-sets-before-output",
        source_union_gate=new_binding["source_union_gate"])
    need(new_binding == expected_binding, "Inherited evidence changed beyond the declared delta")
    need(new_binding["source_union_gate"]["status"] == "CANONICAL_PASS",
         "An unaccepted proof gate cannot prepare a constructor")
    prefix = old["dfa196_search/prefix_exclusion_direct27.py"].replace("direct27", "direct35").replace(
        "BINDING['states']==27", "BINDING['states']==35")
    need(new["dfa196_search/prefix_exclusion_direct35.py"] == prefix,
         "Original prefix checks changed beyond state/path labels")
    records = old["dfa196_search/direct27_records.py"].replace("direct27", "direct35").replace(
        "Direct27", "Direct35").replace("at27", "at35").replace("30246940", "17810276").replace(
        "cfg['states'] == 27", "cfg['states'] == 35").replace(
        "closure.get('states') == 27", "closure.get('states') == 35").replace(
        "75*27**2+12*27+1", "75*35**2+12*35+1")
    records = records.replace("from native_proof_capture import audit_native_proof",
        "from native_proof_capture import audit_native_proof\nfrom source_union_gate import check_run_gate")
    records = records.replace("    validate_config(cfg)\n",
        "    validate_config(cfg)\n    proof_gate = check_run_gate(rd, cfg['source_union_gate'])\n    require(proof_gate == cfg['sources']['source_union_lean_gate'], 'Saved universal closure gate differs')\n")
    records = records.replace("closure.get('original_full_closure_block_reused') is True",
        "closure.get('original_closure_predicate_preserved') is True\n            and closure.get('representation') == 'shared-native-source-sets-before-output'\n            and closure.get('canonical_rows_sha256') == 'f4f8e86f83b5dbd830b4776f8aa30a6d3738b88662aa48f621dc272c29dda990'\n            and closure.get('source_singleton_aliases') == 43\n            and closure.get('route_singleton_aliases') == 4")
    need(new["dfa196_search/direct35_records.py"] == records,
         "Native verdict/readback checks changed beyond the declared proof/representation binding")
    driver = old["dfa196_search/run_actual196_direct27.py"].replace("direct27", "direct35").replace(
        "at27", "at35").replace("30246940", "17810276").replace(
        "default=27", "default=35").replace("args.states == 27", "args.states == 35")
    driver = driver.replace("import direct_closure_adapter",
        "import source_union_adapter\nimport source_union_gate").replace(
        "('dfa196_search/direct_closure_adapter.py', '5ad2afbe9fa8932744ae2a80631a06fa7eea28f11782c43a38c41982fd7ecfe8')",
        "('dfa196_search/source_union_adapter.py', '" + ENCODER + "')").replace(
        "direct_closure_adapter.add_direct_closure", "source_union_adapter.add_source_union_closure")
    driver = driver.replace("SOURCES = {\n", "SOURCES = {\n    'source_union_gate_guard': ('dfa196_search/source_union_gate.py', '" +
        sha(new["dfa196_search/source_union_gate.py"].encode()) + "'),\n")
    for old_name, new_name in (("prefix_exclusion_direct27.py", "prefix_exclusion_direct35.py"),
                              ("direct27_records.py", "direct35_records.py"),
                              ("direct27_binding.json", "direct35_binding.json")):
        driver = driver.replace(sha(old["dfa196_search/"+old_name].encode()),
                                sha(new["dfa196_search/"+new_name].encode()))
    driver = driver.replace("    return out\n\n",
        "    out['source_union_lean_gate'] = source_union_gate.check_gate(WORK, prefix_exclusion.BINDING['source_union_gate'])\n    return out\n\n", 1)
    driver = driver.replace("            full_original_closure=True, four_case_constraints=False, native_proof_logging=True,",
        "            full_original_closure=True, four_case_constraints=False, native_proof_logging=True,\n            closure_representation='shared-native-source-sets-before-output',\n            source_union_gate=prefix_exclusion.BINDING['source_union_gate'],")
    driver = driver.replace("    validate_config(cfg, json.loads(certificate)['prefixes'])",
        "    validate_config(cfg, json.loads(certificate)['prefixes'])\n    require(cfg['source_union_gate'] == prefix_exclusion.BINDING['source_union_gate'], 'Universal proof gate binding differs')")
    driver = driver.replace("        atomic(rd / 'prefix_exclusion_core_receipt.json', prefix_core_receipt)",
        "        atomic(rd / 'prefix_exclusion_core_receipt.json', prefix_core_receipt)\n        source_union_gate.copy_gate_receipts(WORK, rd, cfg['source_union_gate'])")
    driver = driver.replace("Original closure block is incomplete", "Verified source-set closure block is incomplete")
    need(new["dfa196_search/run_actual196_direct35.py"] == driver,
         "The worker/supervisor changed beyond the declared state, encoder and proof-binding delta")
    return manifest, new, manifest_raw

def materialize(package, root):
    manifest, new, raw_manifest = verify_packet(package)
    need(str(root) == manifest["required_workspace_root"] == "/workspace/scratch/41adaf5a294f",
         "Different workspace root")
    for name, content in new.items():
        target = root / name
        target.parent.mkdir(parents=True, exist_ok=True)
        raw = content.encode()
        if target.exists():
            need(target.read_bytes() == raw, "Existing source differs; preserve it: " + name)
        else:
            with target.open("xb") as handle:
                handle.write(raw)
                handle.flush()
                os.fsync(handle.fileno())
    sys.path.insert(0, str(root / "dfa196_search"))
    sys.path.insert(0, str(root / "dfa196_search/runtime"))
    import prefix_exclusion_direct35 as prefix
    prefix.check_binding()
    spec = importlib.util.spec_from_file_location("direct35_preparation_driver",
        root / "dfa196_search/run_actual196_direct35.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    groups = module.source_manifest()
    need(len(groups) == 26 and groups["source_union_lean_gate"]["modules"] == 5 and
         groups["source_union_lean_gate"]["endpoints"] == 35,
         "Unexpected complete source/proof scope")
    need(not any(name.startswith(("pysat", "pysolvers", "z3")) for name in sys.modules),
         "Preparation imported a solver")
    return {"schema": "p196-direct35-runtime-preparation-v1",
        "status": "PASS_DIRECT35_SOURCE_UNION_RUNTIME_PREPARATION",
        "utc": datetime.datetime.now(datetime.timezone.utc).isoformat(),
        "source_commit": os.environ.get("GITHUB_SHA"),
        "manifest_sha256": sha(raw_manifest),
        "prepare_source_sha256": sha(Path(__file__).read_bytes()),
        "source_sha256": manifest["files"], "states": 35, "parent_states": 27,
        "source_groups": len(groups), "closure_clauses": manifest["closure_clauses"],
        "global_safety_clauses": manifest["global_safety_clauses"],
        "inherited_refinements": 6805, "inherited_inputs_unchanged": True,
        "four_case_constraints": False, "proof_capture_source_sha256": CAPTURE,
        "source_union_gate": groups["source_union_lean_gate"],
        "reused_preparation_receipt_sha256": PARENT_PREPARATION,
        "controls_repeated": False, "solver_calls": 0, "p196_native_queries": 0,
        "lean_started": False, "p196_status": "UNRESOLVED"}

def main():
    need(__debug__, "Optimized Python is unsupported")
    parser = argparse.ArgumentParser()
    parser.add_argument("--root", type=Path, required=True)
    args = parser.parse_args()
    receipt = materialize(Path(__file__).resolve().parent, args.root)
    with (args.root / "direct35_preparation_receipt.json").open("x") as handle:
        json.dump(receipt, handle, indent=2)
        handle.write("\n")
        handle.flush()
        os.fsync(handle.fileno())
    print(json.dumps(receipt, separators=(",", ":")), flush=True)

if __name__ == "__main__":
    main()
