#!/usr/bin/env python3
"""Prepare D3 aggregate sources from the real original-b00 native10 prefix intake.

This is a separate, unbound follow-on metadata stage. It never compiles Lean,
evaluates a certificate predicate, restores an intake, or changes the three-phase
prefix-intake runner. The original 87ff assembler performs original b00.recovered
validation before emitting six uncompiled source modules.
"""
from pathlib import Path
import argparse, hashlib, importlib.util, json, os, stat, sys, time

sys.dont_write_bytecode = True
SUPPORT = {"path": "references/hosted_prefix_intake.b978.py", "bytes": 34645,
    "sha256": "b9787900f41cb343c357bc438f46ee0389e5fb83222163fcf1f2333eda8c6802"}
PREPARER = {"path": "references/build_passed_manifest.bba58160.py", "bytes": 11620,
    "sha256": "bba58160d41980c0edcd7f5cc00737fda22f5a2886e123e257e936c379b4b30b"}
ASSEMBLER = {"path": "references/assemble_valid_ranges_grouped.87ff.py", "bytes": 26866,
    "sha256": "87ff37c8fd347728da9c5e016d2a528da7051775412d57c6e14351e577db1be0"}
EXPECTED = {"path": "references/expected_leaves.json", "bytes": 60079,
    "sha256": "1ce26c6fb2a108c71ae996cbd9bc50695bcc9515afa675154a4b1a410cf60fd2"}
PARAMETER = "NeutralNineCap.EightBulkDepthChainProduction.D2Inverse"
PREDICATE = "NeutralNineCap.EightBulkDepthChainProduction.sourceCheck3"
NAMESPACE = "NeutralNineCap.RangeAssemblies.DepthThreeSource"
PROFILE = "depth3_source"
TOTAL, LEAVES, PAIRS = 78964, 80, 615
MAX_METADATA_BYTES = 32 * 1024**2
GATES = {
    "1614fb348bec39d07a529f778e5b98355080436e2aee5d0c465d32daa62c30ab": {
        "context_sha256": "019a65bd698ee5fcec2e066839062afc7c4c5519bfeb167fb910da50e3e26556",
        "source_plan_sha256": "213e10f52c29a9035778366bec8ca7cd2816ae711d5a77f8bfd1dd7697a66583"},
    "8dad429d9a251b95f5e41b3e065da905d017397fedfa3e12787ad8a1659a689a": {
        "context_sha256": "3b64c70d4c854efa237644dcd017ffcd793b4b665187f3e4cf1613a398c91bf5",
        "source_plan_sha256": "e3f0450dbade0734584aa16042160a6da3c3903535f762b99f330d1320774c38"},
    "c90d510cfc54c244e3a36908902c0cf62e638ce382e589be83452e1cae2ea57a": {
        "context_sha256": "f9897c161b031dd14ddf7a1c0e9a0cd4a709eee13a98a1b94e963db5b3f4c422",
        "source_plan_sha256": "bc9288f6ef2522e5672ebb4e11ad4350bde30eb3befd80664254080687169f4d"}
}


def bootstrap(args):
    if not __debug__:
        raise RuntimeError("Optimized Python is not permitted")
    controls = Path(args.controls).absolute()
    support = controls / SUPPORT["path"]
    if controls != controls.resolve() or not controls.is_dir():
        raise ValueError("Controls root must be canonical")
    if support != support.resolve() or not stat.S_ISREG(support.lstat().st_mode):
        raise ValueError("Support source must be an unaliased regular file")
    raw = support.read_bytes()
    if len(raw) != SUPPORT["bytes"] or hashlib.sha256(raw).hexdigest() != SUPPORT["sha256"]:
        raise ValueError("Original b978 support source changed")
    spec = importlib.util.spec_from_file_location("fixed_b978_d3_stage_support", support)
    runtime = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(runtime)
    runtime.resource_limits()
    runtime.digest(args.source_sha256)
    own = runtime.regular(controls, "source/prepare_d3_sources.py")
    runtime.need(own == Path(__file__).resolve() and runtime.sha(own) == args.source_sha256,
                 "Stage source binding mismatch")
    return runtime, controls


def directory(R, path):
    p = Path(path).absolute()
    R.need(p == p.resolve() and stat.S_ISDIR(p.lstat().st_mode), "Aliased or absent directory")
    return p


def observe(R, path, observed, wanted=None):
    path = Path(path)
    R.need(path == path.resolve() and stat.S_ISREG(path.lstat().st_mode), "Aliased metadata file")
    R.need(path.stat().st_size <= MAX_METADATA_BYTES, "Metadata byte bound")
    raw = path.read_bytes()
    binding = {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest()}
    R.need(wanted is None or binding["sha256"] == wanted, "Actual metadata pin mismatch")
    previous = observed.setdefault(str(path), binding)
    R.need(previous == binding, "Metadata changed during stage")
    return json.loads(raw, object_pairs_hook=R.unique, parse_constant=R.reject_constant), binding


def check_actual_input(R, root, accepted, bindings, observed):
    R.need(set(bindings) == {"pairs", "source_plan_sha256", "intake_receipt_sha256", "modules_sha256"},
           "Unexpected actual bindings fields")
    R.need(type(bindings["pairs"]) is int and bindings["pairs"] == PAIRS, "Actual615 required")
    for key in ("source_plan_sha256", "intake_receipt_sha256", "modules_sha256"):
        R.digest(bindings[key])
    R.need(bindings["source_plan_sha256"] == R.INTAKE_PLAN_SHA, "Original becd intake plan required")
    plan, _ = observe(R, accepted / "source_pins.json", observed, bindings["source_plan_sha256"])
    receipt, _ = observe(R, accepted / "intake_receipt.json", observed, bindings["intake_receipt_sha256"])
    modules, _ = observe(R, accepted / "modules.json", observed, bindings["modules_sha256"])
    R.need(plan["intake_sha256"] == R.B00 and plan["utility_sha256"] == R.UTILITY,
           "Original b00/3207 controls required")
    R.need(receipt["status"] == R.INTAKE_STATUS and receipt["pairs"] == len(modules) == PAIRS,
           "Completed original615 intake required")
    R.need(receipt["source_plan_sha256"] == bindings["source_plan_sha256"] and
           receipt["modules_sha256"] == bindings["modules_sha256"], "Receipt/map mismatch")
    R.need(receipt["accepted_target_count"] == 99 and receipt["reused_existing_pair_count"] == 516 and
           receipt["parent_master_status"] == "failed", "Original complete99 prefix required")
    R.need(receipt["parent_intake_receipt_sha256"] == R.PARENT["intake_receipt_sha256"],
           "Original516 parent changed")
    for key in ("compilers_invoked", "checkers_invoked", "graph_queries_invoked",
                "new_mathematical_results_in_this_intake"):
        R.need(receipt[key] == 0, "Metadata intake boundary changed")
    parent = directory(R, accepted / "parent_intake")
    _, pp = observe(R, parent / "source_pins.json", observed, R.PARENT["source_plan_sha256"])
    _, rp = observe(R, parent / "intake_receipt.json", observed, R.PARENT["intake_receipt_sha256"])
    old, mp = observe(R, parent / "modules.json", observed, R.PARENT["modules_sha256"])
    names = plan["transport_artifact"]["accepted_target_order"]
    R.need(len(names) == len(set(names)) == 99 and not set(old).intersection(names) and
           len(old) == 516 and set(modules) == set(old).union(names), "Original complete-prefix membership changed")
    R.need(all(modules[name] == binding for name, binding in old.items()), "Inherited module record changed")
    return plan, receipt, modules


def discover_gates(R, root, accepted, modules, expected, observed):
    R.need(expected["profile"] == PROFILE and expected["namespace"] == NAMESPACE and
           expected["predicate"] == PREDICATE and expected["parameter"] == PARAMETER and
           expected["total"] == TOTAL and expected["leaf_count"] == LEAVES,
           "Fixed80 source inventory changed")
    required = set()
    cursor = 0
    for leaf in expected["leaves"]:
        R.need(leaf["start"] == cursor and type(leaf["count"]) is int and leaf["count"] > 0 and
               leaf["parameter"] == PARAMETER, "Expected source interval/parameter mismatch")
        entry = modules[leaf["module"]]
        R.need(entry["source_sha256"] == leaf["source_sha256"] and
               entry["endpoints"] == [leaf["endpoint"]], "Actual frozen leaf identity mismatch")
        required.add(entry["provenance"]["master_sha256"])
        cursor += leaf["count"]
    R.need(cursor == TOTAL and len(expected["leaves"]) == LEAVES and required == set(GATES),
           "The three exact original gates are required")
    selected, ancestry, current, expected_receipt = {}, [], accepted, None
    for depth in range(64):
        current = directory(R, current)
        receipt, rp = observe(R, current / "intake_receipt.json", observed, expected_receipt)
        plan, pp = observe(R, current / "source_pins.json", observed, receipt["source_plan_sha256"])
        _, mp = observe(R, current / "modules.json", observed, receipt["modules_sha256"])
        R.need(receipt["status"] == R.INTAKE_STATUS and plan["intake_sha256"] == R.B00 and
               plan["utility_sha256"] == R.UTILITY, "Not an original-b00 ancestry node")
        basis = directory(R, current / "proof_basis")
        files, bp = observe(R, basis / "files.json", observed, receipt["proof_basis_manifest_sha256"])
        master, ma = observe(R, basis / "execution.json", observed)
        R.need(files.get("execution.json") == ma, "Original master missing from proof-basis manifest")
        ancestry.append({"directory": current.relative_to(root).as_posix(), "depth": depth,
            "source_plan": pp, "intake_receipt": rp, "modules": mp,
            "proof_basis_manifest": bp, "master": ma})
        key = ma["sha256"]
        if key in required:
            R.need(key not in selected, "Duplicate selected master in real ancestry")
            wanted = GATES[key]
            context, co = observe(R, basis / "native_context.json", observed, wanted["context_sha256"])
            _, sp = observe(R, basis / "source_pins.json", observed, wanted["source_plan_sha256"])
            R.need(files.get("native_context.json") == co and files.get("source_pins.json") == sp,
                   "Original context/source plan missing from proof-basis manifest")
            R.need(master["status"] in ("passed", "failed") and master["native_context"] == context,
                   "Nonterminal original master or mismatched native context")
            selected[key] = {"directory": basis.relative_to(root).as_posix(),
                "master_sha256": key, **wanted}
        if set(selected) == required:
            break
        expected_receipt = R.digest(receipt["parent_intake_receipt_sha256"])
        current = current / "parent_intake"
    R.need(set(selected) == required, "Original three gates absent from bounded real ancestry")
    return {"schema": "e8-original-gate-directory-index-v1",
            "gates": [selected[key] for key in sorted(selected)]}, ancestry


def verify_outputs(R, out, bindings, accepted_relative, observed):
    passed, pp = observe(R, out / "passed_manifest/input_manifest.json", observed)
    prep, pr = observe(R, out / "passed_manifest/manifest_build_receipt.json", observed)
    R.need(prep["status"] == "ACTUAL80_ACCEPTED_LEAVES_BOUND_ASSEMBLER_NOT_RUN" and
           prep["producer_sha256"] == PREPARER["sha256"] and prep["assembler_sha256"] == ASSEMBLER["sha256"] and
           prep["expected_sources_sha256"] == EXPECTED["sha256"] and prep["manifest_sha256"] == pp["sha256"] and
           prep["leaf_count"] == LEAVES and prep["common_intake_pairs"] == PAIRS, "Original preparer receipt mismatch")
    R.need(passed["profile"] == PROFILE and passed["predicate"] == PREDICATE and
           passed["parameter"] == PARAMETER and passed["namespace"] == NAMESPACE and
           passed["total"] == TOTAL and len(passed["leaves"]) == LEAVES, "Passed-manifest scope changed")
    incoming = passed["accepted"]
    R.need(incoming["directory"] == accepted_relative and incoming["pairs"] == PAIRS and
           incoming["source_plan_sha256"] == bindings["source_plan_sha256"] and
           incoming["receipt_sha256"] == bindings["intake_receipt_sha256"] and
           incoming["modules_sha256"] == bindings["modules_sha256"] and
           incoming["helper"]["sha256"] == R.B00, "Passed manifest rebinds the original intake")
    assembly, ap = observe(R, out / "assembly/assembly_manifest.json", observed)
    R.need(assembly["schema"] == "e8-validrange-grouped-assembly-source-v1" and
           assembly["status"] == "SOURCE_READY_NOT_COMPILED" and
           assembly["generator_sha256"] == ASSEMBLER["sha256"] and
           assembly["input_manifest_sha256"] == pp["sha256"] and
           assembly["accepted_intake_helper_sha256"] == R.B00, "Original assembler receipt mismatch")
    R.need(assembly["profile"] == PROFILE and assembly["predicate"] == PREDICATE and
           assembly["parameter"] == PARAMETER and assembly["total"] == TOTAL and
           assembly["leaf_count"] == LEAVES and assembly["join_count"] == 79, "D3 aggregate shape changed")
    wanted = ["P196." + NAMESPACE + ".Grouped.L000G" + str(i).zfill(6) for i in range(5)]
    wanted.append("P196." + NAMESPACE)
    R.need(assembly["target_order"] == wanted and set(assembly["generated_modules"]) == set(wanted),
           "The five groups and final module must remain in original topological order")
    R.need(assembly["max_certificate_imports_per_module"] == 16 and
           assembly["max_total_imports_per_module"] <= 18 and assembly["max_local_join_depth"] <= 4,
           "Original bounded fan-in changed")
    for key in ("predicate_evaluations", "compiler_invocations", "checker_invocations", "graph_queries"):
        R.need(assembly[key] == 0, "Source-only assembly boundary changed")
    endpoints, sources = [], {}
    for i, name in enumerate(wanted):
        unit = assembly["generated_modules"][name]
        R.need(unit["module"] == name and unit["status"] == "SOURCE_READY_NOT_COMPILED" and
               unit["final"] == (i == 5) and len(unit["certificate_inputs"]) <= 16,
               "Generated unit is not the pending original source unit")
        expected_endpoints = ([NAMESPACE + ".full_range", NAMESPACE + ".full_fin"] if i == 5 else
                              [name.removeprefix("P196.") + ".valid"])
        R.need(unit["endpoints"] == expected_endpoints, "Expanded endpoint inventory changed")
        binding = unit["source"]
        R.need(binding["path"] == name.replace(".", "/") + ".lean", "Generated source path mismatch")
        path = R.pinned(out / "assembly", binding)
        sources[binding["path"]] = {"bytes": path.stat().st_size, "sha256": R.sha(path)}
        endpoints.extend(unit["endpoints"])
    R.need(len(endpoints) == 7 and assembly["source"] == assembly["generated_modules"][wanted[-1]]["source"],
           "Final source or endpoint total changed")
    R.need(assembly["generated_modules"][wanted[-1]]["start"] == 0 and
           assembly["generated_modules"][wanted[-1]]["count"] == TOTAL, "Full range changed")
    return {"passed_manifest": pp, "manifest_build_receipt": pr, "assembly_manifest": ap,
            "source_files": sources, "target_order": wanted, "endpoints": endpoints}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("controls", "source-sha256", "source-repo", "evidence-root",
                 "accepted-directory", "bindings", "bindings-sha256", "out"):
        parser.add_argument("--" + name, required=True)
    args = parser.parse_args()
    R, controls = bootstrap(args)
    if os.environ.get("GITHUB_RUN_ID"):
        R.need(os.environ.get("GITHUB_RUN_ATTEMPT") == "1", "Only the original workflow attempt is permitted")
    own = Path(__file__).resolve()
    observed = {str(own): {"bytes": own.stat().st_size, "sha256": R.sha(own)}}
    paths = {name: R.pinned(controls, binding) for name, binding in
             (("support", SUPPORT), ("preparer", PREPARER), ("assembler", ASSEMBLER), ("expected", EXPECTED))}
    for name, path in paths.items():
        observed[str(path)] = {"bytes": path.stat().st_size, "sha256": R.sha(path)}
    root = directory(R, args.evidence_root)
    repo = directory(R, args.source_repo)
    accepted_relative = R.relative(args.accepted_directory).as_posix()
    accepted = directory(R, root / accepted_relative)
    bindings_path = Path(args.bindings).absolute()
    R.digest(args.bindings_sha256)
    bindings, _ = observe(R, bindings_path, observed, args.bindings_sha256)
    out = Path(args.out).absolute()
    R.need(out == out.resolve() and out.is_relative_to(root) and out != root and
           not os.path.lexists(out) and out.parent.is_dir(), "Fresh canonical stage output required")
    for incoming in (accepted, repo, controls):
        R.need(not out.is_relative_to(incoming) and not incoming.is_relative_to(out), "Input/output overlap")
    R.need(not bindings_path.is_relative_to(out), "Bindings/output overlap")
    out.mkdir()
    evidence = out / "evidence"
    evidence.mkdir()
    c = {"phase": "d3stage", "evidence": evidence, "source_repo": repo}
    started = time.monotonic()
    R.write_json(evidence / "STARTED.json", {
        "schema": "e8-post-native10-d3-source-stage-started-v1", "status": "STARTED",
        "source_sha256": args.source_sha256, "actual_bindings_sha256": args.bindings_sha256,
        "limits": R.LIMITS, "accepted_directory": accepted_relative,
        "github_observation": {key: os.environ.get(key) for key in
            ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_WORKFLOW_REF")},
        "acceptance_claimed": False})
    try:
        R.check_source(c, "initial-source")
        R.need(R.git(c, "nonshallow", ["rev-parse", "--is-shallow-repository"]).strip() == "false",
               "Original b00 source verification requires nonshallow ancestry")
        check_actual_input(R, root, accepted, bindings, observed)
        expected = R.read_json(paths["expected"])
        index, ancestry = discover_gates(R, root, accepted, R.read_json(accepted / "modules.json"),
                                        expected, observed)
        R.write_json(out / "GATE_INDEX.json", index)
        R.write_json(out / "ANCESTRY_SELECTION.json", {"status": "METADATA_SELECTION_ONLY_NOT_AN_INTAKE",
            "nodes": ancestry, "selected_masters": sorted(GATES),
            "original_b00_validation_still_required_by_original87ff": True})
        gate_index = out / "GATE_INDEX.json"
        R.command(c, "original-bba", [sys.executable, str(paths["preparer"]),
            "--repo", str(repo), "--evidence-root", str(root), "--expected-leaves", str(paths["expected"]),
            "--assembler", str(paths["assembler"]), "--accepted-directory", accepted_relative,
            "--intake-source-plan-sha256", bindings["source_plan_sha256"],
            "--intake-receipt-sha256", bindings["intake_receipt_sha256"],
            "--intake-modules-sha256", bindings["modules_sha256"],
            "--accepted-pairs", str(bindings["pairs"]),
            "--gate-index", str(gate_index), "--gate-index-sha256", R.sha(gate_index),
            "--out", str(out / "passed_manifest")], repo, R.LIMITS["wall_seconds"])
        manifest = out / "passed_manifest/input_manifest.json"
        R.command(c, "original87ff", [sys.executable, str(paths["assembler"]),
            "--manifest", str(manifest), "--manifest-sha256", R.sha(manifest),
            "--evidence-root", str(root), "--out", str(out / "assembly")],
            repo, R.LIMITS["wall_seconds"])
        outputs = verify_outputs(R, out, bindings, accepted_relative, observed)
        for name, binding in observed.items():
            p = Path(name)
            R.need(p.stat().st_size == binding["bytes"] and R.sha(p) == binding["sha256"],
                   "Observed input/output metadata changed")
        R.check_source(c, "final-source")
        R.write_json(evidence / "RESULT.json", {
            "schema": "e8-post-native10-d3-source-stage-result-v1",
            "status": "ORIGINAL80_PASSED_LEAVES_BOUND_SIX_D3_SOURCES_READY_NOT_COMPILED",
            "source_sha256": args.source_sha256, "actual_input": bindings,
            "gate_index_sha256": R.sha(gate_index), "outputs": outputs,
            "exact_observed_files": observed, "seconds": time.monotonic() - started,
            "original_bba_invocations": 1, "original87ff_invocations": 1,
            "original_b00_recovered_entry_required_by_original87ff": True,
            "intake_main_invocations": 0, "compiler_invocations": 0, "checker_invocations": 0,
            "predicate_or_graph_queries": 0, "acceptance_claimed": False})
    except BaseException as error:
        R.write_json(evidence / "FAILED.json", {
            "status": "FAILED_SOURCE_STAGE_OUTPUTS_PRESERVED",
            "error_type": type(error).__name__, "error": str(error),
            "seconds": time.monotonic() - started, "acceptance_claimed": False})
        raise


if __name__ == "__main__":
    main()

