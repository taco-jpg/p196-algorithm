#!/usr/bin/env python3
"""Source-only cut0/1 data emitter using the exact reviewed cut2 v2 helpers.
This program never imports a physical evaluator or SCC engine. It emits no
Lookup proof, no row129 pilot, no other numerical proof, and no acceptance.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import re
import sys
import time
import traceback
import types

SPEC_SHA256 = "d3325430f2336c0fd9a276779a77c92e03f2ea96863a2e5bf1bb9306743334cf"
BASE_SHA256 = "9f8c38f934148979f0c10992cdd0d2ad22bf427b7a594490ad9d5462a274a177"
BASE_PREFIX = "P196.PeriodicCapReturn.Full684QuadCertificate.Cut2"
BASE_NAMESPACE = "PeriodicCapReturn.Full684QuadCertificate.Cut2"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def load_base(path):
    raw = path.read_bytes()
    require(digest(raw) == BASE_SHA256, "unchanged v2 source helper binding")
    module = types.ModuleType("frozen_cut2_source_emitter_v2")
    module.__file__ = str(path.resolve())
    # Execute only this previously reviewed, hash-bound source-emission module.
    # Its __main__ guard remains false; no emitter main or external process runs.
    exec(compile(raw, str(path), "exec"), module.__dict__)
    require(module.PREFIX == BASE_PREFIX and module.NAMESPACE == BASE_NAMESPACE,
            "base renderer namespace")
    return module, raw


def retarget(base_raw, cut, phase=None, global_imports=False):
    """Change only namespace/import qualification, never any numeric payload."""
    require(cut in (0, 1), "only cut0/1 namespace adapters")
    text = base_raw.decode("utf-8")
    new_prefix = "P196.PeriodicCapReturn.Full684QuadCertificate.Cut%d" % cut
    new_namespace = "PeriodicCapReturn.Full684QuadCertificate.Cut%d" % cut
    old_ns = BASE_NAMESPACE if phase is None else BASE_NAMESPACE + ".Phase%03d" % phase
    new_ns = new_namespace if phase is None else new_namespace + ".Phase%03d" % phase
    begin = "namespace " + old_ns + "\n"
    end = "end " + old_ns + "\n"
    require(text.count(begin) == 1 and text.count(end) == 1,
            "unambiguous namespace-only renderer adaptation")
    text = text.replace(begin, "namespace " + new_ns + "\nopen " + BASE_NAMESPACE + "\n")
    text = text.replace(end, "end " + new_ns + "\n")
    if global_imports:
        old_import = "import " + BASE_PREFIX + "."
        require(text.count(old_import) == 229, "all global data imports")
        text = text.replace(old_import, "import " + new_prefix + ".")
    else:
        # Phase and period modules still import the ONE shared Lookup module.
        require(text.startswith("import " + BASE_PREFIX + ".Lookup\n"),
                "shared generic lookup import changed")
    return text.encode("utf-8")


def verify_certificate(base, root, selected, spec):
    raw = base.pinned(root, selected["certificate"])
    out_raw = base.pinned(root, selected["outcome"])
    cert, outcome = json.loads(raw), json.loads(out_raw)
    expected = selected["expected"]
    fields = {
        "schema": "p196-right-quad-scc-color-candidate-v1",
        "status": "CANDIDATE_REQUIRES_LEAN_COVERAGE_AND_SOUNDNESS",
        "run_id": selected["original_native_run"], "cut": selected["cut"],
        "physical_period": 684, "memo_phases": 228, "base": 19, "state_cells": 4,
        "period_map_default_for_unlisted_ranks": 1,
        "vertices": expected["vertices"], "edges": expected["edges"],
        "native_initial_root_count": expected["initial_roots"],
        "native_closed_root_count": expected["closed_roots"],
        "native_root_block_count": expected["root_blocks"],
        "original_input_sha256": expected["original_input_sha256"],
        "unresolved_root_components": [],
        "original_transition_evaluations_performed": 0, "original_analyze_calls": 0,
        "Lean_compiled": False, "physical_cap_claimed": False, "P196_resolved": False,
    }
    for key, value in fields.items():
        require(cert.get(key) == value, "certificate field mismatch: " + key)
    require(outcome["status"] == "EXTRACTION_COMPLETE_CANDIDATE"
            and outcome["cut"] == selected["cut"], "actual SCC outcome/cut")
    require(outcome["certificate"] == selected["certificate"], "outcome/certificate identity")
    for field in ("components", "root_components"):
        require(outcome[field] == expected[field], "SCC outcome " + field)
    require(outcome["unresolved_components"] == 0
            and outcome["new_physical_evaluations"] == 0
            and outcome["old_root_block_analysis_calls"] == 0
            and outcome["Lean_verification_passed"] is False, "SCC outcome scope")
    require(outcome["native_initial_root_count"] == expected["initial_roots"]
            and outcome["native_closed_root_count"] == expected["closed_roots"],
            "initial/closed root counters")
    require(len(cert["phase_files"]) == 228, "complete actual phase list")
    for phase, pin in enumerate(cert["phase_files"]):
        require(pin["path"] == "phases/%03d.json" % phase, "phase descriptor order")
        base.natural(pin["nodes"], "phase nodes", 19 ** 4 + 1)
        base.natural(pin["bytes"], "phase bytes")
        require(re.fullmatch(r"[0-9a-f]{64}", pin["sha256"]) is not None, "phase hash")
    require(sum(p["nodes"] for p in cert["phase_files"]) == expected["vertices"],
            "phase counts do not cover declared vertices")
    return cert, raw, out_raw


def validate_records(base, component_raw, roots_raw, cert, selected):
    records, roots = json.loads(component_raw), json.loads(roots_raw)
    expected = selected["expected"]
    require(type(records) is list and len(records) == expected["root_components"],
            "actual root-component count")
    last = -1
    periods = {}
    kinds = {"bulk_head": 0, "period_blocked": 0}
    for record in records:
        rank = base.natural(record["rank"], "root rank", expected["components"])
        require(rank > last, "root-component ranks must be strictly sorted")
        last = rank
        vertices = base.natural(record["vertices"], "component size", cert["vertices"] + 1)
        require(vertices > 0, "empty root component")
        kind = record["kind"]
        require(kind in kinds, "unclassified root component")
        kinds[kind] += 1
        divisor = base.natural(record["divisor"], "root period")
        if kind == "bulk_head":
            require(divisor == 0, "bulk root period must be0")
        else:
            require(divisor == 685 and vertices == 1 and record["internal_edges"] == 0,
                    "zero-color/singleton precondition differs: " + json.dumps(record))
        periods[rank] = divisor
    require(type(roots) is list and len(roots) == expected["initial_roots"],
            "complete initial root count")
    roots_by_code = {}
    for row in roots:
        require(type(row) is list and len(row) == 2, "root entry shape")
        code = base.natural(row[0], "root code", 19 ** 4)
        rank = base.natural(row[1], "root rank", expected["components"])
        require(code not in roots_by_code and rank in periods, "root-rank binding")
        roots_by_code[code] = rank
    return records, roots_by_code, kinds


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--cut", type=int, choices=(0, 1), required=True)
    parser.add_argument("--source-sha256", required=True)
    parser.add_argument("--spec", default=str(Path(__file__).with_name("INPUT_SPEC.json")))
    parser.add_argument("--base-emitter", required=True)
    parser.add_argument("--lookup-source", required=True)
    parser.add_argument("--checker-root", required=True)
    parser.add_argument("--certificate-dir", required=True)
    parser.add_argument("--out", required=True)
    parser.add_argument("--guard-root")
    args = parser.parse_args()
    own_raw = Path(__file__).read_bytes()
    require(re.fullmatch(r"[0-9a-f]{64}", args.source_sha256) is not None
            and digest(own_raw) == args.source_sha256, "reviewed adapter source pin")
    spec_raw = Path(args.spec).read_bytes()
    require(digest(spec_raw) == SPEC_SHA256, "frozen input specification")
    spec = json.loads(spec_raw)
    require(spec["schema"] == "p196-othercut-zero-color-data-emitter-v1", "schema")
    selected = spec["cuts"][str(args.cut)]
    require(selected["cut"] == args.cut, "selected cut")
    base, base_raw = load_base(Path(args.base_emitter))
    require(len(base_raw) == spec["base_emitter"]["bytes"], "base helper size")
    lookup_raw = Path(args.lookup_source).read_bytes()
    require(digest(lookup_raw) == spec["shared_lookup"]["sha256"]
            and len(lookup_raw) == spec["shared_lookup"]["bytes"],
            "shared generic lookup source pin")
    checker_bindings = base.verify_checker(Path(args.checker_root), spec)
    cert_root = Path(args.certificate_dir).resolve()
    cert, cert_raw, outcome_raw = verify_certificate(base, cert_root, selected, spec)
    out = Path(args.out).absolute()
    require(not out.exists(), "output directory must be fresh")
    out.parent.mkdir(parents=True, exist_ok=True)
    guard = Path(args.guard_root).resolve() if args.guard_root else out.parent.resolve()
    base.disk_guard(guard)
    out.mkdir()
    started = time.monotonic()
    stage = "intent"
    files, inventory, statistics, input_bindings = {}, [], [], []
    prefix = selected["generated_module_prefix"]
    namespace = selected["generated_namespace"]
    source_dir = "sources/" + prefix.replace(".", "/")
    def write(relative, raw):
        receipt = base.atomic_write(out, relative, raw, guard)
        files[relative] = {k: receipt[k] for k in ("sha256", "bytes")}
        return receipt
    def source(name, base_render, adapted_render, origin):
        relative = source_dir + "/" + name + ".lean.txt"
        receipt = write(relative, adapted_render)
        inventory.append({"module": prefix + "." + name, "path": relative,
                          **receipt, "input_origin": origin,
                          "unchanged_v2_render_sha256": digest(base_render),
                          "namespace_import_adaptation_only": True,
                          "Lean_compiled": False})
    try:
        write("EMISSION_INTENT.json", base.json_bytes({
            "status": "OTHER_CUT_SOURCE_EMISSION_STARTED_NO_QUERY",
            "cut": args.cut, "source_sha256": digest(own_raw),
            "spec_sha256": SPEC_SHA256, "base_helper_sha256": digest(base_raw),
            "shared_lookup_sha256": digest(lookup_raw),
            "actual_artifact": selected["artifact"],
            "actual_SCC_run": selected["SCC_run"],
            "certificate_sha256": digest(cert_raw),
            "SCC_or_physical_queries_authorized": False,
            "Lean_processes_authorized": False, "guard_bytes": base.MIN_FREE}))
        write("provenance/CERTIFICATE.json", cert_raw)
        write("provenance/OUTCOME.json", outcome_raw)
        stage = "preserve_and_validate_root_records"
        component_raw = base.pinned(cert_root, cert["root_components"])
        roots_raw = base.pinned(cert_root, cert["roots"])
        write("provenance/root_components.json", component_raw)
        write("provenance/roots.json", roots_raw)
        records, roots_by_code, kinds = validate_records(
            base, component_raw, roots_raw, cert, selected)
        base_periods = base.periods_source(records, cert["root_components"]["sha256"])
        source("Periods", base_periods, retarget(base_periods, args.cut),
               cert["root_components"])
        for phase, pin in enumerate(cert["phase_files"]):
            stage = "phase_%03d" % phase
            try:
                raw, rows, stats = base.verify_phase(cert_root, phase, pin, cert["vertices"])
            except Exception:
                # Preserve authentic conflicting colors when the semantic guard fails.
                # A hash-mismatched payload is never relabelled authenticated.
                try:
                    failed_raw = base.pinned(cert_root, pin)
                    write("provenance/failed_phase_%03d.json" % phase, failed_raw)
                except Exception:
                    pass
                raise
            if phase == 0:
                actual_roots = {code: rank for code, rank, color in rows
                                if code in roots_by_code}
                require(actual_roots == roots_by_code, "root identities do not match phase0")
            rendered = base.phase_source(phase, rows, pin["sha256"])
            source("Phase%03d" % phase, rendered, retarget(rendered, args.cut, phase), pin)
            statistics.append(stats)
            input_bindings.append({"phase": phase, **pin})
            print(json.dumps({"cut": args.cut, "phase_committed": phase,
                              "source_sha256": inventory[-1]["sha256"],
                              "nodes": len(rows)}), flush=True)
        stage = "global_data"
        rendered = base.global_source()
        source("Global", rendered, retarget(rendered, args.cut, global_imports=True),
               {"phases": 228, "period_default": 1, "shared_lookup": spec["shared_lookup"]})
        require(len(inventory) == 230, "complete othercut data source count")
        require(not any(x["module"].endswith((".Lookup", ".Pilot129", ".PilotTransport129"))
                        for x in inventory), "duplicate lookup or numerical pilot emitted")
        registry = {
            "Full684QuadCut%dData" % args.cut: {
                "id": "full684-quad-cut%d-data" % args.cut,
                "title": "Uncompiled exact cut%d sparse certificate data" % args.cut,
                "scope": "Data definitions only; no finite check or head-forcing equation is asserted.",
                "roots": [prefix + ".Global"],
                "modules": [x["module"] for x in inventory],
                "endpoints": [], "endpoint_modules": {}}}
        write("REGISTRY_DATA.json", base.json_bytes(registry))
        write("SOURCE_INVENTORY.json", base.json_bytes({
            "status": "UNCOMPILED_OTHER_CUT_DATA_SOURCE",
            "cut": args.cut, "sources": inventory,
            "shared_lookup": spec["shared_lookup"],
            "new_Lean_lemma_sources": [], "numerical_checks_emitted": [],
            "row129_pilot_repeated": False}))
        write("INPUT_BINDINGS.json", base.json_bytes({
            "selected_cut": selected, "checker": checker_bindings,
            "phase_files": input_bindings, "root_components": cert["root_components"],
            "roots": cert["roots"], "observed_root_kinds": kinds,
            "zero_color_and_singleton_guards_passed": True,
            "source_sha256": digest(own_raw), "spec_sha256": SPEC_SHA256,
            "base_helper_sha256": digest(base_raw),
            "shared_lookup_sha256": digest(lookup_raw),
            "original_native_graph_reexecuted": False,
            "original_SCC_traversal_reexecuted": False}))
        write("PHASE_STATISTICS.json", base.json_bytes({
            "origin": "Authenticated stored fields only; no graph traversal.",
            "cut": args.cut, "phases": statistics,
            "total_nodes": sum(x["nodes"] for x in statistics),
            "total_nonzero_colors": sum(x["nonzero_colors"] for x in statistics),
            "native_initial_roots": selected["expected"]["initial_roots"],
            "native_closed_roots": selected["expected"]["closed_roots"]}))
        write("README.md", (
            "# Othercut sparse certificate data\n\n"
            "These are uncompiled exact data definitions, not checked numerical equations.\n"
            "All228 original phase hashes and every original zero color were checked.\n"
            "Blocked root records had to be singleton/zero-internal-edge/period685; differences fail.\n"
            "The v2 emitter helpers were reused without mutation; only namespace/import qualification changes.\n"
            "The original Cut2.Lookup source and zero-color lemma are shared without duplication.\n"
            "No row129 pilot, other numerical check, physical query, or SCC traversal was repeated.\n"
            "The current cut and original228 lookup phases remain explicit.\n"
            "Complete kernel root/row checks are still mandatory before mathematical use.\n"
            "No head forcing, cap exclusion, arbitrary-period result, or P196 claim is asserted.\n"
        ).encode("utf-8"))
        stage = "final_manifest"
        manifest = {"schema": "f86-source-manifest-v1",
                    "status": "OTHER_CUT_DATA_SOURCE_EMITTED_NO_LEAN_ACCEPTANCE",
                    "files": dict(files)}
        manifest_receipt = base.atomic_write(
            out, "source_manifest.json", base.json_bytes(manifest), guard)
        result = {
            "status": "OTHER_CUT_SOURCE_EMISSION_COMPLETE_NO_LEAN_ACCEPTANCE",
            "cut": args.cut, "source_modules": len(inventory), "phase_files": 228,
            "manifest": manifest_receipt, "elapsed_seconds": time.monotonic() - started,
            "new_physical_evaluations": 0, "new_SCC_traversals": 0,
            "new_numerical_proofs": 0, "duplicated_lookup_modules": 0,
            "Lean_processes": 0, "P196_resolved": False}
        base.atomic_write(out, "EMISSION_OUTCOME.json", base.json_bytes(result), guard)
        print(json.dumps(result), flush=True)
        return 0
    except BaseException as exc:
        failure = {
            "status": "OTHER_CUT_EMISSION_FAILED_PRESERVE_AUTHENTIC_DATA",
            "cut": args.cut, "stage": stage, "exception": type(exc).__name__,
            "message": str(exc), "committed_sources": len(inventory),
            "elapsed_seconds": time.monotonic() - started,
            "new_physical_evaluations": 0, "new_SCC_traversals": 0,
            "Lean_processes": 0, "P196_resolved": False}
        try:
            base.atomic_write(out, "FAILURE.json", base.json_bytes(failure), guard)
        except BaseException:
            pass
        print(json.dumps(failure), file=sys.stderr, flush=True)
        traceback.print_exc()
        return 1


if __name__ == "__main__":
    sys.exit(main())
