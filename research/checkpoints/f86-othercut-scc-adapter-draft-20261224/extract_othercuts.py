#!/usr/bin/env python3
"""Cut0/1 retained-adjacency adapter; the original cut2 core is byte-unchanged.

No physical transition, old analyze function, or saved root-label census is
executed. Final authentic PROGRESS hashes must be supplied by the reviewed
artifact intake before a ready pin file can be passed to this adapter.
"""
import argparse
from array import array
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import resource
import sys
import time
import traceback

PERIOD, PHASES, BASE, CELLS = 684, 228, 19, 4
CODES, UINT32_LIMIT = BASE ** CELLS, 2 ** 32
CORE_SHA256 = "8c8acbd811deb89a611c7e8f164452c252ce8f2e1cf4e25328bada8f8a9ac238"
KNOWN = {
  "0": {
    "cut": 0,
    "run_id": "51648296506",
    "run_attempt": "1",
    "original_hosted_commit": "e3f7b0db1a075c28b7a03cec06764a8fd5b2b8fe",
    "base_commit": "b6ab243e25274d65bd4d47b8d7b835257f785c4c",
    "original_program_sha256": "4977986ebd65bd8881ac35ab190561ddc8f2aedb1bc57c9db0187aa188ed0b5f",
    "input_sha256": "00aca86cd05da9feb5348d2db3a33a5a51ae2e9f96c79870c33ce963c3006157",
    "input_bytes": 13005,
    "outcome_sha256": "d6c18d1181ff4aa5036d8795e2a8c85a7de79c0724911ccfdf42fe8691f97b64",
    "outcome_bytes": 9006,
    "chunk_count": 43,
    "retained_sources": 1493490,
    "retained_assignments": 56752620,
    "root_pair_count": 27,
    "initial_root_count": 9747,
    "native_closed_root_count": 6,
    "root_block_count": 7
  },
  "1": {
    "cut": 1,
    "run_id": "51648296506",
    "run_attempt": "1",
    "original_hosted_commit": "e3f7b0db1a075c28b7a03cec06764a8fd5b2b8fe",
    "base_commit": "b6ab243e25274d65bd4d47b8d7b835257f785c4c",
    "original_program_sha256": "4977986ebd65bd8881ac35ab190561ddc8f2aedb1bc57c9db0187aa188ed0b5f",
    "input_sha256": "e39f2d82002116ea833cd81261d427d188bd264007110b4d68e64801ddac7fbf",
    "input_bytes": 14089,
    "outcome_sha256": "50e368892b5959604afcd18e80333f80c653fb7122d4f9312dbf2984203850bd",
    "outcome_bytes": 9169,
    "chunk_count": 44,
    "retained_sources": 1536962,
    "retained_assignments": 58404556,
    "root_pair_count": 62,
    "initial_root_count": 22382,
    "native_closed_root_count": 14,
    "root_block_count": 16
  }
}


def load_core(path):
    raw = Path(path).read_bytes()
    if hashlib.sha256(raw).hexdigest() != CORE_SHA256:
        raise ValueError("original cut2 core SHA256 mismatch")
    spec = importlib.util.spec_from_file_location("f86_retained_scc_core", path)
    if spec is None or spec.loader is None:
        raise ValueError("unable to import the pinned core")
    core = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(core)
    return core


def validate_pins(pins, core):
    require = core.require
    require(pins["schema"] == "p196-other-cut-scc-extractor-input-v1" and
            pins["status"] == "PINNED_ACTUAL_PROGRESS_READY", "unready actual progress pins")
    cut = pins["cut"]
    require(type(cut) is int and cut in (0, 1), "only the two original other-cut domains")
    for key, value in KNOWN[str(cut)].items():
        require(pins.get(key) == value, "changed original domain pin: " + key)
    require(isinstance(pins["progress_sha256"], str) and
            re.fullmatch(r"[0-9a-f]{64}", pins["progress_sha256"]) is not None,
            "missing authentic PROGRESS SHA256")
    require(type(pins["progress_bytes"]) is int and pins["progress_bytes"] > 0,
            "missing authentic PROGRESS byte count")
    require(pins["core_sha256"] == CORE_SHA256, "wrong unchanged core binding")


def validate_outcome_and_blocks(outcome_path, retained_root, pins, core):
    """Hash/read original evidence; never recompute any root-label support."""
    require, checked_json = core.require, core.checked_json
    outcome = checked_json(outcome_path, pins["outcome_sha256"], pins["outcome_bytes"])
    require(outcome["schema"] == "f86-quad-other-cut-native-outcome-v1" and
            outcome["status"] == "NATIVE_HEAD_FORCING_COMPLETE", "native outcome schema")
    for field, pin in (("cut", "cut"), ("run_id", "run_id"),
                       ("run_attempt", "run_attempt"), ("commit", "original_hosted_commit"),
                       ("base_commit", "base_commit"), ("program_sha256", "original_program_sha256"),
                       ("input_sha256", "input_sha256"), ("chunks", "chunk_count"),
                       ("distinct_sources", "retained_sources"),
                       ("local_assignments", "retained_assignments"),
                       ("total_roots", "initial_root_count"),
                       ("processed_roots", "initial_root_count"),
                       ("root_count", "native_closed_root_count")):
        require(outcome[field] == pins[pin], "native outcome binding: " + field)
    require(outcome["full_root_census_complete"] is True and
            outcome["all_actual_row_heads_forced_to_bulk"] is True and
            outcome["nonbulk_head_rows"] == [] and
            outcome["old_pair_triple_width_and_cut2_queries_reexecuted"] is False and
            outcome["transitions_reenumerated_per_root_block"] is False,
            "original outcome scope")
    require(len(outcome["root_states"]) == pins["native_closed_root_count"],
            "native closed-root inventory")
    require(len(outcome["root_blocks"]) == pins["root_block_count"],
            "native root-block inventory")
    first = closed = 0
    bindings = []
    for index, binding in enumerate(outcome["root_blocks"]):
        require(binding["index"] == index and
                binding["path"] == "root_blocks/block_%03d.json" % index and
                binding["first_root"] == first, "root-block order/interval")
        last = binding["last_root"]
        require(type(last) is int and first < last <= pins["initial_root_count"] and
                last - first <= 1444, "native root-block boundary")
        block = checked_json(core.safe_member(retained_root, binding["path"]),
                             binding["sha256"], binding["bytes"])
        require(block["cut"] == pins["cut"] and block["period"] == PERIOD and
                block["transition_table_period"] == PHASES, "root-block physical domain")
        require(block["root_block_start"] == first and block["root_block_end"] == last and
                block["initial_root_count"] == last - first, "root-block labels")
        require(len(block["root_states"]) == binding["root_cycles"] and
                block["nonbulk_head_rows"] == binding["nonbulk_head_rows"] == [],
                "retained root-block result")
        closed += binding["root_cycles"]
        first = last
        bindings.append({key: binding[key] for key in
                         ("index", "path", "sha256", "bytes", "first_root", "last_root",
                          "root_cycles")})
    require(first == pins["initial_root_count"] and
            closed == pins["native_closed_root_count"], "complete original root partition")
    return bindings


def load_other_retained(input_path, progress_path, retained_root, pins, core):
    """Read the other-cut retained graph, using its authentic unmodified schema."""
    require, checked_json = core.require, core.checked_json
    safe_member, root_codes = core.safe_member, core.root_codes
    checked_codes = core.checked_codes
    cut = pins["cut"]
    require(array("I").itemsize == 4, "uint32 representation unavailable")
    require(array("i").itemsize == 4, "int32 representation unavailable")
    data = checked_json(input_path, pins["input_sha256"], pins["input_bytes"])
    progress = checked_json(progress_path, pins["progress_sha256"], pins["progress_bytes"])
    require(data["period"] == PERIOD and data["transition_table_period"] == PHASES,
            "physical period pins")
    require(data["cut"] == cut and data["state_cells"] == CELLS and
            data["source_inspected_cells"] == 5 and data["coefficient_bound"] == 18,
            "physical shape pins")
    pairs = data["root_pairs"]
    require(len(pairs) == pins["root_pair_count"] and
            len(root_codes(pairs)) == pins["initial_root_count"], "initial root count")
    require(len(data["phaseWords"]) == 114 and
            all(isinstance(row, list) and len(row) == 3 and
                all(type(x) is int and 0 <= x <= 18 for x in row)
                for row in data["phaseWords"]), "bulk literal shape")
    require(progress["schema"] == "f86-quad-other-cut-progress-v1" and
            progress["status"] == "NATIVE_HEAD_FORCING_COMPLETE", "progress status")
    require(progress["cut"] == cut and progress["root_count"] == pins["initial_root_count"]
            and progress["logical_query_count"] == 1 and
            progress["old_pair_triple_width_and_cut2_queries_reexecuted"] is False,
            "other-cut original domain provenance")
    require(str(progress["run_id"]) == pins["run_id"] and
            str(progress["run_attempt"]) == "1", "authentic run pin")
    require(progress["base_commit"] == pins["base_commit"] and
            progress["commit"] == pins["original_hosted_commit"] and
            progress["program_sha256"] == pins["original_program_sha256"] and
            progress["input_sha256"] == pins["input_sha256"], "original provenance")
    require(len(progress["chunks"]) == pins["chunk_count"], "chunk count")
    require(progress["state_after"]["done"] is True and
            progress["state_after"]["actual_row"] == PERIOD, "unfinished discovery")

    # Slot0 means absent. Node IDs are original retained insertion order.
    index = array("I", [0]) * (PHASES * CODES)
    phases, codes = array("H"), array("I")
    offsets, packed = array("I", [0]), array("I")
    seen_rows = set()
    previous = {"actual_row": 0, "cursor": 0, "local_assignments": 0}
    sources = assignments = 0
    previous_hash = None
    inputs = []
    for ordinal, binding in enumerate(progress["chunks"]):
        require(binding["index"] == ordinal and
                binding["path"] == "chunks/discovery_%03d.json" % ordinal,
                "chunk ordering/path")
        require(binding["prior_chunk_sha256"] == previous_hash, "original chunk hash chain")
        path = safe_member(retained_root, binding["path"])
        chunk = checked_json(path, binding["sha256"], binding["bytes"])
        require(chunk["schema"] == "p196-full684-quad-reachable-chunk-v1", "chunk schema")
        require(chunk["start"] == previous, "actual retained boundary chain")
        delta = chunk["transition_delta"]
        require(len(delta) == chunk["new_source_states_delta"], "source delta count")
        require(chunk["local_assignments_delta"] == 38 * len(delta), "assignment delta")
        for record in delta:
            require(isinstance(record, list) and len(record) == 3, "transition record")
            phase, code, edges = record
            require(type(phase) is int and 0 <= phase < PHASES and
                    type(code) is int and 0 <= code < CODES, "source key")
            key = phase * CODES + code
            require(index[key] == 0, "repeated retained source key")
            node = len(codes)
            require(node + 1 < UINT32_LIMIT, "node index overflow")
            index[key] = node + 1
            phases.append(phase)
            codes.append(code)
            last_packed = last_target = -1
            require(isinstance(edges, list), "edge list")
            for entry in edges:
                require(type(entry) is int and 0 <= entry < CODES * 38,
                        "packed target/witness")
                target = entry // 38
                require(entry > last_packed and target > last_target,
                        "unsorted/repeated retained target")
                packed.append(entry)
                last_packed, last_target = entry, target
            require(len(packed) < UINT32_LIMIT, "edge index overflow")
            offsets.append(len(packed))
        completed = chunk["completed_frontiers"]
        terminal_extra = 0
        for frontier_index, (row, values) in enumerate(completed):
            require(type(row) is int and 0 <= row <= PERIOD and row not in seen_rows,
                    "duplicate/invalid actual frontier row")
            require(row == previous["actual_row"] + frontier_index,
                    "retained frontier row sequence")
            checked_codes(values, "frontier row %d" % row)
            if row == 0:
                require(values == root_codes(pairs), "initial root order")
            if row == PERIOD:
                terminal_extra += 1
                require(values == progress["state_after"]["frontier"],
                        "final actual frontier")
            seen_rows.add(row)
        require(chunk["completed_rows_delta"] == len(completed) - terminal_extra,
                "completed actual row count")
        sources += len(delta)
        assignments += chunk["local_assignments_delta"]
        after = chunk["state_after"]
        require(after["actual_row"] == previous["actual_row"] + chunk["completed_rows_delta"]
                and after["done"] == (after["actual_row"] == PERIOD), "actual row advancement")
        require(after["new_source_states"] == sources and
                after["local_assignments"] == assignments, "cumulative source counters")
        previous = {key: after[key] for key in previous}
        inputs.append({key: binding[key] for key in ("index", "path", "sha256", "bytes")})
        previous_hash = binding["sha256"]

    require(seen_rows == set(range(PERIOD + 1)), "missing retained actual frontiers")
    require(sources == pins["retained_sources"] == progress["new_source_states"],
            "final retained source count")
    require(assignments == pins["retained_assignments"] == progress["local_assignments"],
            "final retained assignment count")
    require(previous == {"actual_row": PERIOD, "cursor": 0,
                         "local_assignments": assignments}, "terminal retained boundary")
    # Conversion only: every native target must already be a retained source.
    # No missing transition is repaired or evaluated.
    targets = array("I")
    absent = []
    for node in range(len(codes)):
        next_phase = (phases[node] + 1) % PHASES
        for edge in range(offsets[node], offsets[node + 1]):
            target_code = packed[edge] // 38
            slot = index[next_phase * CODES + target_code]
            if not slot:
                if len(absent) < 32:
                    absent.append([phases[node], codes[node], next_phase, target_code])
            else:
                targets.append(slot - 1)
    require(not absent, "memo graph is not closed; absent targets " + repr(absent))
    require(len(targets) == len(packed), "retained edge conversion")
    roots = []
    for code in root_codes(pairs):
        require(index[code] > 0, "accepted root missing from memo graph")
        roots.append(index[code] - 1)
    bulk_heads = [data["phaseWords"][phase % 114][cut] for phase in range(PHASES)]
    return {"index": index, "phase": phases, "code": codes, "offsets": offsets,
            "targets": targets, "roots": roots, "bulk_heads": bulk_heads,
            "inputs": inputs, "retained_assignments": assignments}


def write_other_certificate(out, graph, component, colors, records, failures, pins, core):
    atomic_json = core.atomic_json
    phase_dir = out / "phases"
    phase_dir.mkdir()
    entries = []
    index = graph["index"]
    for phase in range(PHASES):
        rows = []
        for code in range(CODES):
            slot = index[phase * CODES + code]
            if slot:
                node = slot - 1
                rows.append([code, component[node], colors[node]])
        receipt = atomic_json(phase_dir / ("%03d.json" % phase),
                              {"phase": phase, "bulk_head": graph["bulk_heads"][phase],
                               "nodes": rows})
        receipt["path"] = "phases/" + receipt["path"]
        receipt["nodes"] = len(rows)
        entries.append(receipt)
    component_receipt = atomic_json(out / "root_components.json", records)
    root_receipt = atomic_json(out / "roots.json",
                              [[graph["code"][node], component[node]]
                               for node in graph["roots"]])
    bindings = atomic_json(out / "retained_input_bindings.json", {
        "chunks": graph["inputs"], "root_blocks": graph["root_block_bindings"],
        "progress_sha256": pins["progress_sha256"], "progress_bytes": pins["progress_bytes"],
        "outcome_sha256": pins["outcome_sha256"], "outcome_bytes": pins["outcome_bytes"]})
    return atomic_json(out / "CERTIFICATE.json", {
        "schema": "p196-right-quad-scc-color-candidate-v1",
        "status": ("CANDIDATE_REQUIRES_LEAN_COVERAGE_AND_SOUNDNESS" if not failures
                   else "INSUFFICIENT_SCC_CYCLICITY_CERTIFICATE"),
        "run_id": pins["run_id"], "cut": pins["cut"], "physical_period": PERIOD,
        "memo_phases": PHASES, "base": BASE, "state_cells": CELLS,
        "period_map_default_for_unlisted_ranks": 1,
        "phase_files": entries, "root_components": component_receipt,
        "roots": root_receipt, "retained_input_bindings": bindings,
        "vertices": len(graph["code"]), "edges": len(graph["targets"]),
        "native_initial_root_count": pins["initial_root_count"],
        "native_closed_root_count": pins["native_closed_root_count"],
        "native_root_block_count": pins["root_block_count"],
        "original_input_sha256": pins["input_sha256"],
        "unresolved_root_components": failures,
        "original_transition_evaluations_performed": 0,
        "original_analyze_calls": 0, "Lean_compiled": False,
        "physical_cap_claimed": False, "P196_resolved": False,
        "proof_obligations": [
            "Every accepted root code belongs to the phase0 domain.",
            "For every phase-domain source and every one of the19x2 actual witnesses, each legal physical target is in the next-phase domain and its rank is no smaller.",
            "Each root rank is classified as bulk-head or positive-divisor period-blocked.",
            "Every vertex of a bulk-head root rank has the actual prescribed head.",
            "Every internal edge of a period-blocked root rank increments its bounded color modulo its positive divisor, which does not divide684.",
            "Ranks along a closed684 path are constant; then the applicable head or cyclicity conclusion follows.",
            "The original684 cap projection is applied with its genuine width, independent rows, actual suffix carry and closing edge."
        ]})


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--core", default=str(Path(__file__).resolve().parents[1] /
                        "f86-quad-scc-extractor-draft-20261224" / "extract_certificate.py"))
    parser.add_argument("--pins", required=True)
    parser.add_argument("--pins-sha256", required=True)
    parser.add_argument("--input", required=True)
    parser.add_argument("--progress", required=True)
    parser.add_argument("--outcome", required=True)
    parser.add_argument("--retained-root", required=True)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    core = load_core(Path(args.core))
    core.require(re.fullmatch(r"[0-9a-f]{64}", args.pins_sha256) is not None,
                 "reviewed pin-file SHA256 is required")
    out = Path(args.out).resolve()
    core.require(not out.exists(), "output directory must be fresh")
    out.mkdir(parents=True)
    core.disk_guard(out)
    started = time.monotonic()
    stage = "validate_final_pins"
    try:
        pins_raw = Path(args.pins).read_bytes()
        core.require(core.digest(pins_raw) == args.pins_sha256, "pin-file hash binding")
        pins = json.loads(pins_raw)
        validate_pins(pins, core)
        core.atomic_json(out / "INTENT.json", {
            "status": "OTHER_CUT_ADJACENCY_ONLY_EXTRACTION_STARTED",
            "pins_sha256": core.digest(pins_raw),
            "adapter_sha256": core.digest(Path(__file__).read_bytes()),
            "unchanged_core_sha256": CORE_SHA256,
            "cut": pins["cut"], "retained_run_id": pins["run_id"],
            "original_transition_queries_authorized": False})
        stage = "read_original_outcome_and_root_block_bindings"
        block_bindings = validate_outcome_and_blocks(
            Path(args.outcome), Path(args.retained_root), pins, core)
        stage = "load_retained"
        graph = load_other_retained(
            Path(args.input), Path(args.progress), Path(args.retained_root), pins, core)
        graph["root_block_bindings"] = block_bindings
        stage = "scc_using_unchanged_core"
        component, sizes, representatives = core.strongly_connected(
            graph["offsets"], graph["targets"])
        stage = "classify_colors_using_unchanged_core"
        colors, records, failures = core.classify_components(
            graph, component, sizes, representatives)
        stage = "write_cut_bound_certificate"
        certificate = write_other_certificate(
            out, graph, component, colors, records, failures, pins, core)
        usage = resource.getrusage(resource.RUSAGE_SELF)
        core.atomic_json(out / "OUTCOME.json", {
            "status": ("EXTRACTION_COMPLETE_CANDIDATE" if not failures
                       else "EXTRACTION_COMPLETE_INSUFFICIENT"),
            "cut": pins["cut"], "certificate": certificate,
            "components": len(sizes), "root_components": len(records),
            "unresolved_components": len(failures),
            "native_initial_root_count": pins["initial_root_count"],
            "native_closed_root_count": pins["native_closed_root_count"],
            "elapsed_seconds": time.monotonic() - started,
            "user_seconds": usage.ru_utime, "system_seconds": usage.ru_stime,
            "peak_rss_kib": usage.ru_maxrss, "new_physical_evaluations": 0,
            "old_root_block_analysis_calls": 0, "Lean_verification_passed": False})
        return 0 if not failures else 2
    except BaseException as exc:
        failure = {"status": "OTHER_CUT_EXTRACTION_FAILED_NO_PROOF_CLAIM",
                   "stage": stage, "exception": type(exc).__name__, "message": str(exc),
                   "elapsed_seconds": time.monotonic() - started,
                   "new_physical_evaluations": 0, "old_root_block_analysis_calls": 0,
                   "Lean_verification_passed": False}
        try:
            core.atomic_json(out / "FAILURE.json", failure)
        except BaseException:
            pass
        traceback.print_exc()
        return 1


if __name__ == "__main__":
    sys.exit(main())
