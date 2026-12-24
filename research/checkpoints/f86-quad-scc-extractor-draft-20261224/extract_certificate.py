#!/usr/bin/env python3
"""Extract ranks and cyclicity colors from previously retained adjacency only.

This program never imports or calls the physical evaluator, directTarget,
advance, or analyze. A successful output is a certificate CANDIDATE: Lean
must independently verify complete physical edge coverage and soundness.
"""
import argparse
from array import array
import hashlib
import json
import math
import os
from pathlib import Path
import resource
import shutil
import sys
import time
import traceback

PERIOD = 684
PHASES = 228
BASE = 19
CELLS = 4
CODES = BASE ** CELLS
GUARD = 64 * 1024 * 1024
UINT32_LIMIT = 2 ** 32
ROOT_PAIRS = [[4, 6], [4, 15], [13, 6], [13, 15]]
PIN_SPEC_SHA256 = "18c7c6812c56af624652985c774e5925777f47973cffbf898eac783e552e0ace"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def checked_json(path, sha256, size=None):
    raw = Path(path).read_bytes()
    require(size is None or len(raw) == size, "input byte count: " + str(path))
    require(digest(raw) == sha256, "input SHA256: " + str(path))
    return json.loads(raw)


def safe_member(root, name):
    rel = Path(name)
    require(not rel.is_absolute() and ".." not in rel.parts, "unsafe member path")
    path = (root / rel).resolve()
    require(path.is_relative_to(root.resolve()), "member leaves retained directory")
    require(path.is_file(), "missing retained member: " + name)
    return path


def disk_guard(path):
    require(shutil.disk_usage(path).free >= GUARD, "64 MiB output guard")


def atomic_json(path, value):
    path = Path(path)
    require(not path.exists(), "refusing to replace output: " + str(path))
    disk_guard(path.parent)
    tmp = path.with_name(path.name + ".partial")
    with tmp.open("x", encoding="utf-8", newline="\n") as stream:
        json.dump(value, stream, separators=(",", ":"), ensure_ascii=True)
        stream.write("\n")
        stream.flush()
        os.fsync(stream.fileno())
    os.replace(tmp, path)
    directory = os.open(path.parent, os.O_RDONLY)
    try:
        os.fsync(directory)
    finally:
        os.close(directory)
    raw = path.read_bytes()
    return {"path": path.name, "bytes": len(raw), "sha256": digest(raw)}


def checked_codes(values, name):
    require(isinstance(values, list), "not a list: " + name)
    previous = -1
    for value in values:
        require(type(value) is int and 0 <= value < CODES, "bad code: " + name)
        require(value > previous, "unsorted or repeated code: " + name)
        previous = value


def root_codes(pairs):
    return [((a * BASE + b) * BASE + c) * BASE + d
            for a, b in pairs for c in range(BASE) for d in range(BASE)]


def load_retained(input_path, progress_path, retained_root, pins):
    """Read each exact chunk once; construct the memo graph, not a trajectory."""
    require(array("I").itemsize == 4, "uint32 representation unavailable")
    require(array("i").itemsize == 4, "int32 representation unavailable")
    data = checked_json(input_path, pins["input_sha256"], pins["input_bytes"])
    progress = checked_json(progress_path, pins["progress_sha256"], pins["progress_bytes"])
    require(data["period"] == PERIOD and data["transition_table_period"] == PHASES,
            "physical period pins")
    require(data["cut"] == 2 and data["state_cells"] == CELLS and
            data["source_inspected_cells"] == 5 and data["coefficient_bound"] == 18,
            "physical shape pins")
    require(data["root_pairs"] == ROOT_PAIRS, "root pair pin")
    require(len(data["phaseWords"]) == 114 and
            all(isinstance(row, list) and len(row) == 3 and
                all(type(x) is int and 0 <= x <= 18 for x in row)
                for row in data["phaseWords"]), "bulk literal shape")
    require(progress["schema"] == "f86-quad-hosted-progress-v1" and
            progress["status"] == "NATIVE_ANALYSIS_COMPLETE", "progress status")
    require(str(progress["run_id"]) == pins["run_id"] and
            str(progress["run_attempt"]) == "1", "authentic run pin")
    require(progress["commit"] == pins["original_hosted_commit"] and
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
    inputs = []
    for ordinal, binding in enumerate(progress["chunks"]):
        require(binding["index"] == ordinal and
                binding["path"] == "chunks/discovery_%03d.json" % ordinal,
                "chunk ordering/path")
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
        for row, values in completed:
            require(type(row) is int and 0 <= row <= PERIOD and row not in seen_rows,
                    "duplicate/invalid actual frontier row")
            checked_codes(values, "frontier row %d" % row)
            if row == 0:
                require(values == root_codes(ROOT_PAIRS), "initial root order")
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
        require(after["new_source_states"] == sources and
                after["local_assignments"] == assignments, "cumulative source counters")
        previous = {key: after[key] for key in previous}
        inputs.append({key: binding[key] for key in ("index", "path", "sha256", "bytes")})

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
    for code in root_codes(ROOT_PAIRS):
        require(index[code] > 0, "accepted root missing from memo graph")
        roots.append(index[code] - 1)
    bulk_heads = [data["phaseWords"][phase % 114][2] for phase in range(PHASES)]
    return {"index": index, "phase": phases, "code": codes, "offsets": offsets,
            "targets": targets, "roots": roots, "bulk_heads": bulk_heads,
            "inputs": inputs, "retained_assignments": assignments}


def strongly_connected(offsets, targets):
    """Iterative Kosaraju; final ranks are separately checked on every edge."""
    count = len(offsets) - 1
    reverse_offsets = array("I", [0]) * (count + 1)
    for target in targets:
        reverse_offsets[target + 1] += 1
    for node in range(count):
        reverse_offsets[node + 1] += reverse_offsets[node]
    cursor = array("I", reverse_offsets)
    reverse_targets = array("I", [0]) * len(targets)
    for source in range(count):
        for edge in range(offsets[source], offsets[source + 1]):
            target = targets[edge]
            reverse_targets[cursor[target]] = source
            cursor[target] += 1
    del cursor

    seen = bytearray(count)
    order, stack, next_edge = array("I"), array("I"), array("I")
    for start in range(count):
        if seen[start]:
            continue
        seen[start] = 1
        stack.append(start)
        next_edge.append(offsets[start])
        while stack:
            node = stack[-1]
            edge = next_edge[-1]
            if edge == offsets[node + 1]:
                order.append(node)
                stack.pop()
                next_edge.pop()
                continue
            next_edge[-1] = edge + 1
            target = targets[edge]
            if not seen[target]:
                seen[target] = 1
                stack.append(target)
                next_edge.append(offsets[target])
    require(len(order) == count, "incomplete finishing order")
    del seen, next_edge

    component = array("i", [-1]) * count
    sizes, representatives = array("I"), array("I")
    for start in reversed(order):
        if component[start] >= 0:
            continue
        label = len(sizes)
        require(label < 2 ** 31, "component rank overflow")
        component[start] = label
        stack.append(start)
        size = 0
        while stack:
            node = stack.pop()
            size += 1
            for edge in range(reverse_offsets[node], reverse_offsets[node + 1]):
                target = reverse_targets[edge]
                if component[target] < 0:
                    component[target] = label
                    stack.append(target)
        sizes.append(size)
        representatives.append(start)
    del reverse_offsets, reverse_targets, order, stack
    for source in range(count):
        for edge in range(offsets[source], offsets[source + 1]):
            require(component[source] <= component[targets[edge]],
                    "SCC rank is not topologically increasing")
    return component, sizes, representatives


def classify_components(graph, component, sizes, representatives, period=PERIOD):
    """Ranks/colors are candidates, not trusted SCC assertions in the Lean gate."""
    count, components = len(graph["code"]), len(sizes)
    offsets, targets = graph["offsets"], graph["targets"]
    all_head, has_root = bytearray([1]) * components, bytearray(components)
    bad_example = array("i", [-1]) * components
    for node in range(count):
        label = component[node]
        if graph["code"][node] // (BASE ** 3) != graph["bulk_heads"][graph["phase"][node]]:
            all_head[label] = 0
            if bad_example[label] < 0:
                bad_example[label] = node
    for node in graph["roots"]:
        has_root[component[node]] = 1
    depth = array("i", [-1]) * count
    colors = array("I", [0]) * count
    records, failures = [], []
    for label in range(components):
        if not has_root[label]:
            continue
        record = {"rank": label, "vertices": sizes[label]}
        if all_head[label]:
            record.update(kind="bulk_head", divisor=0)
            records.append(record)
            continue
        start = representatives[label]
        depth[start] = 0
        stack, visited = array("I", [start]), array("I")
        divisor = 0
        internal_edges = 0
        while stack:
            node = stack.pop()
            visited.append(node)
            for edge in range(offsets[node], offsets[node + 1]):
                target = targets[edge]
                if component[target] != label:
                    continue
                internal_edges += 1
                if depth[target] < 0:
                    depth[target] = depth[node] + 1
                    stack.append(target)
                divisor = math.gcd(divisor, abs(depth[node] + 1 - depth[target]))
        require(len(visited) == sizes[label], "incomplete component potential")
        if internal_edges == 0:
            require(sizes[label] == 1, "acyclic component is not singleton")
            divisor = period + 1
        else:
            require(divisor > 0, "cyclic component has zero period")
        for node in visited:
            colors[node] = depth[node] % divisor
        for node in visited:
            for edge in range(offsets[node], offsets[node + 1]):
                target = targets[edge]
                if component[target] == label:
                    require(colors[target] == colors[node] + 1 or
                            colors[target] + divisor == colors[node] + 1,
                            "internal edge fails exact cyclicity color rule")
        node = bad_example[label]
        record.update(divisor=divisor, internal_edges=internal_edges,
                      bad_head_example=[graph["phase"][node], graph["code"][node]])
        if period % divisor:
            record["kind"] = "period_blocked"
        else:
            record["kind"] = "unresolved"
            failures.append(dict(record))
        records.append(record)
    return colors, records, failures


def write_certificate(out, graph, component, colors, records, failures, pins):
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
    bindings = atomic_json(out / "retained_input_bindings.json", graph["inputs"])
    return atomic_json(out / "CERTIFICATE.json", {
        "schema": "p196-right-quad-scc-color-candidate-v1",
        "status": ("CANDIDATE_REQUIRES_LEAN_COVERAGE_AND_SOUNDNESS" if not failures
                   else "INSUFFICIENT_SCC_CYCLICITY_CERTIFICATE"),
        "run_id": pins["run_id"], "cut": 2, "physical_period": PERIOD,
        "memo_phases": PHASES, "base": BASE, "state_cells": CELLS,
        "phase_files": entries, "root_components": component_receipt,
        "roots": root_receipt, "retained_input_bindings": bindings,
        "vertices": len(graph["code"]), "edges": len(graph["targets"]),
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
    parser.add_argument("--pins", required=True)
    parser.add_argument("--input", required=True)
    parser.add_argument("--progress", required=True)
    parser.add_argument("--retained-root", required=True)
    parser.add_argument("--out", required=True)
    args = parser.parse_args()
    out = Path(args.out).resolve()
    require(not out.exists(), "output directory must be fresh")
    out.mkdir(parents=True)
    disk_guard(out)
    started = time.monotonic()
    stage = "intent"
    try:
        pins_raw = Path(args.pins).read_bytes()
        require(digest(pins_raw) == PIN_SPEC_SHA256, "frozen pin specification hash")
        pins = json.loads(pins_raw)
        require(pins["schema"] == "p196-quad-scc-extractor-input-v1", "pin schema")
        atomic_json(out / "INTENT.json", {
            "status": "ADJACENCY_ONLY_CERTIFICATE_EXTRACTION_STARTED",
            "pins_sha256": digest(pins_raw),
            "extractor_sha256": digest(Path(__file__).read_bytes()),
            "original_transition_queries_authorized": False,
            "retained_run_id": pins["run_id"]})
        stage = "load_retained"
        graph = load_retained(Path(args.input), Path(args.progress),
                              Path(args.retained_root), pins)
        stage = "scc"
        component, sizes, representatives = strongly_connected(
            graph["offsets"], graph["targets"])
        stage = "classify_colors"
        colors, records, failures = classify_components(
            graph, component, sizes, representatives)
        stage = "write_certificate"
        certificate = write_certificate(
            out, graph, component, colors, records, failures, pins)
        usage = resource.getrusage(resource.RUSAGE_SELF)
        atomic_json(out / "OUTCOME.json", {
            "status": ("EXTRACTION_COMPLETE_CANDIDATE" if not failures
                       else "EXTRACTION_COMPLETE_INSUFFICIENT"),
            "certificate": certificate, "components": len(sizes),
            "root_components": len(records), "unresolved_components": len(failures),
            "elapsed_seconds": time.monotonic() - started,
            "user_seconds": usage.ru_utime, "system_seconds": usage.ru_stime,
            "peak_rss_kib": usage.ru_maxrss, "new_physical_evaluations": 0,
            "Lean_verification_passed": False})
        return 0 if not failures else 2
    except BaseException as exc:
        failure = {"status": "EXTRACTION_FAILED_NO_PROOF_CLAIM", "stage": stage,
                   "exception": type(exc).__name__, "message": str(exc),
                   "elapsed_seconds": time.monotonic() - started,
                   "new_physical_evaluations": 0, "Lean_verification_passed": False}
        try:
            atomic_json(out / "FAILURE.json", failure)
        except BaseException:
            pass
        traceback.print_exc()
        return 1


if __name__ == "__main__":
    sys.exit(main())
