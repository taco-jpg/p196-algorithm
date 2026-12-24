#!/usr/bin/env python3
"""Lossless dictionary encoding of the checked three-cell (3,7) table.

No constraint relaxation, mathematical proof, or Lean generation occurs here.
Every decoded entry must match the original complete binary table.
"""
from pathlib import Path
from collections import Counter
import array
import hashlib
import json
import os
import resource
import signal
import struct
import sys

ROOT = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def intern(value, values, indices):
    if value not in indices:
        indices[value] = len(values)
        values.append(value)
    return indices[value]


def main():
    resource.setrlimit(resource.RLIMIT_AS, (512*1024**2, 512*1024**2))
    resource.setrlimit(resource.RLIMIT_CPU, (30, 35))
    signal.alarm(60)
    if hasattr(os, "sched_getaffinity"):
        os.sched_setaffinity(0, {min(os.sched_getaffinity(0))})
    table = ROOT/"front_three_exact_potential/w3_a7.u64le"
    receipt = ROOT/"front_three_exact_potential/w3_a7.json"
    tight = ROOT/"front_three_exact_potential_tight.json"
    checked = json.loads(receipt.read_text())
    raw = table.read_bytes()
    H = array.array("Q");H.frombytes(raw)
    if sys.byteorder != "little":H.byteswap()
    assert len(H) == 18*19**3
    assert checked["status"] == "FEASIBLE"
    assert checked["independent_verification"]["table_sha256"] == sha(table)
    assert all(h % 2 == 0 for h in H)
    rows, row_index = [], {}
    matrices, matrix_index = [], {}
    slices, slice_index = [], {}
    outer_ids = []
    for a in range(18):
        slice_ids = []
        for p in range(19):
            matrix_ids = []
            for f in range(19):
                base = ((a*19+p)*19+f)*19
                row = tuple(h//2 for h in H[base:base+19])
                matrix_ids.append(intern(row, rows, row_index))
            slice_ids.append(intern(tuple(matrix_ids), matrices, matrix_index))
        outer_ids.append(intern(tuple(slice_ids), slices, slice_index))
    # A second independently decoded representation uses a base-7 natural
    # for each 19-entry row, with t=0 in the least significant position.
    row_codes = [sum(h*7**t for t, h in enumerate(row)) for row in rows]
    assert all(0 <= h <= 6 for row in rows for h in row)
    rebuilt = bytearray()
    for a in range(18):
      for p in range(19):
       for f in range(19):
        rid = matrices[slices[outer_ids[a]][p]][f]
        for t in range(19):
            h1 = 2*rows[rid][t]
            h2 = 2*((row_codes[rid]//7**t)%7)
            assert h1 == h2
            rebuilt.extend(struct.pack("<Q", h1))
    assert bytes(rebuilt) == raw
    original_rows = [tuple(H[i:i+19]) for i in range(0, len(H), 19)]
    pins = {str(p.relative_to(ROOT)): sha(p) for p in [Path(__file__), table,
            receipt, tight, ROOT/"front_three_exact_potential_search.cpp",
            ROOT/"front_three_exact_potential_search.py", ROOT/"front_three_cycle_lift.py"]}
    stats = {"states": len(H), "distinct_t_rows": len(rows),
             "distinct_f_t_matrices": len(matrices), "distinct_outer_slices": len(slices),
             "all_H_even": True, "half_H_range": [0, 6],
             "H_value_counts": dict(sorted(Counter(H).items())),
             "constant_t_rows_with_multiplicity": sum(len(set(row)) == 1 for row in original_rows),
             "total_t_rows_with_multiplicity": len(original_rows),
             "dictionary_scalar_entries": 19*len(rows)+19*len(matrices)+19*len(slices)+len(outer_ids),
             "packed_row_dictionary_entries": len(rows)+19*len(matrices)+19*len(slices)+len(outer_ids),
             "decoded_table_sha256": hashlib.sha256(rebuilt).hexdigest(),
             "decoded_entries_checked": len(H),
             "base7_row_decode_checked": True}
    output = {"status": "EXACT LOSSLESS ENCODING; Lean certificate pending",
              "weight": 3, "allowance": 7, "shape": [18, 19, 19, 19],
              "outer_index_offset": 1, "value_multiplier": 2,
              "decode": "H(a,p,f,t) = 2 * rows[matrices[slices[outer_ids[a-1]][p]][f]][t]",
              "packed_row_decode": "H(a,p,f,t) = 2 * ((row_codes_base7[row_id] / 7^t) % 7)",
              "rows": rows, "row_codes_base7": [str(code) for code in row_codes],
              "matrices": matrices, "slices": slices, "outer_ids": outer_ids,
              "statistics": stats, "source_pins": pins}
    target = ROOT/"front_three_exact_potential_dictionary.json"
    target.write_text(json.dumps(output, separators=(",", ":"))+"\n")
    cycle = json.loads(tight.read_text())
    handoff = {"status": "EXACT COMPUTATIONAL OPTIMUM; not yet Lean-verified",
               "claim": "3*erosion + H(target) <= H(source) + 7*growth",
               "natural_potential_range": [0, 12], "weight": 3, "allowance": 7,
               "states": len(H), "edges_checked": checked["independent_verification"]["all_edges_checked"],
               "singleton_seed": "H(source) >= 6 when any allowed nongrowth edge consumes its singleton",
               "singleton_seed_count": checked["seed_count"],
               "initial_left_state": [8, 3, 8, 11], "initial_right_state": [8, 5, 13, 13],
               "initial_left_H": checked["independent_verification"]["initial_left"],
               "initial_right_H": checked["independent_verification"]["initial_right"],
               "matching_cycle": {"file": tight.name, "sha256": sha(tight),
                                  "edges": cycle["cycle_edges"], "growth": cycle["cycle_growth"],
                                  "erosion": cycle["cycle_erosion"], "exact_equality": "3*14 = 7*6"},
               "compression": stats, "dictionary_sha256": sha(target),
               "search_reported_wall_seconds": checked["seconds"],
               "search_wall_seconds": checked["wall_seconds"],
               "search_updates": checked["updates"],
               "search_resource_limits": checked["resource_limits"],
               "source_pins": pins,
               "publishable_files": ["front_three_exact_potential_search.cpp", "front_three_exact_potential_search.py",
                  "front_three_exact_potential_tight.py", "front_three_exact_potential_compress.py",
                  "front_three_exact_potential/compile.json", "front_three_exact_potential/w3_a7.json",
                  "front_three_exact_potential/w3_a7.compressed.json", "front_three_exact_potential_tight.json",
                  "front_three_exact_potential_dictionary.json", "front_three_exact_potential_handoff.json"],
               "scope": ["All 18*19^3 abstract states with both outer inlet and deep inlet bits.",
                         "The matching cycle proves only an obstruction to strengthening this finite relaxation.",
                         "No assertion that this abstract cycle is realized by an ordinary decimal orbit.",
                         "Root owns the Lean table, matching-cycle theorem, and actual three-cell adapter.",
                         "No P196 verdict or new actual-orbit theorem is claimed here."]}
    (ROOT/"front_three_exact_potential_handoff.json").write_text(json.dumps(handoff, indent=2)+"\n")
    print(json.dumps({"statistics": stats, "dictionary_bytes": target.stat().st_size,
                      "dictionary_sha256": sha(target),
                      "handoff_sha256": sha(ROOT/"front_three_exact_potential_handoff.json")}))


if __name__ == "__main__":main()
