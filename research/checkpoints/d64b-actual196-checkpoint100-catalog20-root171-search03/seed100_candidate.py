"""Validate a saved SAT assignment without a solver or an orbit computation.
Gates: complete DIMACS satisfaction, unchanged native exact product checker,
independent canonical Horn rows, original four-state safety, exact seed100.
"""
from __future__ import annotations
import argparse
import hashlib
import json
from collections import deque
from pathlib import Path
from seed100_common import (CASE, STATES, N100_TEXT, identity, load_vendor,
                            read_exact, read_scope, require, write_json_new)
from seed100_catalog import check_catalog_candidate, MAX_TRIE_NODES, MAX_CATALOG_WORDS

def read_json_bounded(path, cap):
    raw = Path(path).read_bytes()
    require(len(raw) <= cap, "JSON input bound")
    return json.loads(raw), identity(raw)

def parse_model(path, variables):
    require(Path(path).stat().st_size <= 64 * 1024 * 1024, "model size")
    values = {}
    status = None
    ended = False
    for line in Path(path).read_text(encoding="ascii").splitlines():
        if not line or line.startswith("c"):
            continue
        fields = line.split()
        if fields[0] == "s":
            require(status is None and fields == ["s", "SATISFIABLE"], "exact SAT status")
            status = "SATISFIABLE"
        elif fields[0] == "v":
            require(not ended, "no model text after terminator")
            for token in fields[1:]:
                literal = int(token)
                if literal == 0:
                    ended = True
                    continue
                require(not ended and 1 <= abs(literal) <= variables, "model literal")
                var, val = abs(literal), literal > 0
                require(var not in values or values[var] == val, "contradictory model")
                values[var] = val
        else:
            raise ValueError("unexpected model line")
    require(status == "SATISFIABLE" and ended, "complete SAT model")
    require(len(values) == variables, "every allocated variable assigned")
    return values

def check_cnf(path, metadata, values):
    require(Path(path).stat().st_size == metadata["query_cnf"]["bytes"], "CNF byte count")
    digest = hashlib.sha256()
    rows = 0
    with Path(path).open("rb") as f:
        header = f.readline()
        digest.update(header)
        require(header == f'p cnf {metadata["variables"]} {metadata["clauses"]}\n'.encode(), "DIMACS header")
        for raw in f:
            digest.update(raw)
            literals = [int(t) for t in raw.split()]
            require(literals and literals[-1] == 0 and 0 not in literals[:-1], "complete clause")
            require(all(abs(v) in values for v in literals[:-1]), "assigned clause variables")
            require(any(values[abs(v)] == (v > 0) for v in literals[:-1]), "unsatisfied clause")
            rows += 1
    require(rows == metadata["clauses"], "all clauses checked")
    require(digest.hexdigest() == metadata["query_cnf"]["sha256"], "complete CNF digest")
    return rows

def decode_candidate(variable_rows, values):
    require(len(variable_rows) == len(values), "complete variable map")
    ids = set()
    transitions = {}
    finals = {}
    for var, key in variable_rows:
        require(type(var) is int and 1 <= var <= len(values) and var not in ids, "unique variable id")
        ids.add(var)
        require(isinstance(key, list) and key, "atom key")
        if key[0] == "d":
            _, q, letter, dest = key
            require(0 <= q < STATES and 0 <= letter < 19 and 0 <= dest < STATES, "DFA atom")
            transitions[q, letter, dest] = values[var]
        elif key[0] == "f":
            _, q, end = key
            require(0 <= q < STATES, "final state")
            if end == ["E"]:
                slot = 0
            else:
                require(len(end) == 2 and end[0] == "C" and type(end[1]) is int and 0 <= end[1] < 10, "center atom")
                slot = end[1] + 1
            require((q, slot) not in finals, "unique final atom")
            finals[q, slot] = values[var]
        elif key[0] == "catalog_path":
            require(len(key) == 3 and type(key[1]) is int and 0 <= key[1] < MAX_TRIE_NODES
                    and type(key[2]) is int and 0 <= key[2] < STATES, "catalog trace atom")
        elif key[0] == "catalog_accept":
            require(len(key) == 2 and type(key[1]) is int and 0 <= key[1] < MAX_CATALOG_WORDS,
                    "catalog endpoint atom")
        else:
            require(key[0] in ("Rc", "X", "Rs"), "only unchanged global auxiliary atoms")
    require(len(transitions) == STATES * 19 * STATES, "entire transition array")
    require(len(finals) == STATES * 11, "entire final array")
    delta = []
    for q in range(STATES):
        row = []
        for letter in range(19):
            destinations = [p for p in range(STATES) if transitions[q, letter, p]]
            require(len(destinations) == 1, "one-hot transition")
            row.append(destinations[0])
        delta.append(row)
    return {"base": 10, "k": STATES, "delta": delta,
            "accept": [[finals[q, z] for z in range(11)] for q in range(STATES)]}

def center_slot(center):
    if center is None:
        return 0
    require(type(center) is int and 0 <= center <= 18 and center % 2 == 0, "canonical center")
    return center // 2 + 1

def monitor_step(m, letter):
    if m == 0:
        return 1 if letter <= 9 else (2 if letter == 11 else 3)
    if m == 1:
        return 1 if letter <= 9 else 3
    if m == 2:
        return 2 if letter in (0, 11) else 3
    return 3

def bad_terminal(m, center):
    applicable = not (m == 0 and (center is None or center == 0))
    return applicable and ((m in (0, 1) and (center is None or center <= 9))
                           or (m == 2 and (center is None or center == 0)))

def canonical_witness(candidate, tables):
    delta, finals = candidate["delta"], candidate["accept"]
    require(tables["schema"] == "d64b-canonical-folded-literal-rows-v1", "canonical table schema")
    require(len(tables["states"]) == 46 and tables["initial_state_ids"] == [0, 1], "canonical initial views")
    by_source = [[] for _ in range(46)]
    for source, letter, out, target in tables["edges"]:
        require(0 <= source < 46 and 0 <= target < 46 and 0 <= letter < 19 and 0 <= out < 19, "literal edge")
        by_source[source].append((letter, out, target))
    horn = {(0, 0, 0), (1, 0, 0)}
    queue = deque(sorted(horn))
    while queue:
        s, a, b = queue.popleft()
        for letter, out, target in by_source[s]:
            item = (target, delta[a][letter], delta[b][out])
            if item not in horn:
                horn.add(item)
                queue.append(item)
        require(len(horn) <= 46 * STATES * STATES, "finite Horn bound")
    for s, center, extra, output_center in tables["terminals"]:
        for a in range(STATES):
            for b in range(STATES):
                if (s, a, b) in horn and finals[a][center_slot(center)]:
                    target = b if extra is None else delta[b][extra]
                    require(finals[target][center_slot(output_center)], "canonical Horn terminal")
    monitor = {(0, 0)}
    queue = deque(sorted(monitor))
    while queue:
        a, m = queue.popleft()
        for letter in range(1 if m == 0 else 0, 19):
            item = (delta[a][letter], monitor_step(m, letter))
            if item not in monitor:
                monitor.add(item)
                queue.append(item)
        require(len(monitor) <= 4 * STATES, "finite safety bound")
    centers = [None] + [2 * digit for digit in range(10)]
    for a, m in monitor:
        for center in centers:
            if bad_terminal(m, center):
                require(not finals[a][center_slot(center)], "canonical safety terminal")
    # Independent decimal-string fold of the saved N100 literal.
    ds = [int(x) for x in N100_TEXT]
    require(len(ds) == 47, "literal width")
    pairs = [ds[i] + ds[-1 - i] for i in range(23)]
    center = 2 * ds[23]
    a = 0
    for letter in pairs:
        a = delta[a][letter]
    require(finals[a][center_slot(center)], "checkpoint100 acceptance")
    return {"schema": "d64b-seed100-canonical-witness-v1", "case": CASE,
            "candidate": candidate, "states": tables["states"],
            "horn_true": sorted(map(list, horn)), "monitor_true": sorted(map(list, monitor)),
            "seed_pairs": pairs, "seed_center_coefficient": center,
            "original_seed_required": False, "kernel_checked": False}

def check(scope_path, vendor_directory, build_directory, model_path, tables_path, output_directory):
    scope, scope_pin = read_scope(scope_path)
    build_dir = Path(build_directory)
    meta, _ = read_json_bounded(build_dir / "build_result.json", 65536)
    require(meta["case"] == CASE and meta["scope"] == scope_pin, "exact built scope")
    require(meta["states"] == STATES and meta["partial"] is False and meta["symmetry_breaking"] is False, "build relation")
    require(meta["global_encoder_body_unchanged"] is True and meta["solver_calls"] == 0, "builder semantics")
    require(meta["schema"] == "d64b-seed100-catalog-root171-build-result-v1", "material encoding result")
    require(meta["catalog_rows"] == scope["global_catalog"]["rows"], "exact catalog input")
    require(meta["root_row_units_authority"] == scope["root_row_units"], "exact accepted unit authority")
    require(meta["root_row_units"]["unit_clauses"] == 171
            and meta["root_row_units"]["new_variables"] == 0
            and meta["root_row_units"]["vendor_bfs_sb_called"] is False
            and meta["root_row_units"]["all_states_reachable_required"] is False,
            "root units only, with no reachability or auxiliary-variable cut")
    require(meta["catalog_negative_units"] == 1491 and meta["catalog_implications"] == 877
            and meta["seed_clause_count"] == 1, "complete propagation and seed rows")
    require(0 < meta["variables"] <= 2_000_000 and 0 < meta["clauses"] <= 30_000_000, "build bounds")
    variable_raw = read_exact(build_dir / "variables.json", meta["variable_map"], 256 * 1024 * 1024)
    variable_rows = json.loads(variable_raw)
    model = parse_model(model_path, meta["variables"])
    checked_rows = check_cnf(build_dir / "query.cnf", meta, model)
    candidate = decode_candidate(variable_rows, model)
    require(all(target <= letter + 1 for letter, target in enumerate(candidate["delta"][0])),
            "root-unit condition in the same decoded complete DFA")
    tables = json.loads(read_exact(tables_path, scope["canonical_tables"], 1024 * 1024))
    witness = canonical_witness(candidate, tables)
    require(witness["seed_pairs"] == meta["seed"]["pairs"], "independent seed pairs")
    require(witness["seed_center_coefficient"] == meta["seed"]["canonical_center_coefficient"], "independent center")
    modules = load_vendor(vendor_directory, with_checker=True)
    native_ok, native_details = modules["check.py"].exact_check(candidate)
    require(native_ok is True, "unchanged native exact product check")
    catalog_check = check_catalog_candidate(candidate, scope_path, scope)
    output = Path(output_directory)
    output.mkdir(parents=True, exist_ok=False)
    candidate_pin = write_json_new(output / "candidate.json", candidate)
    witness_pin = write_json_new(output / "certificate_witness.json", witness)
    report = {"schema": "d64b-seed100-candidate-check-v1", "case": CASE,
              "status": "PASS_NUMERIC_CANDIDATE_KERNEL_PENDING", "scope": scope_pin,
              "all_cnf_clauses_checked": checked_rows, "native_exact_product": native_details,
              "catalog": catalog_check,
              "root_row_units": meta["root_row_units"],
              "canonical_horn_reachable": len(witness["horn_true"]),
              "canonical_monitor_reachable": len(witness["monitor_true"]),
              "candidate": candidate_pin, "witness": witness_pin,
              "solver_calls": 0, "orbit_steps_computed": 0, "lean_invocations": 0,
              "p196_conclusion": False}
    write_json_new(output / "candidate_check.json", report)
    return report

def main():
    parser = argparse.ArgumentParser()
    for name in ("scope", "vendor", "build", "model", "tables", "out"):
        parser.add_argument("--" + name, required=True)
    a = parser.parse_args()
    check(a.scope, a.vendor, a.build, a.model, a.tables, a.out)

if __name__ == "__main__":
    main()
