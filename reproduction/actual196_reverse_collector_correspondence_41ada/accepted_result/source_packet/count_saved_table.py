#!/usr/bin/env python3
"""Count proposed reverse rows from the exact saved quotient table only.

No transducer call, old census, clause emission, solver or proof is performed.
The saved table's historical status text is preserved; acceptance is supplied
separately by its original source/object/receipt bindings.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path

TABLE_SHA = "5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86"
QUOTIENT_ROWS_SHA = "51dcfea1f013e4a60d84c58d892455e56612ab1c708feedcfe507bebca5a6ba4"

def need(value, message):
    if not value:
        raise ValueError(message)

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--table", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    need(args.table.is_file() and not args.table.is_symlink(), "Use the exact original saved table")
    need(not args.output.exists(), "Preserve the first completed count receipt")
    raw = args.table.read_bytes()
    need(hashlib.sha256(raw).hexdigest() == TABLE_SHA, "Saved table bytes differ")
    table = json.loads(raw)
    need(table["canonical_quotient_rows_sha256"] == QUOTIENT_ROWS_SHA, "Quotient row binding differs")
    groups = [tuple(row) for row in table["source_groups"]]
    targets = [tuple(row) for row in table["target_inputs"]]
    need(len(groups) == len(set(groups)) == 38 and all(groups), "Saved source groups differ")
    need(len(targets) == len(set(targets)) == 62, "Saved target/input groups differ")
    apps = {target: [] for target in targets}
    for pair, application in table["routes"]:
        target = tuple(pair)
        app = (tuple(application[0]), application[1])
        need(target in apps and app[0] in groups, "Saved route has no matching group")
        # The accepted targetApplications definition removes duplicate pairs.
        if app not in apps[target]:
            apps[target].append(app)
    need(sum(len(v) for v in apps.values()) == 314 and all(apps.values()), "Saved route inventory differs")
    group_rows = [sources for sources in groups if len(sources) != 1]
    route_rows = [(target, values) for target, values in apps.items() if len(values) != 1]
    group_coeff = len(group_rows)
    route_coeff = len(route_rows)
    group_literals = sum(1 + len(sources) for sources in group_rows)
    route_literals = sum(1 + len(values) for _, values in route_rows)
    need((group_coeff, route_coeff, group_literals, route_literals) == (12, 58, 37, 368),
         "Proposed reverse-clause inventory differs from the saved table")
    group_max = max(1 + len(sources) for sources in group_rows)
    route_max = max(1 + len(values) for _, values in route_rows)
    result = {
        "schema": "p196-profile-collector-reverse-saved-table-counts-v1",
        "status": "EXACT_SAVED_TABLE_PROJECTION_NO_CLAUSE_EMISSION",
        "table_sha256": TABLE_SHA, "table_bytes": len(raw),
        "original_table_status_retained": table["status"],
        "canonical_quotient_rows_sha256": QUOTIENT_ROWS_SHA,
        "program_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "source_groups": len(groups), "source_singleton_aliases_unchanged": len(groups) - group_coeff,
        "target_inputs": len(targets), "route_singleton_aliases_unchanged": len(targets) - route_coeff,
        "group_cardinality_histogram": dict(sorted(Counter(map(len, groups)).items())),
        "route_cardinality_histogram": dict(sorted(Counter(map(len, apps.values())).items())),
        "group_clause_coefficient_n2": group_coeff, "route_clause_coefficient_n2": route_coeff,
        "total_clause_coefficient_n2": group_coeff + route_coeff,
        "group_literal_coefficient_n2": group_literals, "route_literal_coefficient_n2": route_literals,
        "total_literal_coefficient_n2": group_literals + route_literals,
        "group_maximum_clause_length": group_max, "route_maximum_clause_length": route_max,
        "maximum_clause_length": max(group_max, route_max), "new_variables": 0,
        "coordinates": "all ordered DFA pairs (a,b), including the diagonal",
        "cutoff_fixed_in_advance": False,
        "source_group_rows": [list(sources) for sources in group_rows],
        "route_rows": [{"target_input": list(target),
            "applications": [[list(sources), out] for sources, out in values]}
            for target, values in route_rows],
        "at_states36": {"states": 36,
            "group_clauses": group_coeff * 36**2, "route_clauses": route_coeff * 36**2,
            "total_clauses": (group_coeff + route_coeff) * 36**2,
            "group_literals": group_literals * 36**2, "route_literals": route_literals * 36**2,
            "total_literals": (group_literals + route_literals) * 36**2,
            "new_variables": 0, "maximum_clause_length": max(group_max, route_max)},
        "transducer_calls": 0, "old_census_repeated": 0, "clause_emissions": 0,
        "solver_calls": 0, "native_queries": 0, "Lean_calls": 0, "accepted_proof_replays": 0,
        "proof_status": "NEW_CLAUSE_CORRESPONDENCE_PENDING_FIRST_LEAN_VERIFICATION",
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x") as handle:
        handle.write(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": result["status"], "at_states36": result["at_states36"],
        "output_sha256": hashlib.sha256(args.output.read_bytes()).hexdigest()}, sort_keys=True))

if __name__ == "__main__":
    main()
