"""Inert start-row label normalization for the reviewed total seed100 encoder.

This is not vendor bfs_sb. It does not require all states to be reachable.
Call only after the complete global encoder rows have allocated every d atom.
The exact full seed, Catalog, candidate checker and exporter remain external
unchanged inputs; this module performs no build, solve, or work on import.
"""
from seed100_common import require

def add_root_row_bounds(encoder, spool):
    require(encoder.b == 10 and encoder.k == 20 and encoder.R == 19,
            "exact base10, total20-state, nineteen-letter scope")
    require(encoder.partial is False, "total transition rows required")
    before_variables = encoder.pool.top
    before_clauses = spool.count
    for letter in range(19):
        for target in range(letter + 2, 20):
            variable = encoder.d(0, letter, target)
            require(encoder.pool.top == before_variables,
                    "all transition atoms must already exist; no new variables")
            require(encoder.pool.obj(variable) == ("d", 0, letter, target),
                    "exact existing native transition atom")
            spool.append([-variable])
    require(encoder.pool.top == before_variables, "zero auxiliary variables")
    require(spool.count - before_clauses == 171, "exact start-row unit count")
    return {
        "schema": "d64b-seed100-start-row-bound-v1",
        "states": 20,
        "letters": 19,
        "new_variables": 0,
        "unit_clauses": 171,
        "condition": "d(0,a,p) implies p <= a+1",
        "start_state_fixed": 0,
        "all_states_reachable_required": False,
        "vendor_bfs_sb_called": False,
        "seed_word_changed": False,
        "global_rows_changed": False,
        "solver_calls": 0,
        "orbit_steps": 0
    }
