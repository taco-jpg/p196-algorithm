"""Draft original-P196 anchored-successor constraints; not yet dispatchable.

The complete source-major scan is source=0..19, symbol=0..18. The caller
must bind accepted Lean normalization, prefix-seen equivalence, and native
prefix-exclusion transport before making a new original-P196 query.
This file neither creates a solver nor runs a query or proof.
"""

ANCHORS = 20
PAIR_SYMBOLS = 19
SCAN_LENGTH = ANCHORS * PAIR_SYMBOLS
SEEN_TAG = "P196AnchoredSuccessorSeenV1"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def add_anchored_successor_order(learner):
    """Emit exactly PrefixSeenConstraints on the existing native d atoms."""
    n = learner.k
    require(type(n) is int and n >= ANCHORS,
            "Original DFA must have at least twenty states")
    require(not getattr(learner, "_anchored_successor_order_applied", False),
            "Anchored successor constraints were already emitted")
    before = learner.ids.top
    # Existing transition atoms must all precede this additional block.
    # A missing atom rejects the attempted preparation before any clause.
    destinations = {}
    for source in range(ANCHORS):
        for symbol in range(PAIR_SYMBOLS):
            i = source * PAIR_SYMBOLS + symbol
            for q in range(ANCHORS, n):
                destinations[i, q] = learner.ids.id(("d", source, symbol, q))
    require(learner.ids.top == before,
            "Required original native transition atoms were not allocated")
    seen = lambda i, q: learner.ids.id((SEEN_TAG, i, q))
    counts = {"initial": 0, "forward": 0, "destination": 0,
              "reverse": 0, "predecessor": 0}

    def emit(family, clause):
        learner.clause(clause)
        counts[family] += 1

    for q in range(ANCHORS, n):
        emit("initial", [-seen(0, q)])
    for i in range(SCAN_LENGTH):
        for q in range(ANCHORS, n):
            current, following = seen(i, q), seen(i + 1, q)
            destination = destinations[i, q]
            emit("forward", [-current, following])
            emit("destination", [-destination, following])
            emit("reverse", [-following, current, destination])
            if q > ANCHORS:
                emit("predecessor", [-destination, seen(i, q - 1)])

    free = n - ANCHORS
    expected = {"initial": free, "forward": SCAN_LENGTH * free,
                "destination": SCAN_LENGTH * free,
                "reverse": SCAN_LENGTH * free,
                "predecessor": SCAN_LENGTH * max(free - 1, 0)}
    require(counts == expected, "Anchored clause-family counts differ")
    require(learner.ids.top - before == (SCAN_LENGTH + 1) * free,
            "Fresh prefix-seen variable accounting differs")
    learner._anchored_successor_order_applied = True
    return {
        "schema": "p196-original-anchor20-symbol19-prefix-seen-v1",
        "states": n, "anchor_labels": ANCHORS,
        "pair_symbols": PAIR_SYMBOLS, "scan_length": SCAN_LENGTH,
        "scan_order": "source-major:19*source+symbol",
        "clause_families": counts, "clauses": sum(counts.values()),
        "new_variables": learner.ids.top - before,
        "new_transition_variables": 0,
        "state_reachability_requirement": False,
        "unused_state_occurrence_requirement": False,
        "original_transition_and_final_constraints_replaced": False,
        "solver_calls": 0,
        "lean_normalization_and_equivalence_required_before_dispatch": True,
        "lean_theorem_asserted_by_this_program": False,
    }
