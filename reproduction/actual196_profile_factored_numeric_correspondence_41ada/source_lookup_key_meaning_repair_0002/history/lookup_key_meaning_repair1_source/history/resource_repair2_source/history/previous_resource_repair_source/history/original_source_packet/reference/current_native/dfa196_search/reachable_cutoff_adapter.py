"""Source-only original-P196 reachable-prefix ordering extension.

Call only after the unchanged anchored_successor_adapter and actual
source-bound acceptance of the reachable-order and AnchorPrefixBridge
proofs. The caller owns all proof gates and original candidate checks.
This module creates no solver, runs no query, and reads no external data.

For each free state q, active[q] means q < an unknown cutoff K. The four
families preserve every possible unreachable tail. Long predecessor
clauses directly match reachable_predecessor_clause; no extension of the
accepted fixed380 prefix-seen theorem is assumed.
"""

import json

ANCHORS = 20
PAIR_SYMBOLS = 19
ANCHOR_SCAN_LENGTH = ANCHORS * PAIR_SYMBOLS
CUTOFF_TAG = "P196AnchoredReachableCutoffV1"
ORDER = "anchor20-symbol19-reachable-prefix-first-occurrence"


def require(ok, message):
    if not ok:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=True, allow_nan=False)


def expected_parent_record(n):
    """Exact existing anchored-adapter result schema; no parent execution."""
    free = n - ANCHORS
    families = {
        "initial": free,
        "forward": ANCHOR_SCAN_LENGTH * free,
        "destination": ANCHOR_SCAN_LENGTH * free,
        "reverse": ANCHOR_SCAN_LENGTH * free,
        "predecessor": ANCHOR_SCAN_LENGTH * max(free - 1, 0),
    }
    return {
        "schema": "p196-original-anchor20-symbol19-prefix-seen-v1",
        "states": n, "anchor_labels": ANCHORS,
        "pair_symbols": PAIR_SYMBOLS, "scan_length": ANCHOR_SCAN_LENGTH,
        "scan_order": "source-major:19*source+symbol",
        "clause_families": families, "clauses": sum(families.values()),
        "new_variables": (ANCHOR_SCAN_LENGTH + 1) * free,
        "new_transition_variables": 0,
        "state_reachability_requirement": False,
        "unused_state_occurrence_requirement": False,
        "original_transition_and_final_constraints_replaced": False,
        "solver_calls": 0,
        "lean_normalization_and_equivalence_required_before_dispatch": True,
        "lean_theorem_asserted_by_this_program": False,
    }


def expected_accounting(n):
    """Closed-form bookkeeping for this P196-specific extension."""
    free = n - ANCHORS
    pairs = free * (free - 1) // 2
    families = {
        "cutoff_prefix": max(free - 1, 0),
        "upward_closure": PAIR_SYMBOLS * (ANCHORS * free + pairs),
        "earlier_source_discovery": free,
        "reachable_predecessor": PAIR_SYMBOLS * free * max(free - 1, 0),
    }
    free_scan_entries = PAIR_SYMBOLS * free
    scan_index_sum = ((ANCHOR_SCAN_LENGTH + PAIR_SYMBOLS * n - 1)
                      * free_scan_entries // 2)
    literal_count = (
        2 * max(free - 1, 0)
        + 2 * PAIR_SYMBOLS * ANCHORS * free
        + 3 * PAIR_SYMBOLS * pairs
        + free + PAIR_SYMBOLS * (ANCHORS + n - 1) * free // 2
        + max(free - 1, 0) * (2 * free_scan_entries + scan_index_sum)
    )
    longest = (PAIR_SYMBOLS * n + 1 if free >= 2 else
               PAIR_SYMBOLS * (n - 1) + 1 if free == 1 else 0)
    return families, literal_count, longest


def add_reachable_cutoff_order(learner, anchored_record):
    """Add cutoff/discovery/closure and guarded free-source ordering.

    The already emitted380 anchor-row ordering constraints are retained.
    States below20 are implicitly active; each remaining state gets one
    fresh active Boolean. No particular K or total-state count is selected.
    """
    n = learner.k
    require(type(n) is int and n >= ANCHORS,
            "Original P196 DFA must have at least twenty states")
    require(getattr(learner, "_anchored_successor_order_applied", None) is True,
            "The unchanged anchored-successor block must precede this extension")
    require(not getattr(learner, "_anchored_reachable_cutoff_applied", False),
            "Reachable cutoff constraints were already emitted")
    require(type(anchored_record) is dict
            and canonical(anchored_record) == canonical(expected_parent_record(n)),
            "The exact original anchored block record differs")

    before = learner.ids.top
    require(type(before) is int and before >= 0, "Invalid native ID bound")
    destinations = {}
    for source in range(n):
        for symbol in range(PAIR_SYMBOLS):
            for target in range(ANCHORS, n):
                destinations[source, symbol, target] = learner.ids.id(
                    ("d", source, symbol, target))
    require(learner.ids.top == before,
            "Required original transition atoms were not allocated")
    require(all(type(v) is int and 0 < v <= before
                for v in destinations.values()),
            "An original transition atom has an invalid ID")

    free = n - ANCHORS
    active = {q: learner.ids.id((CUTOFF_TAG, q)) for q in range(ANCHORS, n)}
    require(learner.ids.top == before + free
            and sorted(active.values()) == list(range(before + 1, before + free + 1)),
            "The cutoff namespace must allocate exactly fresh consecutive IDs")
    expected, expected_literals, expected_longest = expected_accounting(n)
    counts = {name: 0 for name in expected}
    literals = 0
    longest = 0

    def emit(family, clause):
        nonlocal literals, longest
        learner.clause(clause)
        counts[family] += 1
        literals += len(clause)
        longest = max(longest, len(clause))

    # Membership is a prefix with0..19 already true. All-false and
    # all-true free memberships represent K=20 and K=N respectively.
    for q in range(ANCHORS, n - 1):
        emit("cutoff_prefix", [-active[q + 1], active[q]])

    # Downward/equal destinations need no additional clause: monotonicity
    # already makes them active whenever their source is active.
    for source in range(n):
        for symbol in range(PAIR_SYMBOLS):
            for target in range(max(ANCHORS, source + 1), n):
                clause = [-destinations[source, symbol, target], active[target]]
                if source >= ANCHORS:
                    clause.insert(0, -active[source])
                emit("upward_closure", clause)

    # Each active free label has a predecessor from an earlier source.
    # Inactive labels have no occurrence requirement.
    for target in range(ANCHORS, n):
        clause = [-active[target]]
        clause.extend(destinations[source, symbol, target]
                      for source in range(target)
                      for symbol in range(PAIR_SYMBOLS))
        emit("earlier_source_discovery", clause)

    # Direct disjunction from reachable_predecessor_clause. Only free
    # source rows are new; the unchanged prefix-seen adapter emitted the
    # anchor rows once. The active guard excludes every tail source.
    for source in range(ANCHORS, n):
        for symbol in range(PAIR_SYMBOLS):
            for target in range(ANCHORS + 1, n):
                clause = [-active[source], -destinations[source, symbol, target]]
                clause.extend(destinations[earlier, letter, target - 1]
                              for earlier in range(source)
                              for letter in range(PAIR_SYMBOLS))
                clause.extend(destinations[source, letter, target - 1]
                              for letter in range(symbol))
                emit("reachable_predecessor", clause)

    require(counts == expected, "Reachable clause-family accounting differs")
    require(literals == expected_literals and longest == expected_longest,
            "Reachable literal/width accounting differs")
    require(learner.ids.top == before + free,
            "Unexpected variables appeared while emitting reachable constraints")
    learner._anchored_reachable_cutoff_applied = True
    return {
        "schema": "p196-original-anchor20-symbol19-reachable-cutoff-v1",
        "states": n, "anchor_labels": ANCHORS, "pair_symbols": PAIR_SYMBOLS,
        "order": ORDER, "cutoff_interval": [ANCHORS, n],
        "cutoff_fixed_in_advance": False,
        "cutoff_membership_tag": CUTOFF_TAG,
        "cutoff_membership_key": [CUTOFF_TAG, "q"],
        "clause_families": counts, "clauses": sum(counts.values()),
        "literals": literals, "maximum_clause_length": longest,
        "new_variables": free, "new_transition_variables": 0,
        "new_prefix_seen_variables": 0, "anchor_clauses_reemitted": 0,
        "all_states_reachable_requirement": False,
        "unreachable_tail_outgoing_constraints": False,
        "unused_state_occurrence_requirement": False,
        "original_transition_and_final_constraints_replaced": False,
        "native_query_calls": 0, "solver_solve_calls": 0,
        "actual_reachable_and_joint_bridge_gates_required_before_dispatch": True,
        "original_candidate_checks_still_required": True,
        "lean_theorem_asserted_by_this_program": False,
    }
