"""Inactive source rows for the original decimal196 finite-DFA constructor.

This inactive extension consumes the unchanged reachable-cutoff block. Its
caller must bind accepted InactiveTail normalization and native witness
transport, preserve original constraints, and run original candidate checks.
Importing this module emits no clauses and starts no solver.

The learner uses d(q,a,r) and e(q,slot), with nineteen pair letters and eleven
final slots. Existing active(q) means q<K. The two accepted tail forms are
active(q) OR d(q,a,0) and active(q) OR NOT e(q,slot). K=N remains permitted.
"""
import json
import reachable_cutoff_adapter as reachable

ANCHORS = 20
PAIR_SYMBOLS = 19
FINAL_SLOTS = 11
ORDER = 'anchor20-symbol19-slot11-inactive-tail-reset-start0'


def require(value, message):
    if not value:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=True, allow_nan=False)


def expected_parent_record(n):
    """Exact metadata of the already emitted, unchanged cutoff extension."""
    families, literals, longest = reachable.expected_accounting(n)
    return {
        'schema': 'p196-original-anchor20-symbol19-reachable-cutoff-v1',
        'states': n, 'anchor_labels': ANCHORS, 'pair_symbols': PAIR_SYMBOLS,
        'order': reachable.ORDER, 'cutoff_interval': [ANCHORS, n],
        'cutoff_fixed_in_advance': False,
        'cutoff_membership_tag': reachable.CUTOFF_TAG,
        'cutoff_membership_key': [reachable.CUTOFF_TAG, 'q'],
        'clause_families': families, 'clauses': sum(families.values()),
        'literals': literals, 'maximum_clause_length': longest,
        'new_variables': n-ANCHORS, 'new_transition_variables': 0,
        'new_prefix_seen_variables': 0, 'anchor_clauses_reemitted': 0,
        'all_states_reachable_requirement': False,
        'unreachable_tail_outgoing_constraints': False,
        'unused_state_occurrence_requirement': False,
        'original_transition_and_final_constraints_replaced': False,
        'native_query_calls': 0, 'solver_solve_calls': 0,
        'actual_reachable_and_joint_bridge_gates_required_before_dispatch': True,
        'original_candidate_checks_still_required': True,
        'lean_theorem_asserted_by_this_program': False,
    }


def expected_accounting(n):
    require(type(n) is int and n >= ANCHORS, 'Invalid original DFA size')
    free = n-ANCHORS
    families = {'inactive_transition': PAIR_SYMBOLS*free,
                'inactive_final': FINAL_SLOTS*free}
    return families, 2*sum(families.values()), 2 if free else 0


def add_inactive_tail_canonicalization(learner, reachable_record):
    """Add only the two guarded tail families; allocate no native atoms."""
    n = learner.k
    expected, expected_literals, expected_longest = expected_accounting(n)
    require((reachable.ANCHORS, reachable.PAIR_SYMBOLS, reachable.CUTOFF_TAG,
             reachable.ORDER) ==
            (20, 19, 'P196AnchoredReachableCutoffV1',
             'anchor20-symbol19-reachable-prefix-first-occurrence'),
            'The accepted original reachable convention differs')
    require(getattr(learner, '_anchored_successor_order_applied', None) is True
            and getattr(learner, '_anchored_reachable_cutoff_applied', None) is True,
            'Both original ordering blocks must already be present')
    require(not getattr(learner, '_inactive_tail_constraints_applied', False),
            'Inactive-tail constraints were already emitted')
    require(type(reachable_record) is dict and
            canonical(reachable_record) == canonical(expected_parent_record(n)),
            'The exact unchanged reachable-cutoff record differs')
    before = learner.ids.top
    require(type(before) is int and before >= 0, 'Invalid existing native ID bound')
    pool = getattr(learner.ids, 'obj2id', None)
    require(isinstance(pool, dict), 'The original IDPool object map is unavailable')

    def existing(key):
        # dict.get does not trigger IDPool's lazy default allocation.
        value = pool.get(key)
        require(type(value) is int and 0 < value <= before,
                'A required original atom is missing: '+repr(key))
        return value

    active = {q: existing((reachable.CUTOFF_TAG, q)) for q in range(ANCHORS, n)}
    transitions = {(q, a): existing(('d', q, a, 0))
                   for q in range(ANCHORS, n) for a in range(PAIR_SYMBOLS)}
    finals = {(q, c): existing(('e', q, c))
              for q in range(ANCHORS, n) for c in range(FINAL_SLOTS)}
    ids = list(active.values())+list(transitions.values())+list(finals.values())
    require(len(ids) == len(set(ids)) == (1+PAIR_SYMBOLS+FINAL_SLOTS)*(n-ANCHORS),
            'Original atom keys do not have distinct native IDs')
    require(learner.ids.top == before, 'Preflight allocated a new atom')

    counts = {k: 0 for k in expected}
    before_clauses = len(learner.cnf)
    for q in range(ANCHORS, n):
        for a in range(PAIR_SYMBOLS):
            learner.clause([active[q], transitions[q, a]])
            counts['inactive_transition'] += 1
        for c in range(FINAL_SLOTS):
            learner.clause([active[q], -finals[q, c]])
            counts['inactive_final'] += 1
    require(counts == expected and len(learner.cnf)-before_clauses == sum(counts.values()),
            'Inactive-tail clause-family accounting differs')
    require(learner.ids.top == before, 'Tail emission allocated a new atom')
    learner._inactive_tail_constraints_applied = True
    return {
        'schema': 'p196-original-anchor20-symbol19-slot11-inactive-tail-v1',
        'states': n, 'anchor_labels': ANCHORS, 'pair_symbols': PAIR_SYMBOLS,
        'final_slots': FINAL_SLOTS, 'order': ORDER,
        'cutoff_interval': [ANCHORS, n], 'cutoff_fixed_in_advance': False,
        'cutoff_membership_tag': reachable.CUTOFF_TAG,
        'tail_transition_destination': 0, 'tail_final_value': False,
        'clause_families': counts, 'clauses': sum(counts.values()),
        'literals': expected_literals, 'maximum_clause_length': expected_longest,
        'new_variables': 0, 'new_transition_variables': 0, 'new_final_variables': 0,
        'new_cutoff_variables': 0, 'parent_clauses_reemitted': 0,
        'all_states_reachable_requirement': False,
        'unused_state_occurrence_requirement': False,
        'original_transition_and_final_constraints_replaced': False,
        'original_native_closure_and_safety_constraints_replaced': False,
        'native_query_calls': 0, 'solver_solve_calls': 0,
        'actual_inactive_tail_and_native_witness_gates_required_before_dispatch': True,
        'original_candidate_checks_still_required': True,
        'concrete_CNF_completeness_claimed': False,
        'lean_theorem_asserted_by_this_program': False,
    }
