"""Prospective one-unit consequence of the original-invariant cutoff bound.

Dispatch requires independently accepted ReachableCutoffLowerBound evidence
and every inherited constructor gate. This module reads existing IDs only.
It does not run a solver, establish a proof, or claim full CNF equivalence.
"""
import inactive_tail_adapter as tail
import reachable_cutoff_adapter as reachable

MINIMUM_REACHABLE = 21
FIRST_FREE_STATE = 20
ORDER = 'existing-reachable-prefix-first-free-state20-unit'


def require(ok, message):
    if not ok:
        raise ValueError(message)


def add_cutoff21_lower_bound(learner, reachable_record):
    """Append the existing active[20] atom without fixing any later state."""
    n = learner.k
    require(type(n) is int and n >= MINIMUM_REACHABLE,
            'The original-invariant reachable lower bound requires at least21 states')
    require((reachable.ANCHORS, reachable.PAIR_SYMBOLS, reachable.CUTOFF_TAG) ==
            (20, 19, 'P196AnchoredReachableCutoffV1'),
            'The accepted reachable-cutoff convention differs')
    for name in ('_anchored_reachable_cutoff_applied',
                 '_reverse_profile_collectors_applied'):
        require(getattr(learner, name, None) is True,
                'A required inherited block is absent: '+name)
    require(getattr(learner, '_cutoff21_lower_bound_applied', False) is False,
            'The reachable lower-bound unit was already emitted')
    require(type(reachable_record) is dict and
            reachable.canonical(reachable_record) ==
            reachable.canonical(tail.expected_parent_record(n)),
            'The exact inherited reachable-cutoff record differs')

    top = learner.ids.top
    pool = getattr(learner.ids, 'obj2id', None)
    require(type(top) is int and top > 0 and isinstance(pool, dict),
            'The original native ID map is absent')
    used, active = set(), {}
    for key, value in pool.items():
        require(type(value) is int and 0 < value <= top and value not in used,
                'Existing IDs must be distinct positive bounded integers')
        used.add(value)
        if type(key) is tuple and key and key[0] == reachable.CUTOFF_TAG:
            require(len(key) == 2 and type(key[0]) is str and
                    type(key[1]) is int and FIRST_FREE_STATE <= key[1] < n,
                    'Malformed reachable-cutoff key')
            active[key[1]] = value
    require(set(active) == set(range(FIRST_FREE_STATE, n)),
            'The complete existing cutoff namespace is required')
    require(learner.ids.top == top, 'Preflight changed the native ID bound')

    count = len(learner.cnf)
    unit = active[FIRST_FREE_STATE]
    learner.clause([unit])
    require(len(learner.cnf) == count + 1 and learner.cnf[-1] == [unit],
            'Exactly the required positive unit must be appended')
    require(learner.ids.top == top, 'The cutoff bound allocated a variable')
    learner._cutoff21_lower_bound_applied = True
    return {
        'schema': 'p196-original-reachable-cutoff21-unit-v1',
        'states': n, 'order': ORDER, 'minimum_reachable_states': 21,
        'inherited_cutoff_interval': [20, n], 'effective_cutoff_interval': [21, n],
        'cutoff_membership_tag': reachable.CUTOFF_TAG, 'forced_state': 20,
        'clause_families': {'first_free_active': 1},
        'clauses': 1, 'literals': 1, 'maximum_clause_length': 1,
        'new_variables': 0, 'new_cutoff_variables': 0,
        'parent_clauses_reemitted': 0, 'cutoff_fixed_in_advance': False,
        'all_states_reachable_requirement': False,
        'same_canonical_reverse_witness_required': True,
        'actual_cutoff_lower_bound_1_8_gate_required_before_dispatch': True,
        'all_inherited_gates_and_candidate_checks_required': True,
        'original_constraints_replaced': False,
        'concrete_CNF_completeness_claimed': False,
        'lean_theorem_asserted_by_this_program': False,
        'solver_calls': 0, 'native_query_calls': 0,
    }
