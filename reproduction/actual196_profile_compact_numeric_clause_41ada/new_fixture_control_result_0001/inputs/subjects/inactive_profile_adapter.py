"""Source-only Rc/raw guards for the original decimal196 DFA constructor.

Use requires accepted ProfileWitness evidence and all original proof gates.
This source asserts no acceptance. Every original clause and candidate check
remains required. Importing this module emits no clauses or solver calls.
"""
from pathlib import Path
import hashlib
import json
import sys
import inactive_tail_adapter as tail
import incoming_profile_adapter as profile
import reachable_cutoff_adapter as reachable

ANCHORS = 20
NATIVE_STATES = 45
PROFILE_STATES = 27
MONITOR_STATES = 4
ORDER = 'anchor20-profile27-rc-both-coordinates-raw4-active-support'
REPRESENTATIVES = (0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
                   2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 24, 25, 26, 27,
                   28, 29, 30, 31, 32, 33, 34, 35, 24, 25, 26, 27,
                   28, 29, 30, 31, 32)
FOLDED_SHA = '5572975fa2e2c5e0a2f80b875f5a573c304294951ad79f28350d2d568915924a'
ROW_TABLE_SHA = 'f4f8e86f83b5dbd830b4776f8aa30a6d3738b88662aa48f621dc272c29dda990'
QUOTIENT_ROWS_SHA = '51dcfea1f013e4a60d84c58d892455e56612ab1c708feedcfe507bebca5a6ba4'

def require(value, message):
    if not value:
        raise ValueError(message)

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=True, allow_nan=False)

def expected_accounting(n):
    require(type(n) is int and n >= ANCHORS, 'Invalid original DFA size')
    free = n - ANCHORS
    families = {'rc_left': PROFILE_STATES*free*n,
                'rc_right_off_diagonal': PROFILE_STATES*free*(n-1),
                'safety_raw': MONITOR_STATES*free}
    total = sum(families.values())
    return families, 2*total, 2 if total else 0

def expected_tail_record(n):
    families, literals, longest = tail.expected_accounting(n)
    return {
        'schema': 'p196-original-anchor20-symbol19-slot11-inactive-tail-v1',
        'states': n, 'anchor_labels': 20, 'pair_symbols': 19,
        'final_slots': 11, 'order': tail.ORDER,
        'cutoff_interval': [20, n], 'cutoff_fixed_in_advance': False,
        'cutoff_membership_tag': reachable.CUTOFF_TAG,
        'tail_transition_destination': 0, 'tail_final_value': False,
        'clause_families': families, 'clauses': sum(families.values()),
        'literals': literals, 'maximum_clause_length': longest,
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

def expected_profile_record(n):
    families = {'initial': 1, 'collect_sources': 25*n*n, 'output': 248*n**3,
                'route': 310*n*n, 'input': 62*n**3, 'short': 46*n*n,
                'long': 205*n*n, 'last_output': 19*n*n}
    return {
        'states': n, 'closure_clauses': sum(families.values()),
        'clause_families': families, 'new_variables': 345*n*n + 19*n,
        'original_closure_predicate_preserved': True,
        'representation': 'shared-native-incoming-profile-source-sets-before-output',
        'transducer_sha256': FOLDED_SHA, 'canonical_rows_sha256': ROW_TABLE_SHA,
        'native_states': 45, 'native_profile_states': 27, 'transducer_arcs': 872,
        'quotient_arcs': 503, 'native_transition_triples': 314,
        'canonical_quotient_rows_sha256': QUOTIENT_ROWS_SHA,
        'source_groups': 38, 'source_singleton_aliases': 26,
        'source_collect_links': 25, 'source_set_output_applications': 248,
        'target_input_pairs': 62, 'route_singleton_aliases': 4,
        'route_collect_links': 310, 'long_finish_targets': 19,
        'partial': False, 'bfs_symmetry': False,
        'existing_transition_clauses_skipped': 0, 'transition_clauses_emitted': 0,
        'safety_clauses_emitted': 0, 'solver_calls': 0,
        'independent_candidate_checks_required': True,
        'lean_equivalence_required_before_dispatch': True,
        'lean_theorem_asserted_by_this_program': False,
    }

def expected_safety_record(n):
    return {'clauses': 75*n*n + 12*n + 1, 'variables': 4*n,
            'raw_relation_states': 4*n, 'pair_states': n,
            'original_check': 'Agent104.DFASafety.checkSafetyRows'}

def add_inactive_profile_guards(learner, vendor_dir, reachable_record,
                                tail_record, profile_record, safety_record):
    """Reuse Rc/raw IDs; diagonal duplicate guards are emitted once.

    Rc(a,b,states[rep(i)]) receives active(a) OR NOT Rc and active(b)
    OR NOT Rc whenever the coordinate can lie outside the reachable prefix.
    When a=b these are the same clause. Each raw(a,m) receives its a guard.
    No SuGroup/SuZ/SuY/FcFinal atom is allocated or constrained here.
    """
    n = learner.k
    expected, literals, longest = expected_accounting(n)
    require((tail.ANCHORS, tail.PAIR_SYMBOLS, tail.FINAL_SLOTS, tail.ORDER,
             reachable.CUTOFF_TAG, reachable.ORDER) ==
            (20, 19, 11, 'anchor20-symbol19-slot11-inactive-tail-reset-start0',
             'P196AnchoredReachableCutoffV1',
             'anchor20-symbol19-reachable-prefix-first-occurrence'),
            'Existing tail or reachable convention differs')
    require((profile.REPRESENTATIVES, profile.FOLDED_SHA, profile.ROW_TABLE_SHA,
             profile.QUOTIENT_ROWS_SHA) ==
            (REPRESENTATIVES, FOLDED_SHA, ROW_TABLE_SHA, QUOTIENT_ROWS_SHA),
            'Accepted incoming-profile conventions differ')
    for name in ('_anchored_successor_order_applied', '_anchored_reachable_cutoff_applied',
                 '_inactive_tail_constraints_applied', '_direct_closure_applied'):
        require(getattr(learner, name, None) is True,
                'A required original encoding block is absent: '+name)
    require(not getattr(learner, '_inactive_profile_constraints_applied', False),
            'Inactive-profile guards were already emitted')
    for record, wanted, label in (
        (reachable_record, tail.expected_parent_record(n), 'reachable'),
        (tail_record, expected_tail_record(n), 'tail'),
        (profile_record, expected_profile_record(n), 'profile'),
        (safety_record, expected_safety_record(n), 'safety')):
        require(type(record) is dict and canonical(record) == canonical(wanted),
                'The unchanged original '+label+' record differs')

    path = Path(vendor_dir).resolve() / 'folded.py'
    require(hashlib.sha256(path.read_bytes()).hexdigest() == FOLDED_SHA,
            'Pinned native transducer changed')
    folded = sys.modules.get('folded')
    require(folded is not None and Path(folded.__file__).resolve() == path,
            'A different native transducer is loaded')
    states = [s for s in folded.states(10) if s != folded.INVALID]
    require(len(states) == len(set(states)) == NATIVE_STATES and
            states[0] == folded.INIT, 'Original native state indexing differs')
    reps = tuple(i for i in range(NATIVE_STATES) if REPRESENTATIVES[i] == i)
    require(len(reps) == PROFILE_STATES and set(reps) == set(REPRESENTATIVES),
            'Incoming-profile representatives are not the accepted retraction')
    before = learner.ids.top
    require(type(before) is int and before >= 0, 'Invalid existing native ID bound')
    pool = getattr(learner.ids, 'obj2id', None)
    require(isinstance(pool, dict), 'The original IDPool object map is absent')
    def existing(key):
        value = pool.get(key)
        require(type(value) is int and 0 < value <= before,
                'A required existing atom is missing: '+repr(key))
        return value
    active = {q: existing((reachable.CUTOFF_TAG, q)) for q in range(ANCHORS, n)}
    rc = {(a,b,i): existing(('Rc', a, b, states[i]))
          for a in range(n) for b in range(n) if a >= ANCHORS or b >= ANCHORS
          for i in reps}
    raw = {(a,m): existing(('canonical_safety_raw', a, m))
           for a in range(ANCHORS, n) for m in range(MONITOR_STATES)}
    ids = list(active.values()) + list(rc.values()) + list(raw.values())
    expected_atoms = (n-ANCHORS) + PROFILE_STATES*(n*n-ANCHORS*ANCHORS) + MONITOR_STATES*(n-ANCHORS)
    require(len(ids) == len(set(ids)) == expected_atoms,
            'Required original keys do not have distinct native IDs')
    require(learner.ids.top == before, 'Preflight allocated a new atom')

    counts = {k:0 for k in expected}
    before_clauses = len(learner.cnf)
    for a in range(n):
        for b in range(n):
            for i in reps:
                if a >= ANCHORS:
                    learner.clause([active[a], -rc[a,b,i]])
                    counts['rc_left'] += 1
                if b >= ANCHORS and b != a:
                    learner.clause([active[b], -rc[a,b,i]])
                    counts['rc_right_off_diagonal'] += 1
    for a in range(ANCHORS, n):
        for m in range(MONITOR_STATES):
            learner.clause([active[a], -raw[a,m]])
            counts['safety_raw'] += 1
    require(counts == expected and len(learner.cnf)-before_clauses == sum(expected.values()),
            'Inactive-profile clause-family accounting differs')
    require(learner.ids.top == before, 'Guard emission allocated a new atom')
    learner._inactive_profile_constraints_applied = True
    return {
        'schema': 'p196-original-anchor20-profile27-inactive-rc-raw-v1',
        'states': n, 'anchor_labels': 20, 'native_states': 45,
        'native_profile_states': 27, 'monitor_states': 4, 'order': ORDER,
        'cutoff_interval': [20,n], 'cutoff_fixed_in_advance': False,
        'cutoff_membership_tag': reachable.CUTOFF_TAG,
        'guard_form': 'active(coordinate) OR NOT existing_witness',
        'rc_coordinates': ['a','b'], 'raw_coordinates': ['a'],
        'diagonal_duplicate_clauses_omitted': PROFILE_STATES*(n-ANCHORS),
        'clause_families': counts, 'clauses': sum(counts.values()),
        'literals': literals, 'maximum_clause_length': longest,
        'new_variables': 0, 'new_transition_variables': 0, 'new_cutoff_variables': 0,
        'new_collector_variables': 0, 'parent_clauses_reemitted': 0,
        'all_states_reachable_requirement': False,
        'original_closure_safety_seed_constraints_replaced': False,
        'collector_zero_propagation_claimed': False,
        'original_candidate_checks_still_required': True,
        'actual_profile_witness_gate_required_before_dispatch': True,
        'concrete_CNF_completeness_claimed': False,
        'lean_theorem_asserted_by_this_program': False,
        'native_query_calls': 0, 'solver_solve_calls': 0,
    }
