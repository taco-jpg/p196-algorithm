"""Pending collector extension using simultaneous ProfileWitness support.

The same accepted ProfileWitness1/9 gate is required. No source-only acceptance,
solver result, or performance improvement is claimed. Existing singleton aliases
remain Rc/SuZ atoms. Original closure, safety, seed and candidate checks remain.
"""
from pathlib import Path
import hashlib
import sys
import inactive_profile_adapter as narrow

SPECS = {'SuGroup': (4, (1, 2), 12), 'SuZ': (5, (1, 2), 248),
         'SuY': (5, (1, 2), 58), 'FcFinal': (4, (1,), 19)}
ORDER = 'existing-pool-collector-support-left-before-right-diagonal-once'
require = narrow.require
canonical = narrow.canonical

def expected_accounting(n):
    require(type(n) is int and n >= 20, 'Invalid original DFA size')
    f = n-20
    families = {tag: count*f*(2*n-1 if len(coords) == 2 else 1)
                for tag, (_, coords, count) in SPECS.items()}
    total = sum(families.values())
    return families, 2*total, 2 if total else 0

def expected_narrow_record(n):
    families, literals, longest = narrow.expected_accounting(n)
    return {
        'schema': 'p196-original-anchor20-profile27-inactive-rc-raw-v1',
        'states': n, 'anchor_labels': 20, 'native_states': 45,
        'native_profile_states': 27, 'monitor_states': 4, 'order': narrow.ORDER,
        'cutoff_interval': [20,n], 'cutoff_fixed_in_advance': False,
        'cutoff_membership_tag': narrow.reachable.CUTOFF_TAG,
        'guard_form': 'active(coordinate) OR NOT existing_witness',
        'rc_coordinates': ['a','b'], 'raw_coordinates': ['a'],
        'diagonal_duplicate_clauses_omitted': 27*(n-20),
        'clause_families': families, 'clauses': sum(families.values()),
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

def add_inactive_collector_guards(learner, vendor_dir, narrow_record):
    """Guard allocated collectors; omitted singleton keys retain their aliases."""
    n = learner.k
    expected, literals, longest = expected_accounting(n)
    require(getattr(learner, '_inactive_profile_constraints_applied', None) is True,
            'The reviewed Rc/raw extension must already be present')
    require(not getattr(learner, '_inactive_collector_constraints_applied', False),
            'Collector guards were already emitted')
    require(type(narrow_record) is dict and
            canonical(narrow_record) == canonical(expected_narrow_record(n)),
            'Exact original Rc/raw predecessor record differs')
    path = Path(vendor_dir).resolve() / 'folded.py'
    require(hashlib.sha256(path.read_bytes()).hexdigest() == narrow.FOLDED_SHA,
            'The pinned native transducer differs')
    folded = sys.modules.get('folded')
    require(folded is not None and Path(folded.__file__).resolve() == path,
            'A different native transducer is loaded')
    states = [s for s in folded.states(10) if s != folded.INVALID]
    require(len(states) == len(set(states)) == 45 and states[0] == folded.INIT,
            'Native state indexing differs')
    rep_indices = set(narrow.REPRESENTATIVES)
    rep_states = {states[i] for i in rep_indices}
    require(len(rep_indices) == len(rep_states) == 27,
            'Fixed incoming-profile representative set differs')
    before = learner.ids.top
    require(type(before) is int and before >= 0, 'Invalid existing ID bound')
    pool = getattr(learner.ids, 'obj2id', None)
    require(isinstance(pool, dict), 'The existing original IDPool map is absent')
    active = {}
    for q in range(20,n):
        value = pool.get((narrow.reachable.CUTOFF_TAG,q))
        require(type(value) is int and 0 < value <= before, 'Missing cutoff atom')
        active[q] = value

    # Reading obj2id never invokes IDPool.id or allocates an alias key.
    inventory = {tag:0 for tag in SPECS}
    guarded = []
    all_ids = set()
    for key, value in pool.items():
        require(type(value) is int and 0 < value <= before and value not in all_ids,
                'Existing keys do not have distinct bounded native IDs')
        all_ids.add(value)
        if type(key) is not tuple or not key or key[0] not in SPECS:
            continue
        tag = key[0]
        arity, coordinates, count = SPECS[tag]
        require(len(key) == arity and
                all(type(key[j]) is int and 0 <= key[j] < n for j in coordinates),
                'Malformed original collector DFA coordinate')
        if tag in ('SuGroup','SuZ'):
            sources = key[3]
            require(type(sources) is tuple and
                    len(sources) >= (2 if tag == 'SuGroup' else 1) and
                    all(type(i) is int and i in rep_indices for i in sources) and
                    len(sources) == len(set(sources)),
                    'Malformed canonical source-set collector key')
        if tag == 'SuZ':
            require(type(key[4]) is int and 0 <= key[4] < 19,
                    'Malformed source-output letter')
        elif tag == 'SuY':
            require(key[3] in rep_states and type(key[4]) is int and 0 <= key[4] < 19,
                    'Malformed original route target/input key')
        elif tag == 'FcFinal':
            require(type(key[2]) is int and 0 <= key[2] < 19 and
                    type(key[3]) is int and 0 <= key[3] < 11,
                    'Malformed original final collector key')
        inventory[tag] += 1
        qs = tuple(dict.fromkeys(key[j] for j in coordinates if key[j] >= 20))
        if qs:
            guarded.append((tag, value, qs))
    require(inventory == {tag:count*n**len(coordinates)
                         for tag, (_, coordinates, count) in SPECS.items()},
            'Exact allocated collector-family inventory differs')
    planned = {tag:0 for tag in SPECS}
    for tag, value, qs in guarded:
        planned[tag] += len(qs)
    require(planned == expected and learner.ids.top == before,
            'Collector guard coverage or preflight allocation differs')

    before_clauses = len(learner.cnf)
    counts = {tag:0 for tag in SPECS}
    for tag, value, qs in guarded:
        for q in qs:
            learner.clause([active[q], -value])
            counts[tag] += 1
    require(counts == expected and len(learner.cnf)-before_clauses == sum(expected.values()),
            'Collector guard emission accounting differs')
    require(learner.ids.top == before, 'Collector emission allocated a new atom')
    learner._inactive_collector_constraints_applied = True
    return {
        'schema': 'p196-original-inactive-profile-collector-support-v1',
        'states': n, 'anchor_labels': 20, 'order': ORDER,
        'cutoff_interval': [20,n], 'cutoff_fixed_in_advance': False,
        'guard_form': 'active(coordinate) OR NOT existing_collector',
        'allocated_inventory': inventory, 'clause_families': counts,
        'clauses': sum(counts.values()), 'literals': literals,
        'maximum_clause_length': longest, 'new_variables': 0,
        'parent_clauses_reemitted': 0, 'singleton_keys_allocated': 0,
        'source_singleton_aliases_retained': 26, 'route_singleton_aliases_retained': 4,
        'diagonal_duplicates_omitted': 318*(n-20),
        'original_constraints_replaced': False,
        'all_states_reachable_requirement': False,
        'automatic_collector_zero_propagation_claimed': False,
        'simultaneous_supported_witness_required': True,
        'same_profile_witness_1_9_gate_required_before_dispatch': True,
        'original_candidate_checks_still_required': True,
        'concrete_CNF_completeness_claimed': False,
        'lean_theorem_asserted_by_this_program': False,
        'solver_calls': 0, 'native_query_calls': 0,
    }
