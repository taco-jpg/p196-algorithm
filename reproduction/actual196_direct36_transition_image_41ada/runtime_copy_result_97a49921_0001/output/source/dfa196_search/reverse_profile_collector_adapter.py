"""Prospective reverse collectors for the original decimal196 DFA encoding.

Only the missing direction of already allocated source and route collectors
is added. Dispatch requires separately accepted Lean clause correspondence.
No solver, candidate, or complete numeric-CNF theorem is claimed here.
"""
from pathlib import Path
import hashlib
import json
import sys
import inactive_profile_adapter as narrow
import inactive_collector_adapter as collectors

TABLE_SHA = '5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86'
ORDER = 'source-set-major-a-b-then-target-input-major-a-b-output-order'
require = narrow.require
canonical = narrow.canonical


def expected_accounting(n):
    require(type(n) is int and n >= 20, 'Invalid original DFA size')
    return ({'source_reverse':12*n*n, 'route_reverse':58*n*n},
            {'source_reverse':37*n*n, 'route_reverse':368*n*n})


def exact_native_state(value):
    return type(value) is tuple and (
        (len(value)==1 and type(value[0]) is str and value[0]=='INIT') or
        (len(value)==4 and all(type(component) is int for component in value)))


def exact_sources(value):
    return type(value) is tuple and all(type(component) is int for component in value)


def expected_collector_record(n):
    families, literals, longest = collectors.expected_accounting(n)
    return {
        'schema':'p196-original-inactive-profile-collector-support-v1',
        'states':n, 'anchor_labels':20, 'order':collectors.ORDER,
        'cutoff_interval':[20,n], 'cutoff_fixed_in_advance':False,
        'guard_form':'active(coordinate) OR NOT existing_collector',
        'allocated_inventory':{'SuGroup':12*n*n, 'SuZ':248*n*n,
                               'SuY':58*n*n, 'FcFinal':19*n},
        'clause_families':families, 'clauses':sum(families.values()),
        'literals':literals, 'maximum_clause_length':longest,
        'new_variables':0, 'parent_clauses_reemitted':0,
        'singleton_keys_allocated':0, 'source_singleton_aliases_retained':26,
        'route_singleton_aliases_retained':4,
        'diagonal_duplicates_omitted':318*(n-20),
        'original_constraints_replaced':False,
        'all_states_reachable_requirement':False,
        'automatic_collector_zero_propagation_claimed':False,
        'simultaneous_supported_witness_required':True,
        'same_profile_witness_1_9_gate_required_before_dispatch':True,
        'original_candidate_checks_still_required':True,
        'concrete_CNF_completeness_claimed':False,
        'lean_theorem_asserted_by_this_program':False,
        'solver_calls':0, 'native_query_calls':0,
    }


def retained_collectors(table_path):
    """Read retained quotient literals without recensus of folded steps."""
    path = Path(table_path)
    require(path.is_file() and not path.is_symlink() and
            0 < path.stat().st_size <= 1024*1024, 'Missing retained quotient table')
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == TABLE_SHA,
            'Exact retained quotient-table bytes differ')
    table = json.loads(raw)
    require(table['schema'] == 'p196-incoming-profile-quotient-table-v1' and
            tuple(table['representative_map']) == narrow.REPRESENTATIVES and
            table['canonical_quotient_rows_sha256'] == narrow.QUOTIENT_ROWS_SHA,
            'Accepted incoming-profile conventions differ')
    reps = tuple(table['representatives'])
    groups = sorted(tuple(sources) for sources in table['source_groups'])
    applications = sorted((tuple(sources),out) for sources,out in table['applications'])
    routes = {}
    for target_input, application in table['routes']:
        target, letter = target_input
        sources, out = application
        routes.setdefault((target,letter),[]).append((tuple(sources),out))
    for key in routes:
        routes[key].sort(key=lambda app:app[1])
    require(len(reps) == len(set(reps)) == 27 and
            set(reps) == set(narrow.REPRESENTATIVES) and
            len(groups) == len(set(groups)) == 38 and
            len(applications) == len(set(applications)) == 248 and len(routes) == 62,
            'Retained collector indexing differs')
    require(all(len(apps) == len(set(apps)) == len({out for _,out in apps})
                for apps in routes.values()), 'Duplicate retained route application')
    require(all(len(sources) >= 1 and len(sources) == len(set(sources)) and
                all(type(i) is int and i in reps for i in sources) for sources in groups),
            'Malformed retained source set')
    require(all(sources in groups and type(out) is int and 0 <= out < 19
                for sources,out in applications), 'Malformed retained output application')
    require(all(type(target) is int and target in reps and type(letter) is int and
                0 <= letter < 19 and all(app in applications for app in apps)
                for (target,letter),apps in routes.items()), 'Malformed retained route')
    multi_groups = tuple(sources for sources in groups if len(sources) > 1)
    multi_routes = tuple((key,tuple(routes[key])) for key in sorted(routes)
                         if len(routes[key]) > 1)
    require((len(multi_groups),sum(map(len,multi_groups)),len(multi_routes),
             sum(len(apps) for _,apps in multi_routes)) == (12,25,58,310),
            'Retained reverse-collector clause shape differs')
    return reps, groups, applications, routes, multi_groups, multi_routes


def add_reverse_profile_collectors(learner, vendor_dir, table_path,
                                   profile_record, collector_record):
    """Append G -> OR Rc and Y -> OR Z using existing atoms only.

    Singleton collectors already alias Rc or SuZ atoms. Their reverse clauses
    are identities and are omitted. Full preflight precedes every append.
    """
    n = learner.k
    expected, expected_literals = expected_accounting(n)
    for flag in ('_direct_closure_applied','_inactive_profile_constraints_applied',
                 '_inactive_collector_constraints_applied'):
        require(getattr(learner,flag,None) is True,
                'A required original profile block is absent: '+flag)
    require(not getattr(learner,'_reverse_profile_collectors_applied',False),
            'Reverse profile collectors were already emitted')
    require(type(profile_record) is dict and
            canonical(profile_record) == canonical(narrow.expected_profile_record(n)),
            'The unchanged full incoming-profile record differs')
    require(type(collector_record) is dict and
            canonical(collector_record) == canonical(expected_collector_record(n)),
            'The exact simultaneous collector-support record differs')
    path = Path(vendor_dir).resolve() / 'folded.py'
    require(hashlib.sha256(path.read_bytes()).hexdigest() == narrow.FOLDED_SHA,
            'The pinned native transducer differs')
    folded = sys.modules.get('folded')
    require(folded is not None and Path(folded.__file__).resolve() == path,
            'A different native transducer is loaded')
    states = [s for s in folded.states(10) if s != folded.INVALID]
    require(len(states) == len(set(states)) == 45 and states[0] == folded.INIT,
            'Original native state indexing differs')
    reps, groups, applications, routes, multi_groups, multi_routes = retained_collectors(table_path)
    rep_states = {states[i] for i in reps}
    group_set = set(multi_groups)
    application_set = set(applications)
    route_set = {(states[target],letter) for (target,letter),_ in multi_routes}
    inventory = {'Rc':0, 'SuGroup':0, 'SuZ':0, 'SuY':0}
    before = learner.ids.top
    pool = getattr(learner.ids,'obj2id',None)
    require(type(before) is int and before >= 0 and isinstance(pool,dict),
            'The original native IDPool map is absent')
    seen_ids = set()
    for key, value in pool.items():
        require(type(value) is int and 0 < value <= before and value not in seen_ids,
                'Existing native IDs are not distinct positive bounded integers')
        seen_ids.add(value)
        if type(key) is not tuple or not key or key[0] not in inventory:
            continue
        tag = key[0]
        require(type(tag) is str and len(key) == (4 if tag in ('Rc','SuGroup') else 5) and
                type(key[1]) is int and 0 <= key[1] < n and
                type(key[2]) is int and 0 <= key[2] < n,
                'Malformed original collector coordinate')
        if tag == 'Rc':
            require(exact_native_state(key[3]) and key[3] in rep_states,
                    'Malformed or nonrepresentative Rc key')
        elif tag == 'SuGroup':
            require(exact_sources(key[3]) and key[3] in group_set,
                    'Malformed, unexpected or singleton source-group key')
        elif tag == 'SuZ':
            require(exact_sources(key[3]) and type(key[4]) is int and
                    (key[3],key[4]) in application_set,
                    'Unexpected source-output application key')
        else:
            require(exact_native_state(key[3]) and type(key[4]) is int and
                    (key[3],key[4]) in route_set,
                    'Unexpected or singleton route key')
        inventory[tag] += 1
    require(inventory == {'Rc':27*n*n, 'SuGroup':12*n*n,
                          'SuZ':248*n*n, 'SuY':58*n*n},
            'The complete existing profile-collector inventory differs')
    require(learner.ids.top == before, 'Preflight allocated a native variable')
    # Valid keys form the finite cartesian domains above. Their distinctness
    # and full cardinalities ensure that every required lookup exists.
    def atom(key):
        return pool[key]
    counts = {family:0 for family in expected}
    literals = {family:0 for family in expected}
    longest = 0
    before_clauses = len(learner.cnf)
    def emit(family, clause):
        nonlocal longest
        learner.clause(clause)
        counts[family] += 1
        literals[family] += len(clause)
        longest = max(longest,len(clause))
    for sources in multi_groups:
        for a in range(n):
            for b in range(n):
                emit('source_reverse',[-atom(('SuGroup',a,b,sources))] +
                     [atom(('Rc',a,b,states[i])) for i in sources])
    for (target,letter),incoming in multi_routes:
        for a in range(n):
            for b in range(n):
                emit('route_reverse',[-atom(('SuY',a,b,states[target],letter))] +
                     [atom(('SuZ',a,b,sources,out)) for sources,out in incoming])
    require(counts == expected and literals == expected_literals and
            len(learner.cnf)-before_clauses == sum(expected.values()),
            'Reverse-collector emission accounting differs')
    require(learner.ids.top == before, 'Reverse collectors allocated a native variable')
    learner._reverse_profile_collectors_applied = True
    return {
        'schema':'p196-original-canonical-reverse-profile-collectors-v1',
        'states':n, 'order':ORDER, 'retained_quotient_table_sha256':TABLE_SHA,
        'clause_families':counts, 'literal_families':literals,
        'clauses':sum(counts.values()), 'literals':sum(literals.values()),
        'maximum_clause_length':longest, 'new_variables':0,
        'existing_profile_inventory':inventory,
        'source_singleton_aliases_retained':26, 'route_singleton_aliases_retained':4,
        'singleton_keys_allocated':0, 'singleton_tautologies_emitted':0,
        'existing_forward_collector_clauses_retained':True,
        'parent_clauses_reemitted':0, 'original_constraints_replaced':False,
        'simultaneous_canonical_supported_witness_required':True,
        'new_lean_clause_correspondence_gate_required_before_dispatch':True,
        'same_profile_witness_1_9_gate_required_before_dispatch':True,
        'all_states_reachable_requirement':False,
        'original_candidate_checks_still_required':True,
        'concrete_CNF_completeness_claimed':False,
        'lean_theorem_asserted_by_this_program':False,
        'solver_calls':0, 'native_query_calls':0,
    }
