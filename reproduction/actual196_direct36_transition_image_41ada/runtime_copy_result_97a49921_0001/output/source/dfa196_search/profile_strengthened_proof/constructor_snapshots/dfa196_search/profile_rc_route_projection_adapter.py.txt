"""Source-only Rc-to-existing-route projection for the original decimal196 DFA.

The same-DFA least-witness and route-projection Lean gates are required before
dispatch. This consequence drops the transition equality from the full route
predecessor; it does not replace that conjunction or claim cycle elimination.
No solver, old native census, ID allocation, or proof check is performed here.
"""
import hashlib
import json
from pathlib import Path
import sys

import incoming_profile_adapter as profile
import inactive_profile_adapter as narrow

ORDER = 'noninitial-target-current-input-output-then-input-letter-predecessor'
TABLE_SHA = '5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86'
PROJECTION_SOURCE_SHA = 'ccbc4df255d6150e4945d377ed7b5de0267ab6be5f437610a2c9dc72fb5c280b'
SAVED_COUNTS_SHA = '657a1ffc5dccec09f3b4a93ea7854353793511cdff24c92393883db19e050660'
PROFILE_SHA = '0407e5e0a8458385f7749b93b2d844f3f5a4b48c04dc663af56c40eb021c85c0'
NARROW_SHA = 'b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a'
FOLDED_SHA = '5572975fa2e2c5e0a2f80b875f5a573c304294951ad79f28350d2d568915924a'
ROWS_SHA = 'f4f8e86f83b5dbd830b4776f8aa30a6d3738b88662aa48f621dc272c29dda990'
QUOTIENT_ROWS_SHA = '51dcfea1f013e4a60d84c58d892455e56612ab1c708feedcfe507bebca5a6ba4'
LEAST_WITNESS_SOURCE_SHA = '91f37554364dc0207065cc1c323a62a199db8295fe5211718248b19f06d4da01'
REPRESENTATIVES = (
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13,
    2, 3, 4, 5, 6, 7, 8, 9, 10, 23, 24, 25, 26, 27, 28, 29,
    30, 31, 32, 33, 34, 35, 24, 25, 26, 27, 28, 29, 30, 31, 32,
)


def require(value, message):
    if not value:
        raise ValueError(message)

def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(',', ':'),
                      ensure_ascii=True, allow_nan=False)

def expected_accounting(n):
    require(type(n) is int and n >= 20,
            'Expected the original anchored decimal196 state count')
    return {'clauses': 26*n*n, 'variables': 0,
            'literal_occurrences': 62*n*n*n + 26*n*n,
            'max_clause_length': 1 + 10*n}


def native_index(state):
    """Invert the pinned states(10) list without running its state/row census."""
    require(type(state) is tuple, 'A native Rc state must be a tuple')
    if len(state) == 1:
        require(type(state[0]) is str and state[0] == 'INIT',
                'Unexpected singleton native Rc state')
        return 0
    require(len(state) == 4 and all(type(x) is int for x in state),
            'Malformed original native Rc state')
    phase, carry, end, digit = state
    require(phase in (0, 1) and carry in (0, 1) and end in (0, 1),
            'Invalid original native Rc state flags')
    if phase == 0:
        require(digit == 0, 'Invalid phase-zero native Rc state')
        return 1 + 11*(2*carry + end)
    require(0 <= digit < 10, 'Invalid original native Rc digit')
    return 2 + 11*(2*carry + end) + digit


def retained_projection_domains(table_path):
    """Read the pinned literal table without calling native states or rows."""
    path = Path(table_path)
    require(path.is_file() and not path.is_symlink() and
            0 < path.stat().st_size <= 1024*1024,
            'Missing retained quotient table')
    raw = path.read_bytes()
    require(hashlib.sha256(raw).hexdigest() == TABLE_SHA,
            'Exact retained quotient-table bytes differ')
    table = json.loads(raw)
    require(table['schema'] == 'p196-incoming-profile-quotient-table-v1' and
            tuple(table['representative_map']) == REPRESENTATIVES and
            table['canonical_quotient_rows_sha256'] == QUOTIENT_ROWS_SHA,
            'Accepted incoming-profile conventions differ')
    reps = tuple(table['representatives'])
    groups = tuple(tuple(xs) for xs in table['source_groups'])
    applications = tuple((tuple(xs), out) for xs, out in table['applications'])
    pairs = tuple(tuple(pair) for pair in table['target_inputs'])
    require(len(reps) == 27 and reps == tuple(sorted(set(REPRESENTATIVES))) and
            len(groups) == len(set(groups)) == 38 and
            len(applications) == len(set(applications)) == 248 and
            len(pairs) == len(set(pairs)) == 62,
            'The retained finite collector domains differ')
    require(all(xs and len(xs) == len(set(xs)) and
                all(type(i) is int and i in reps for i in xs) for xs in groups),
            'Malformed exact ordered source tuple')
    require(all(xs in groups and type(out) is int and 0 <= out < 19
                for xs, out in applications),
            'Malformed source-output application')
    require(all(len(pair) == 2 and type(pair[0]) is int and pair[0] in reps and
                type(pair[1]) is int and 0 <= pair[1] < 19 for pair in pairs),
            'Malformed target/input pair')
    routes = {}
    for pair, application in table['routes']:
        target, letter = pair
        xs, out = application
        require(type(target) is int and type(letter) is int and type(out) is int and
                (target, letter) in pairs and (tuple(xs), out) in applications,
                'A retained route differs from its finite domain')
        routes.setdefault((target, letter), []).append((tuple(xs), out))
    require(set(routes) == set(pairs) and len(table['routes']) == 314 and
            all(apps and len(apps) == len(set(apps)) and
                len({out for _, out in apps}) == len(apps)
                for apps in routes.values()),
            'The exact route/application projection differs')
    aliases = {pair: apps[0] for pair, apps in routes.items() if len(apps) == 1}
    require(aliases == {(1, 9): ((0, 1), 18), (12, 9): ((12,), 9),
                        (23, 9): ((23,), 9), (34, 9): ((34,), 0)},
            'The four original singleton Y-to-Z aliases differ')
    letters = {target: tuple(sorted(letter for t, letter in pairs if t == target))
               for target in reps}
    require(not letters[0] and all(letters[t] for t in reps if t != 0) and
            sum(len(xs) == 1 for xs in letters.values()) == 22 and
            sum(len(xs) == 10 for xs in letters.values()) == 4 and
            sum(len(xs) > 1 for xs in groups) == 12 and
            sum(len(apps) > 1 for apps in routes.values()) == 58,
            'The retained target and alias accounting differs')
    return reps, groups, applications, routes, letters


def add_profile_rc_route_projection(learner, vendor_dir, table_path, *,
                                    closure_record):
    """Append only noninitial Rc -> OR existing Y consequences.

    The exact full closure_record is keyword-only. Every preflight check and
    required ID lookup precedes the first append. Post-emission accounting is
    checked separately; a postcondition failure does not roll back the prefix.
    The started marker remains true after any emission-stage error and refuses
    another invocation on the same learner, including after a partial append.
    INIT and the original transition/closure rows are retained. The full
    predecessor conjunction remains in the theorem and is not encoded here.
    """
    n = learner.k
    accounting = expected_accounting(n)
    require(type(getattr(learner, 'seed', None)) is int and learner.seed == 196,
            'Expected the original decimal196 seed')
    for flag in ('_direct_closure_applied', '_inactive_profile_constraints_applied',
                 '_inactive_collector_constraints_applied',
                 '_reverse_profile_collectors_applied'):
        require(getattr(learner, flag, None) is True,
                'A required original profile block is absent: ' + flag)
    require(getattr(learner, '_profile_rc_route_projection_applied', False) is False,
            'The route projection was already emitted or its flag is malformed')
    require(getattr(learner, '_profile_rc_route_projection_started', False) is False,
            'The route projection already started or its start flag is malformed')
    for module, expected in ((profile, PROFILE_SHA), (narrow, NARROW_SHA)):
        require(hashlib.sha256(Path(module.__file__).read_bytes()).hexdigest() == expected,
                'A pinned original profile source differs')
    require(narrow.profile is profile and type(profile.REPRESENTATIVES) is tuple and
            all(type(i) is int for i in profile.REPRESENTATIVES) and
            profile.REPRESENTATIVES == REPRESENTATIVES and
            (profile.FOLDED_SHA, profile.ROW_TABLE_SHA, profile.QUOTIENT_ROWS_SHA) ==
            (FOLDED_SHA, ROWS_SHA, QUOTIENT_ROWS_SHA),
            'The exact accepted native profile aliases differ')
    require(tuple(i for i, r in enumerate(REPRESENTATIVES) if r == 0) == (0,),
            'INIT must be its own unique profile representative')
    require(type(closure_record) is dict and
            canonical(closure_record) == canonical(narrow.expected_profile_record(n)),
            'The unchanged full incoming-profile record differs')
    path = Path(vendor_dir).resolve() / 'folded.py'
    require(hashlib.sha256(path.read_bytes()).hexdigest() == FOLDED_SHA,
            'The pinned original transducer source differs')
    folded = sys.modules.get('folded')
    require(folded is not None and Path(folded.__file__).resolve() == path and
            type(folded.INIT) is tuple and len(folded.INIT) == 1 and
            type(folded.INIT[0]) is str and folded.INIT[0] == 'INIT',
            'The loaded original INIT state differs')
    reps, groups, applications, routes, letters = retained_projection_domains(table_path)
    multi_groups = {xs for xs in groups if len(xs) > 1}
    application_set = set(applications)
    multi_routes = {pair for pair, apps in routes.items() if len(apps) > 1}
    before = learner.ids.top
    pool = getattr(learner.ids, 'obj2id', None)
    require(type(before) is int and before >= 0 and isinstance(pool, dict),
            'The original native IDPool map is absent')
    inventory = {'Rc': 0, 'SuGroup': 0, 'SuZ': 0, 'SuY': 0}
    seen_ids = set()
    native_states = {}
    rc_ids = {}
    for key, value in pool.items():
        require(type(value) is int and 0 < value <= before and value not in seen_ids,
                'Existing native IDs are not distinct positive bounded integers')
        seen_ids.add(value)
        if type(key) is not tuple or not key or key[0] not in inventory:
            continue
        tag = key[0]
        require(type(tag) is str and len(key) == (4 if tag in ('Rc', 'SuGroup') else 5)
                and type(key[1]) is int and 0 <= key[1] < n
                and type(key[2]) is int and 0 <= key[2] < n,
                'Malformed original profile coordinates')
        if tag == 'Rc':
            index = native_index(key[3])
            require(REPRESENTATIVES[index] == index and index in reps,
                    'Unexpected nonrepresentative original Rc state')
            require(index not in native_states or native_states[index] == key[3],
                    'Ambiguous original native state')
            native_states[index] = key[3]
            rc_ids[(index, key[1], key[2])] = value
        elif tag == 'SuGroup':
            require(type(key[3]) is tuple and all(type(i) is int for i in key[3])
                    and key[3] in multi_groups,
                    'Unexpected or singleton source-group key')
        elif tag == 'SuZ':
            require(type(key[3]) is tuple and all(type(i) is int for i in key[3])
                    and type(key[4]) is int and (key[3], key[4]) in application_set,
                    'Unexpected source-output application key')
        else:
            index = native_index(key[3])
            require(type(key[4]) is int and (index, key[4]) in multi_routes,
                    'Unexpected or singleton route key')
        inventory[tag] += 1
    require(inventory == {'Rc': 27*n*n, 'SuGroup': 12*n*n,
                          'SuZ': 248*n*n, 'SuY': 58*n*n}
            and set(native_states) == set(reps)
            and native_states[0] == folded.INIT and len(rc_ids) == 27*n*n,
            'The complete existing profile inventory differs')

    positives = {}
    for target in reps:
        if target == 0:
            continue
        for p2 in range(n):
            selected = []
            for letter in letters[target]:
                incoming = routes[(target, letter)]
                for a in range(n):
                    if len(incoming) == 1:
                        xs, out = incoming[0]
                        key = ('SuZ', a, p2, xs, out)
                    else:
                        key = ('SuY', a, p2, native_states[target], letter)
                    require(key in pool, 'A required existing route selector is absent')
                    selected.append(pool[key])
            require(len(selected) == n*len(letters[target]) and
                    len(selected) == len(set(selected)),
                    'Projected route aliases introduced a duplicate selector')
            negatives = {rc_ids[(target, p, p2)] for p in range(n)}
            require(not negatives.intersection(selected),
                    'An Rc antecedent aliases a positive route selector')
            positives[(target, p2)] = tuple(selected)
    require(learner.ids.top == before,
            'Preflight allocated a native variable')
    inventory_digest = hashlib.sha256(canonical(
        [[target, p2, list(positives[(target, p2)])]
         for target in reps if target != 0 for p2 in range(n)]
    ).encode('ascii')).hexdigest()
    before_clauses = len(learner.cnf)
    clauses = literals = longest = 0
    learner._profile_rc_route_projection_started = True
    for target in reps:
        if target == 0:
            continue
        for p in range(n):
            for p2 in range(n):
                clause = [-rc_ids[(target, p, p2)]] + list(positives[(target, p2)])
                learner.clause(clause)
                clauses += 1
                literals += len(clause)
                longest = max(longest, len(clause))
    require(clauses == accounting['clauses'] and
            literals == accounting['literal_occurrences'] and
            longest == accounting['max_clause_length'] and
            len(learner.cnf) - before_clauses == clauses and learner.ids.top == before,
            'Route-projection emission changed its exact clause or variable accounting')
    learner._profile_rc_route_projection_applied = True
    return dict(accounting,
                schema='p196-original-profile-rc-route-projection-v1',
                states=n, encoding=ORDER,
                clause_families={'noninitial_rc_to_existing_route': clauses},
                existing_profile_inventory=inventory,
                retained_quotient_table_sha256=TABLE_SHA,
                retained_count_receipt_sha256=SAVED_COUNTS_SHA,
                noninitial_representatives=26, target_input_pairs=62,
                explicit_SuY_families=58, singleton_Y_to_Z_aliases_retained=4,
                singleton_keys_allocated=0, alias_duplicate_literals_removed=0,
                route_id_inventory_sha256=inventory_digest,
                INIT_projection_clauses=0, positive_seed_reemitted=False,
                original_positive_seed_retained=True,
                original_closure_predicate_preserved=True, original_finish_sources=45,
                existing_aliases_unchanged=True, fixed_reachable_cutoff=False,
                old_native_row_census_calls=0, old_clause_rescans=0,
                new_variable_allocations=0, solver_queries=0,
                least_witness_source_sha256=LEAST_WITNESS_SOURCE_SHA,
                projection_source_sha256=PROJECTION_SOURCE_SHA,
                full_predecessor_conjunction_retained_in_theorem=True,
                full_predecessor_conjunction_encoded=False,
                projection_converse_claimed=False, cyclic_witness_elimination_claimed=False,
                full_numeric_CNF_equivalence_claimed=False,
                same_DFA_witness_gates_required_before_dispatch=True,
                new_controls_required_before_dispatch=True,
                lean_theorem_asserted_by_this_program=False)
