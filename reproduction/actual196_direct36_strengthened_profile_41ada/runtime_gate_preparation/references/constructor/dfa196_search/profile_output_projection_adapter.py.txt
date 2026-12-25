"""Source-only output-support projection for the original decimal196 DFA.

The selected Z witness has a genuine output predecessor in ProfileOutputSupport.
This block emits only its weaker Group-support consequence, with no transition
literal, new variable, converse, or complete numeric-CNF claim. The new theorem,
independent adapter review, and first new controls are required before dispatch.
"""
import hashlib
import json
from pathlib import Path
import sys

import incoming_profile_adapter as profile
import inactive_profile_adapter as narrow

TABLE_SHA = '5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86'
PROFILE_SHA = '0407e5e0a8458385f7749b93b2d844f3f5a4b48c04dc663af56c40eb021c85c0'
NARROW_SHA = 'b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a'
FOLDED_SHA = '5572975fa2e2c5e0a2f80b875f5a573c304294951ad79f28350d2d568915924a'
ROWS_SHA = 'f4f8e86f83b5dbd830b4776f8aa30a6d3738b88662aa48f621dc272c29dda990'
QUOTIENT_ROWS_SHA = '51dcfea1f013e4a60d84c58d892455e56612ab1c708feedcfe507bebca5a6ba4'
THEOREM_SOURCE_SHA = '9a258782c2da703bf5d4ee077015375af9e9f63dec34d34c52317ae2ec07c6d9'
ORDER = 'source-set-output-major-current-input-current-output-previous-output'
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
    clauses = 248*n*n
    return {'clauses': clauses, 'literals': (n+1)*clauses,
            'maximum_clause_length': n+1, 'new_variables': 0}


def expected_record(n):
    accounting = expected_accounting(n)
    return dict(
        accounting,
        schema='p196-original-profile-output-group-projection-v1',
        states=n, order=ORDER, retained_quotient_table_sha256=TABLE_SHA,
        clause_families={'output_group_projection': accounting['clauses']},
        existing_profile_inventory={'Rc': 27*n*n, 'SuGroup': 12*n*n,
                                    'SuZ': 248*n*n, 'SuY': 58*n*n},
        source_set_output_applications=248, source_groups=38,
        source_singleton_aliases_retained=26, source_group_allocations=0,
        new_variable_allocations=0, parent_clauses_reemitted=0,
        original_constraints_replaced=False, original_finish_sources=45,
        original_forward_output_rows_retained=True,
        singleton_source_tuple_order_preserved=True,
        full_closure_record_required=True,
        projection_only=True, output_transition_conjunct_encoded=False,
        projection_converse_claimed=False,
        full_numeric_CNF_equivalence_claimed=False,
        simultaneous_output_witness_required=True,
        same_original_DFA_and_raw_safety_required=True,
        profile_output_support_1_8_gate_required_before_dispatch=True,
        independent_source_and_first_controls_required_before_dispatch=True,
        theorem_source_sha256=THEOREM_SOURCE_SHA,
        lean_theorem_asserted_by_this_program=False,
        original_candidate_checks_still_required=True,
        repeat_refusal_includes_interrupted_emission=True,
        fixed_reachable_cutoff=False, old_native_row_census_calls=0,
        old_clause_rescans=0, solver_calls=0, native_query_calls=0)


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


def add_profile_output_projection(learner, vendor_dir, table_path, *, closure_record):
    """Append -Z(s,out,a,p') OR Group(s,a,0) OR ... OR Group(s,a,n-1).

    The full incoming closure record is keyword-only. Every input, domain and
    required ID lookup is checked before setting the started flag or appending
    a clause. A partial emission retains that flag and cannot silently restart.
    """
    n = learner.k
    expected = expected_accounting(n)
    require(type(getattr(learner, 'seed', None)) is int and learner.seed == 196,
            'Expected the original decimal196 seed')
    for flag in ('_direct_closure_applied', '_inactive_profile_constraints_applied',
                 '_inactive_collector_constraints_applied',
                 '_reverse_profile_collectors_applied'):
        require(getattr(learner, flag, None) is True,
                'A required original profile block is absent: ' + flag)
    for flag in ('_profile_output_projection_started',
                 '_profile_output_projection_applied'):
        require(getattr(learner, flag, False) is False,
                'Output projection already started or its flag is malformed')
    for module, pin in ((profile, PROFILE_SHA), (narrow, NARROW_SHA)):
        require(hashlib.sha256(Path(module.__file__).read_bytes()).hexdigest() == pin,
                'A pinned original profile source differs')
    require(narrow.profile is profile and
            type(profile.REPRESENTATIVES) is tuple and
            all(type(i) is int for i in profile.REPRESENTATIVES) and
            profile.REPRESENTATIVES == REPRESENTATIVES and
            narrow.REPRESENTATIVES == REPRESENTATIVES and
            (profile.FOLDED_SHA, profile.ROW_TABLE_SHA, profile.QUOTIENT_ROWS_SHA) ==
            (FOLDED_SHA, ROWS_SHA, QUOTIENT_ROWS_SHA),
            'Exact accepted incoming-profile conventions differ')
    require(type(closure_record) is dict and
            canonical(closure_record) == canonical(narrow.expected_profile_record(n)),
            'The unchanged full incoming-profile record differs')
    path = Path(vendor_dir).resolve() / 'folded.py'
    require(hashlib.sha256(path.read_bytes()).hexdigest() == FOLDED_SHA,
            'The pinned original transducer source differs')
    folded = sys.modules.get('folded')
    require(folded is not None and Path(folded.__file__).resolve() == path and
            native_index(folded.INIT) == 0,
            'The loaded original transducer or INIT state differs')
    reps, groups, applications, routes, multi_groups, multi_routes = retained_collectors(table_path)
    rep_set = set(reps)
    group_set = set(multi_groups)
    application_set = set(applications)
    route_set = {key for key, _ in multi_routes}
    require(rep_set == {i for i, r in enumerate(REPRESENTATIVES) if i == r},
            'The complete fixed representative domain differs')

    before = learner.ids.top
    pool = getattr(learner.ids, 'obj2id', None)
    require(type(before) is int and before >= 0 and isinstance(pool, dict),
            'The original native IDPool map is absent')
    pool_size = dict.__len__(pool)
    inventory = {'Rc': 0, 'SuGroup': 0, 'SuZ': 0, 'SuY': 0}
    seen_ids, native_states = set(), {}
    for key, value in dict.items(pool):
        require(type(value) is int and 0 < value <= before and value not in seen_ids,
                'Existing native IDs are not distinct positive bounded integers')
        seen_ids.add(value)
        if type(key) is not tuple or not key or key[0] not in inventory:
            continue
        tag = key[0]
        require(type(tag) is str and len(key) == (4 if tag in ('Rc', 'SuGroup') else 5)
                and type(key[1]) is int and 0 <= key[1] < n
                and type(key[2]) is int and 0 <= key[2] < n,
                'Malformed existing profile coordinate')
        if tag == 'Rc':
            index = native_index(key[3])
            require(index in rep_set, 'A nonrepresentative Rc key is allocated')
            require(index not in native_states or native_states[index] == key[3],
                    'Inconsistent original native-state inverse')
            native_states[index] = key[3]
        elif tag == 'SuGroup':
            require(type(key[3]) is tuple and all(type(i) is int for i in key[3])
                    and key[3] in group_set,
                    'Malformed, unexpected or singleton source-group key')
        elif tag == 'SuZ':
            require(type(key[3]) is tuple and all(type(i) is int for i in key[3])
                    and type(key[4]) is int and (key[3], key[4]) in application_set,
                    'Malformed or unexpected source-output application key')
        else:
            index = native_index(key[3])
            require(type(key[4]) is int and (index, key[4]) in route_set,
                    'Malformed, unexpected or singleton route key')
        inventory[tag] += 1
    require(inventory == {'Rc': 27*n*n, 'SuGroup': 12*n*n,
                          'SuZ': 248*n*n, 'SuY': 58*n*n}
            and set(native_states) == rep_set,
            'The complete existing profile-collector ID inventory differs')
    require(native_states[0] == folded.INIT,
            'The existing INIT key differs from the pinned original state')

    def existing(key):
        # dict.get bypasses IDPool/defaultdict allocation and subclass hooks.
        value = dict.get(pool, key)
        require(type(value) is int and 0 < value <= before and value in seen_ids,
                'A required existing profile atom is absent')
        return value

    # Freeze every required lookup before any clause or learner flag mutation.
    group_rows = {}
    for sources in groups:
        rows = []
        for a in range(n):
            if len(sources) == 1:
                ids = [existing(('Rc', a, b, native_states[sources[0]]))
                       for b in range(n)]
            else:
                ids = [existing(('SuGroup', a, b, sources)) for b in range(n)]
            require(len(ids) == len(set(ids)) == n,
                    'A projected source-group row has duplicate existing IDs')
            rows.append(ids)
        group_rows[sources] = rows
    output_rows = {}
    for sources, out in applications:
        rows = [[existing(('SuZ', a, p2, sources, out)) for p2 in range(n)]
                for a in range(n)]
        for a in range(n):
            require(len(set(rows[a])) == n and
                    set(rows[a]).isdisjoint(group_rows[sources][a]),
                    'Output and group aliases overlap or repeat')
        output_rows[(sources, out)] = rows
    require(learner.ids.top == before and dict.__len__(pool) == pool_size,
            'Preflight changed the existing native ID inventory')
    require(callable(getattr(learner, 'clause', None)), 'Missing original clause append')
    clauses_before = len(learner.cnf)

    learner._profile_output_projection_started = True
    clauses = literals = 0
    longest = 0
    for sources, out in applications:
        for a in range(n):
            positive = group_rows[sources][a]
            for p2 in range(n):
                clause = [-output_rows[(sources, out)][a][p2]] + positive
                learner.clause(clause)
                clauses += 1
                literals += len(clause)
                longest = max(longest, len(clause))
    require(clauses == expected['clauses'] and literals == expected['literals']
            and longest == expected['maximum_clause_length']
            and len(learner.cnf)-clauses_before == clauses,
            'Output-projection emission accounting differs')
    require(learner.ids.top == before and dict.__len__(pool) == pool_size,
            'Output projection changed the existing native ID inventory')
    learner._profile_output_projection_applied = True
    return expected_record(n)
