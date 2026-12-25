"""Source-only preparation for native196 shared transition-image rows.
Requires the accepted simultaneous JointRows witness, actual new Lean verification,
independent source review and new-family controls before any native query.
The exact Lean source is bound; its actual verification is still pending.
"""
import hashlib
from pathlib import Path
import sys

import profile_rc_route_projection_adapter as route

ROUTE_SOURCE_SHA = '878d3134d941b736e5ac48e5f9525bb14cc1b62098b3c89a002b665b9afb244b'
THEOREM_SOURCE_SHA = '8bbae83122a184bdf517f1d348f488455d47d33a292b3f838e15f4b7264a7ce5'
IMAGE_TAG = 'P196TransitionImage'
profile, narrow = route.profile, route.narrow
require, canonical = route.require, route.canonical
native_index = route.native_index
retained_projection_domains = route.retained_projection_domains
PROFILE_SHA, NARROW_SHA = route.PROFILE_SHA, route.NARROW_SHA
FOLDED_SHA, ROWS_SHA = route.FOLDED_SHA, route.ROWS_SHA
QUOTIENT_ROWS_SHA, REPRESENTATIVES = route.QUOTIENT_ROWS_SHA, route.REPRESENTATIVES
TABLE_SHA = route.TABLE_SHA


def expected_accounting(n):
    require(type(n) is int and n >= 20, 'Expected original anchored decimal196 state count')
    return {'new_variables': 19*n, 'clauses': 293*n*n+19*n,
            'literal_occurrences': 641*n*n+19*n, 'max_clause_length': n+1}


def add_profile_transition_image(learner, vendor_dir, table_path, *, closure_record):
    require(type(THEOREM_SOURCE_SHA) is str and len(THEOREM_SOURCE_SHA) == 64,
            'Unbound image theorem source; source preparation cannot emit')
    require(hashlib.sha256(Path(route.__file__).read_bytes()).hexdigest() == ROUTE_SOURCE_SHA,
            'Pinned route-domain helper source differs')
    n = learner.k
    accounting = expected_accounting(n)
    require(type(getattr(learner, 'seed', None)) is int and learner.seed == 196,
            'Expected the original decimal196 seed')
    for flag in ('_direct_closure_applied', '_inactive_profile_constraints_applied',
                 '_inactive_collector_constraints_applied',
                 '_reverse_profile_collectors_applied',
                 '_profile_rc_route_projection_applied',
                 '_profile_output_projection_applied'):
        require(getattr(learner, flag, None) is True,
                'A required original profile block is absent: ' + flag)
    require(getattr(learner, '_profile_transition_image_applied', False) is False,
            'The image extension was already emitted or its flag is malformed')
    require(getattr(learner, '_profile_transition_image_started', False) is False,
            'The image extension already started or its start flag is malformed')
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

    require(all(type(out) is int and 0 <= out < 19 for _xs, out in applications)
            and all(type(letter) is int and 0 <= letter < 19
                    for target in reps if target != 0 for letter in letters[target]),
            'An image letter is outside the original alphabet')
    d_ids = {}
    for key, value in pool.items():
        if type(key) is not tuple or not key:
            continue
        require(key[0] != IMAGE_TAG, 'A shared image key already exists')
        if key[0] == 'd':
            require(len(key) == 4 and all(type(v) is int for v in key[1:])
                    and 0 <= key[1] < n and 0 <= key[2] < 19 and 0 <= key[3] < n,
                    'Malformed original transition key')
            d_ids[key[1:]] = value
    require(len(d_ids) == 19*n*n, 'The complete original transition domain differs')
    for a in range(n):
        for letter in range(19):
            for p in range(n):
                require((a, letter, p) in d_ids, 'An original transition ID is absent')
    z_ids = {}
    for sources, out in applications:
        for a in range(n):
            for p2 in range(n):
                key = ('SuZ', a, p2, sources, out)
                require(key in pool, 'A required original output ID is absent')
                z_ids[(sources, out, a, p2)] = pool[key]
    require(len(z_ids) == 248*n*n, 'The complete output application domain differs')
    image_keys = tuple((IMAGE_TAG, letter, p) for letter in range(19) for p in range(n))
    require(len(image_keys) == 19*n and len(set(image_keys)) == 19*n
            and all(key not in pool for key in image_keys),
            'Prospective image keys collide or have the wrong domain')
    old_items = tuple(pool.items())
    old_size = len(old_items)
    before_clauses = len(learner.cnf)
    require(learner.ids.top == before, 'Preflight allocated a native variable')

    # The irreversible marker covers both allocation and emission. Any partial
    # failure poisons this learner against a second invocation of this block.
    learner._profile_transition_image_started = True
    image_ids = {}
    for offset, key in enumerate(image_keys, 1):
        value = learner.ids.id(key)
        require(type(value) is int and value == before+offset
                and pool.get(key) == value and learner.ids.obj(value) == key,
                'Fresh image allocation differs from its exact contiguous domain')
        image_ids[key[1:]] = value
    require(learner.ids.top == before+19*n and len(pool) == old_size+19*n
            and all(pool.get(key) == value for key, value in old_items),
            'Image allocation changed an existing ID or allocated an extra key')

    clauses = literals = longest = 0
    families = {'definition_forward': 0, 'definition_reverse': 0,
                'input_image_projection': 0, 'output_image_projection': 0}

    def emit(family, clause):
        nonlocal clauses, literals, longest
        require(clause and all(type(v) is int and 0 < abs(v) <= before+19*n
                               for v in clause)
                and len(clause) == len(set(clause))
                and not set(clause).intersection(-v for v in clause),
                'A new image clause has invalid or repeated literals')
        learner.clause(clause)
        clauses += 1
        literals += len(clause)
        longest = max(longest, len(clause))
        families[family] += 1

    for letter in range(19):
        for p in range(n):
            image = image_ids[(letter, p)]
            for a in range(n):
                emit('definition_forward', [-d_ids[(a, letter, p)], image])
            emit('definition_reverse', [-image]+[d_ids[(a, letter, p)] for a in range(n)])
    for target in reps:
        if target == 0:
            continue
        for p in range(n):
            images = [image_ids[(letter, p)] for letter in letters[target]]
            for p2 in range(n):
                emit('input_image_projection', [-rc_ids[(target, p, p2)]]+images)
    for sources, out in applications:
        for a in range(n):
            for p2 in range(n):
                emit('output_image_projection',
                     [-z_ids[(sources, out, a, p2)], image_ids[(out, p2)]])

    require(families == {'definition_forward': 19*n*n, 'definition_reverse': 19*n,
                         'input_image_projection': 26*n*n,
                         'output_image_projection': 248*n*n}
            and clauses == accounting['clauses']
            and literals == accounting['literal_occurrences']
            and longest == accounting['max_clause_length']
            and len(learner.cnf)-before_clauses == clauses,
            'Exact image-clause accounting differs')
    require(learner.ids.top == before+19*n and len(pool) == old_size+19*n
            and all(pool.get(key) == value for key, value in old_items)
            and all(pool.get((IMAGE_TAG, letter, p)) == value
                    and learner.ids.obj(value) == (IMAGE_TAG, letter, p)
                    for (letter, p), value in image_ids.items()),
            'Image emission changed the original or newly allocated ID map')
    learner._profile_transition_image_applied = True
    return dict(accounting,
        schema='p196-original-profile-transition-image-v1', states=n,
        clause_families=families, image_key_tag=IMAGE_TAG,
        image_id_inventory_sha256=hashlib.sha256(canonical(
            [[letter, p, image_ids[(letter, p)]]
             for letter in range(19) for p in range(n)]).encode('ascii')).hexdigest(),
        existing_transition_variables=19*n*n, existing_profile_inventory=inventory,
        existing_ID_map_preserved=True, original_positive_seed_retained=True,
        original_closure_predicate_preserved=True, original_finish_sources=45,
        existing_aliases_unchanged=True, original_constraints_replaced=False,
        new_variable_allocations=19*n, original_clauses_reemitted=0,
        original_clause_rescans=0, old_native_row_census_calls=0,
        retained_quotient_table_sha256=TABLE_SHA,
        route_domain_helper_sha256=ROUTE_SOURCE_SHA,
        transition_image_theorem_source_sha256=THEOREM_SOURCE_SHA,
        same_JointRows_witness_required=True, actual_Lean_gate_required_before_dispatch=True,
        independent_source_and_new_controls_required_before_dispatch=True,
        original_candidate_checks_still_required=True,
        repeat_refusal_includes_interrupted_allocation_and_emission=True,
        fixed_reachable_cutoff=False, cyclic_witness_elimination_claimed=False,
        full_predecessor_conjunction_encoded=False,
        full_numeric_CNF_equivalence_claimed=False,
        lean_theorem_asserted_by_this_program=False, solver_calls=0, native_query_calls=0)

