"""Pending-proof INIT restriction for the original decimal196 DFA constructor.

This module only defines an emitter.  Its source packet is not permission to
invoke it: ProfileRcLeastWitness and the new control boundary must first pass
their independent gates.  No full numeric-CNF equivalence is asserted here.
"""
import hashlib
import json
from pathlib import Path
import sys

import incoming_profile_adapter as profile
import inactive_profile_adapter as narrow


ORDER = 'native-init-only-start-zero-existing-rc'
PROFILE_SHA = '0407e5e0a8458385f7749b93b2d844f3f5a4b48c04dc663af56c40eb021c85c0'
NARROW_SHA = 'b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a'
FOLDED_SHA = '5572975fa2e2c5e0a2f80b875f5a573c304294951ad79f28350d2d568915924a'
ROWS_SHA = 'f4f8e86f83b5dbd830b4776f8aa30a6d3738b88662aa48f621dc272c29dda990'
QUOTIENT_ROWS_SHA = '51dcfea1f013e4a60d84c58d892455e56612ab1c708feedcfe507bebca5a6ba4'
THEOREM_SOURCE_SHA = '91f37554364dc0207065cc1c323a62a199db8295fe5211718248b19f06d4da01'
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
    return {'clauses': n*n-1, 'variables': 0,
            'literal_occurrences': n*n-1, 'max_clause_length': 1}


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


def add_profile_rc_init_only(learner, vendor_dir, *, closure_record):
    """Append precisely -Rc(a,b,INIT) for (a,b) != (0,0), with no new IDs.

    closure_record is deliberately keyword-only and must be the unchanged full
    closure record, not the Rc/raw support record.  Every refusal below occurs
    before the first clause append.  The old positive seed is not re-emitted.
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
    require(getattr(learner, '_profile_rc_init_only_applied', False) is False,
            'The INIT-only block was already emitted or its flag is malformed')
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

    before = learner.ids.top
    pool = getattr(learner.ids, 'obj2id', None)
    require(type(before) is int and before >= 0 and isinstance(pool, dict),
            'The original native IDPool map is absent')
    initial = {}
    seen_ids = set()
    rc_count = 0
    for key, value in pool.items():
        require(type(value) is int and 0 < value <= before and value not in seen_ids,
                'Existing native IDs are not distinct positive bounded integers')
        seen_ids.add(value)
        if type(key) is not tuple or not key or key[0] != 'Rc':
            continue
        require(type(key[0]) is str and len(key) == 4 and
                type(key[1]) is int and 0 <= key[1] < n and
                type(key[2]) is int and 0 <= key[2] < n,
                'Malformed original Rc coordinates')
        index = native_index(key[3])
        require(REPRESENTATIVES[index] == index,
                'Unexpected nonrepresentative original Rc state')
        rc_count += 1
        if index == 0:
            require(key[3] == folded.INIT, 'INIT key does not match the original state')
            initial[(key[1], key[2])] = value
    require(rc_count == 27*n*n and len(initial) == n*n,
            'The complete original Rc or INIT inventory differs')
    require(learner.ids.top == before, 'Preflight allocated a native variable')
    seed_id = initial[(0, 0)]
    units = [(-initial[(a, b)],) for a in range(n) for b in range(n)
             if (a, b) != (0, 0)]
    require(len(units) == accounting['clauses'] and
            len(set(units)) == len(units) and all(u[0] != -seed_id for u in units),
            'The exact nonseed INIT unit inventory differs')
    inventory_digest = hashlib.sha256(canonical(
        [[a, b, initial[(a, b)]] for a in range(n) for b in range(n)]
    ).encode('ascii')).hexdigest()
    clauses_before = len(learner.cnf)
    for unit in units:
        learner.clause(list(unit))
    require(len(learner.cnf) - clauses_before == accounting['clauses'] and
            learner.ids.top == before,
            'INIT-only emission changed its exact clause or variable accounting')
    learner._profile_rc_init_only_applied = True
    return dict(accounting, states=n, encoding=ORDER,
                clause_families={'nonseed_init': accounting['clauses']},
                native_initial_index=0, initial_profile_representative=0,
                native_initial_state=['INIT'], initial_cells=n*n,
                original_rc_cells=rc_count, initial_seed_coordinates=[0, 0],
                initial_seed_variable=seed_id, init_id_inventory_sha256=inventory_digest,
                original_positive_seed_retained=True, positive_seed_reemitted=False,
                original_closure_predicate_preserved=True, original_finish_sources=45,
                existing_aliases_unchanged=True, fixed_reachable_cutoff=False,
                old_native_row_census_calls=0, old_clause_rescans=0,
                new_variable_allocations=0, solver_queries=0,
                theorem_source_sha256=THEOREM_SOURCE_SHA,
                lean_equivalence_required_before_dispatch=True,
                lean_theorem_asserted_by_this_program=False)
