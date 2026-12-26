"""UNBOUND source-only compact negative-transition clause preparation.

The pure builder reads the already allocated Rc/d keys, verifies a finite
reference closure certificate and checks falsity in the supplied signed
assignment. It never calls a solver, learner.d/ids.id, native census or Lean.
The append entry refuses until a separate exact acceptance boundary is bound.
"""
import hashlib
import json
from pathlib import Path

import profile_rc_route_projection_adapter as route

ROUTE_SHA256 = "878d3134d941b736e5ac48e5f9525bb14cc1b62098b3c89a002b665b9afb244b"
PROFILE_SHA256 = "0407e5e0a8458385f7749b93b2d844f3f5a4b48c04dc663af56c40eb021c85c0"
NARROW_SHA256 = "b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a"
TABLE_SHA256 = "5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86"
ICE_SOURCE_SHA256 = "63c6e036fcb0242bc5f689f0632e91e45f73ed12070fb3223c76e1117f84c4df"
COMPACT_SOURCE_SHA256 = "2be3a1042e72b0680d4ec9cafa1934b4bf70873a96dd33f4785d893bae6bea76"
COMPACT_ACCEPTANCE_SHA256 = "e87893a6373ac55a9430360151248d99677f7ddcb2ed8449424e1e947ecec7bb"
NATIVE_ENABLEMENT = None
ORDER = "negative-existing-rc-pivot-then-q-major-letter-major-negative-reference-d"
REPRESENTATIVES = route.REPRESENTATIVES


def need(ok, message):
    if not ok:
        raise ValueError(message)


def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=True, allow_nan=False).encode("ascii")


def digest(value):
    return hashlib.sha256(canonical(value)).hexdigest()


def _frozen_routes(table_path):
    for module, expected in ((route, ROUTE_SHA256),
                             (route.profile, PROFILE_SHA256),
                             (route.narrow, NARROW_SHA256)):
        need(hashlib.sha256(Path(module.__file__).read_bytes()).hexdigest() == expected,
             "A retained original key/record helper changed")
    need(route.narrow.profile is route.profile and
         route.REPRESENTATIVES == route.profile.REPRESENTATIVES,
         "The exact original profile module identity differs")
    path = Path(table_path)
    need(path.is_file() and not path.is_symlink() and path.stat().st_size == 74692,
         "The retained literal route table is absent or different")
    raw = path.read_bytes()
    need(hashlib.sha256(raw).hexdigest() == TABLE_SHA256, "Retained route bytes differ")
    table = json.loads(raw)
    reps = tuple(sorted(set(REPRESENTATIVES)))
    need(type(table) is dict and
         table["schema"] == "p196-incoming-profile-quotient-table-v1" and
         tuple(table["representative_map"]) == REPRESENTATIVES and
         tuple(table["representatives"]) == reps and len(reps) == 27 and
         table["canonical_quotient_rows_sha256"] == route.QUOTIENT_ROWS_SHA,
         "Accepted route interpretation differs")
    rows = []
    for pair, application in table["routes"]:
        target, letter = pair
        sources, out = application
        need(type(target) is int and target in reps and
             type(letter) is int and 0 <= letter < 19 and
             type(out) is int and 0 <= out < 19 and
             type(sources) is list and sources and
             all(type(i) is int and i in reps for i in sources) and
             len(sources) == len(set(sources)),
             "Malformed retained canonical route")
        rows.append((target, letter, tuple(sources), out))
    need(len(rows) == len(set(rows)) == 314, "The complete route list differs")
    return reps, tuple(rows)


def _reference(n, reference_delta, pivot, cells, reps):
    need(type(n) is int and 0 < n <= 36, "Bounded positive state count required")
    need(type(reference_delta) is list and len(reference_delta) == n,
         "Reference DFA needs exactly N rows")
    need(all(type(row) is list and len(row) == 19 and
             all(type(v) is int and 0 <= v < n for v in row)
             for row in reference_delta), "Reference transition domain differs")
    need(type(pivot) is list and len(pivot) == 3 and
         all(type(v) is int for v in pivot) and pivot[0] in reps and
         0 <= pivot[1] < n and 0 <= pivot[2] < n,
         "Pivot must be one canonical existing Rc cell")
    need(type(cells) is list and 0 < len(cells) <= 27*n*n,
         "Finite certificate exceeds the canonical cell carrier")
    need(all(type(c) is list and len(c) == 3 and
             all(type(v) is int for v in c) and c[0] in reps and
             0 <= c[1] < n and 0 <= c[2] < n for c in cells),
         "Malformed certificate cell")
    tuples = tuple(tuple(c) for c in cells)
    need(tuples == tuple(sorted(set(tuples))), "Certificate cells must be sorted and unique")
    return tuple(tuple(row) for row in reference_delta), tuple(pivot), set(tuples)


def _check_closed(delta, pivot, cells, rows):
    need((0, 0, 0) in cells, "Certificate omits the fixed native INIT seed")
    need(pivot not in cells, "The claimed unreachable pivot is inside the certificate")
    checked_edges = 0
    for source, a, b in sorted(cells):
        for target, letter, sources, out in rows:
            if source in sources:
                need((target, delta[a][letter], delta[b][out]) in cells,
                     "Certificate misses an actual canonical native successor")
                checked_edges += 1
    return checked_edges


def propose_closed_cells(reference_delta, table_path):
    """Untrusted finite producer. Its output must pass _check_closed before use.
    It consumes saved route rows only; no folded.states/step census is called.
    No exact least-set theorem is claimed for this Python producer.
    """
    reps, rows = _frozen_routes(table_path)
    n = len(reference_delta) if type(reference_delta) is list else 0
    need(type(n) is int and 0 < n <= 36 and
         all(type(row) is list and len(row) == 19 and
             all(type(v) is int and 0 <= v < n for v in row)
             for row in reference_delta), "Malformed bounded reference DFA")
    outgoing = {i: [] for i in reps}
    for target, letter, sources, out in rows:
        for source in sources:
            outgoing[source].append((target, letter, out))
    queue = [(0, 0, 0)]
    reached = {queue[0]}
    cursor = 0
    while cursor < len(queue):
        source, a, b = queue[cursor]
        cursor += 1
        for target, letter, out in outgoing[source]:
            successor = (target, reference_delta[a][letter], reference_delta[b][out])
            if successor not in reached:
                need(len(reached) < 27*n*n, "Finite producer exceeded its explicit carrier")
                reached.add(successor)
                queue.append(successor)
    return [list(c) for c in sorted(reached)]


def prepare_compact_transition_clause(learner, table_path, *, closure_record,
                                      reference_delta, pivot, closed_cells,
                                      reference_model):
    """Return one concrete existing-ID clause and its checked data; never append.
    reference_model is a signed assignment, not a trusted 'SAT' status.
    The original full closure record is deliberately keyword-only.
    """
    reps, rows = _frozen_routes(table_path)
    n = getattr(learner, "k", None)
    need(type(n) is int and n == 36, "This native adapter is fixed to original N36")
    need(type(getattr(learner, "seed", None)) is int and learner.seed == 196,
         "Expected the unchanged decimal196 learner")
    for flag in ("_direct_closure_applied", "_inactive_profile_constraints_applied",
                 "_inactive_collector_constraints_applied", "_reverse_profile_collectors_applied",
                 "_profile_rc_route_projection_applied", "_profile_output_projection_applied",
                 "_profile_transition_image_applied"):
        need(getattr(learner, flag, None) is True, "An inherited native block is absent: " + flag)
    need(type(closure_record) is dict and
         canonical(closure_record) == canonical(route.narrow.expected_profile_record(n)),
         "The unchanged full incoming-profile record differs")
    for flag in ("_compact_transition_clause_started", "_compact_transition_clause_applied"):
        need(getattr(learner, flag, False) is False,
             "Compact emission was already started, completed, or has a malformed marker")
    pool = getattr(learner.ids, "obj2id", None)
    before = learner.ids.top
    need(type(pool) is dict and type(before) is int and 0 < before < 2**31,
         "Exact original bounded IDPool required")
    old_items = tuple(pool.items())
    old_clause_count = len(learner.cnf)
    seen = set()
    d_ids, rc_ids, native_states = {}, {}, {}
    for key, value in old_items:
        need(type(value) is int and 0 < value <= before and value not in seen,
             "Existing IDs must be distinct positive bounded integers")
        seen.add(value)
        if type(key) is not tuple or not key or key[0] not in ("d", "Rc"):
            continue
        need(type(key[0]) is str and len(key) == 4, "Malformed original key tag or arity")
        if key[0] == "d":
            need(all(type(v) is int for v in key[1:]) and
                 0 <= key[1] < n and 0 <= key[2] < 19 and 0 <= key[3] < n,
                 "Malformed transition key, including bool-as-int")
            d_ids[key[1:]] = value
        else:
            need(type(key[1]) is int and type(key[2]) is int and
                 0 <= key[1] < n and 0 <= key[2] < n,
                 "Malformed original Rc coordinates")
            index = route.native_index(key[3])
            need(index in reps and REPRESENTATIVES[index] == index,
                 "Rc must use an existing canonical native tuple")
            native_states[index] = key[3]
            rc_ids[(index, key[1], key[2])] = value
    need(len(d_ids) == 19*n*n and len(rc_ids) == 27*n*n and
         set(native_states) == set(reps) and native_states[0] == ("INIT",),
         "Incomplete original Rc or transition key inventory")
    delta, selected, cells = _reference(n, reference_delta, pivot, closed_cells, reps)
    checked_edges = _check_closed(delta, selected, cells, rows)
    need(type(reference_model) is list and reference_model and
         all(type(lit) is int and 0 < abs(lit) <= before for lit in reference_model),
         "Signed reference assignment contains an invalid literal")
    values = {}
    for literal in reference_model:
        need(abs(literal) not in values, "Reference assignment repeats a variable")
        values[abs(literal)] = literal > 0
    need(all(value in values for value in d_ids.values()),
         "Reference assignment omits an original transition variable")
    for a in range(n):
        for letter in range(19):
            selected_successors = [p for p in range(n) if values[d_ids[(a, letter, p)]]]
            need(selected_successors == [delta[a][letter]],
                 "Reference assignment is not exactly the supplied one-hot transition table")
    pivot_id = rc_ids[selected]
    need(values.get(pivot_id) is True, "The reference assignment does not make the pivot true")
    keys = [("Rc", selected[1], selected[2], native_states[selected[0]])]
    keys.extend(("d", a, letter, delta[a][letter])
                for a in range(n) for letter in range(19))
    ids = [pool[key] for key in keys]
    clause = [-value for value in ids]
    need(len(clause) == 1+19*n and len(set(ids)) == len(ids) and
         all(type(literal) is int and literal < 0 for literal in clause),
         "Compact clause length, sign, or variable distinctness differs")
    need(all(values[value] is True for value in ids),
         "An emitted negative literal would be true in the supplied reference")
    need(learner.ids.top == before and tuple(pool.items()) == old_items and
         len(learner.cnf) == old_clause_count,
         "Read-only clause preparation changed an original ID or clause")
    return {
        "schema": "p196-compact-existing-id-clause-preparation-v1",
        "status": "PREPARED_DATA_ONLY_LEAN_AND_NATIVE_ENABLEMENT_REQUIRED",
        "states": n, "order": ORDER, "clause": clause,
        "key_id_bindings": [[list(key), value] for key, value in zip(keys, ids)],
        "new_variables": 0, "new_clauses_if_later_emitted": 1,
        "literal_occurrences": len(clause), "native_before_variables": before,
        "native_before_clauses": old_clause_count,
        "original_id_inventory_sha256": digest(list(old_items)),
        "reference_delta_sha256": digest(reference_delta),
        "reference_model_sha256": digest(reference_model),
        "pivot": list(selected), "closed_cells_sha256": digest(closed_cells),
        "certificate_cells": len(cells), "checked_reference_edges": checked_edges,
        "literal_table_sha256": TABLE_SHA256,
        "finite_certificate_checked": True,
        "supplied_signed_assignment_falsifies_clause": True,
        "solver_model_accepted": False, "full_cnf_equivalence": False,
        "Lean_acceptance": None, "native_enablement": None,
        "adapter_emission_calls": 0, "solver_calls": 0,
    }


def append_compact_transition_clause_once(learner, table_path, *, closure_record,
                                          reference_delta, pivot, closed_cells,
                                          reference_model):
    """Prospective one-append boundary. This frozen source always refuses.
    A future reviewed derivative must bind genuine Lean, source/control and
    same-witness integration receipts before enabling this entry.
    """
    need(NATIVE_ENABLEMENT is not None, "UNBOUND compact numeric acceptance and integration")
    prepared = prepare_compact_transition_clause(
        learner, table_path, closure_record=closure_record,
        reference_delta=reference_delta, pivot=pivot, closed_cells=closed_cells,
        reference_model=reference_model)
    before_items = tuple(learner.ids.obj2id.items())
    before_top, before_count = learner.ids.top, len(learner.cnf)
    learner._compact_transition_clause_started = True
    # The marker deliberately remains true if append or any postcondition fails.
    learner.clause(prepared["clause"])
    need(learner.ids.top == before_top and tuple(learner.ids.obj2id.items()) == before_items,
         "Compact append changed or allocated an original ID")
    need(len(learner.cnf) == before_count+1, "Compact append did not add exactly one clause")
    learner._compact_transition_clause_applied = True
    return dict(prepared, status="ONE_COMPACT_CLAUSE_EMITTED", adapter_emission_calls=1)
