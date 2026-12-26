"""Fresh fixture-only compact existing-ID controls.
No native learner, solver, census, old controls or Lean calls.
The two unused original parent imports are fail-on-access fixture stubs.
Passing this program is not full-CNF equivalence or native enablement.
"""
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path
import sys
import tempfile
import types

PINS = {
 "incoming_profile_adapter": "0407e5e0a8458385f7749b93b2d844f3f5a4b48c04dc663af56c40eb021c85c0",
 "inactive_profile_adapter": "b5f2aaec8b9c406f403ab863b169e6f5bf7c69c7227d932c0b0f6a7acf77e74a",
 "profile_rc_route_projection_adapter": "878d3134d941b736e5ac48e5f9525bb14cc1b62098b3c89a002b665b9afb244b",
 "profile_compact_numeric_clause_adapter": "40351299113b274fd2d2b349673b26205cea1f87827b073528c6040ad4ff8002",
}
TABLE_SHA = "5e9c14b492a16b80a4c7d0986a521830fd4db3e810a9035dfaefc9bdb64aff86"
FLAGS = ("_direct_closure_applied", "_inactive_profile_constraints_applied",
 "_inactive_collector_constraints_applied", "_reverse_profile_collectors_applied",
 "_profile_rc_route_projection_applied", "_profile_output_projection_applied",
 "_profile_transition_image_applied")
MARKERS = ("_compact_transition_clause_started", "_compact_transition_clause_applied")
def need(ok, message):
    if not ok:
        raise AssertionError(message)
def sha(raw):
    return hashlib.sha256(raw).hexdigest()
def canonical(value):
    return json.dumps(value, sort_keys=True, separators=(",", ":"),
                      ensure_ascii=True, allow_nan=False).encode("ascii")
class UnusedParent(types.ModuleType):
    def __getattr__(self, name):
        raise AssertionError("Unused parent accessed: " + self.__name__ + "." + name)

def load_subjects(directory, table_path):
    directory, table_path = Path(directory), Path(table_path)
    need(table_path.is_file() and not table_path.is_symlink(), "Regular table")
    raw_table = table_path.read_bytes()
    need(len(raw_table) == 74692 and sha(raw_table) == TABLE_SHA, "Original table bytes")
    before = {}
    for name, expected in PINS.items():
        path = directory / (name + ".py")
        need(path.is_file() and not path.is_symlink(), "Regular source")
        before[name] = path.read_bytes()
        need(sha(before[name]) == expected, "Source hash: " + name)
        need(name not in sys.modules, "Fresh exercised module: " + name)
    for name in ("inactive_tail_adapter", "reachable_cutoff_adapter"):
        need(name not in sys.modules, "Fresh unused parent stub")
        sys.modules[name] = UnusedParent(name)
    modules = {}
    for name in PINS:
        spec = importlib.util.spec_from_file_location(name, directory / (name + ".py"))
        module = importlib.util.module_from_spec(spec)
        sys.modules[name] = module
        spec.loader.exec_module(module)
        modules[name] = module
    adapter = modules["profile_compact_numeric_clause_adapter"]
    need(adapter.NATIVE_ENABLEMENT is None, "Unbound native gate")
    need(adapter.route is modules["profile_rc_route_projection_adapter"], "Route identity")
    need(adapter.route.narrow is modules["inactive_profile_adapter"], "Narrow identity")
    need(adapter.route.profile is modules["incoming_profile_adapter"], "Profile identity")
    return adapter, json.loads(raw_table), before

def native_state(index):
    if index == 0:
        return ("INIT",)
    block, offset = divmod(index - 1, 11)
    carry, end = divmod(block, 2)
    return (0, carry, end, 0) if offset == 0 else (1, carry, end, offset - 1)

def independent_fixed_point(delta, table):
    """Exhaustive synchronous closure, independent of the subject queue."""
    n = len(delta)
    cells = {(0, 0, 0)}
    for _ in range(27*n*n + 1):
        nxt = set(cells)
        for (target, letter), (sources, out) in table["routes"]:
            for a in range(n):
                for b in range(n):
                    if any((source, a, b) in cells for source in sources):
                        nxt.add((target, delta[a][letter], delta[b][out]))
        if nxt == cells:
            return [list(c) for c in sorted(cells)]
        cells = nxt
    raise AssertionError("Finite synchronous bound exceeded")

class FakePool:
    def __init__(self, items):
        self.obj2id = dict(items)
        self.top = max(self.obj2id.values())
        self.allocation_calls = 0
    def id(self, *args, **kwargs):
        self.allocation_calls += 1
        raise AssertionError("ID allocation attempted")
class FakeLearner:
    def __init__(self, items):
        self.k, self.seed = 36, 196
        self.ids = FakePool(items)
        self.cnf = [[-1, 2]]
        self.append_calls = self.d_calls = 0
        for flag in FLAGS:
            setattr(self, flag, True)
    def d(self, *args, **kwargs):
        self.d_calls += 1
        raise AssertionError("Native learner.d attempted")
    def clause(self, *args, **kwargs):
        self.append_calls += 1
        raise AssertionError("Clause append attempted")
def snapshot(learner):
    return (tuple(learner.ids.obj2id.items()), learner.ids.top,
            tuple(tuple(c) for c in learner.cnf),
            tuple((name, hasattr(learner, name), getattr(learner, name, None)) for name in MARKERS))
def unchanged(learner, before):
    need(snapshot(learner) == before, "Pool, clauses or markers mutated")
    need(learner.ids.allocation_calls == learner.append_calls == learner.d_calls == 0,
         "Forbidden fixture method called")

def run(directory, table_path):
    adapter, table, source_before = load_subjects(directory, table_path)
    reps = tuple(table["representatives"])
    need(len(reps) == 27 and reps == tuple(sorted(set(adapter.REPRESENTATIVES))),
         "Exact canonical representatives")
    for i in range(45):
        need(adapter.route.native_index(native_state(i)) == i, "Native tuple inverse")
    cases, calls = [], {"prepare": 0, "producer": 0, "frozen_append_refusal": 0}
    def produce(delta):
        calls["producer"] += 1
        return adapter.propose_closed_cells(delta, table_path)
    for n, mode in ((1, 0), (2, 1), (3, 1), (3, 2)):
        delta = [[0 if mode == 0 else (mode*a + letter + mode) % n
                  for letter in range(19)] for a in range(n)]
        need(produce(delta) == independent_fixed_point(delta, table),
             "Independent finite closure comparison")
        cases.append("producer_synchronous_N" + str(n) + "_mode" + str(mode))
    keys = [("d", a, l, b) for a in range(36) for l in range(19) for b in range(36)]
    keys += [("Rc", a, b, native_state(i)) for i in reps for a in range(36) for b in range(36)]
    items = tuple((key, j + 1) for j, key in enumerate(keys))
    pool = dict(items)
    need(len(pool) == 59616, "Fresh complete d/Rc domain")
    delta = [[0]*19 for _ in range(36)]
    pivot = [1, 35, 34]
    pivot_key = ("Rc", 35, 34, native_state(1))
    pivot_id = pool[pivot_key]
    cells = produce(delta)
    model = [value if (key[0] == "d" and key[3] == 0) or key == pivot_key else -value
             for key, value in items]
    base = dict(closure_record=adapter.route.narrow.expected_profile_record(36),
                reference_delta=delta, pivot=pivot, closed_cells=cells,
                reference_model=model)
    def fresh():
        return FakeLearner(items), json.loads(json.dumps(base))
    def prepare(learner, kwargs, path=table_path):
        calls["prepare"] += 1
        before = snapshot(learner)
        try:
            return adapter.prepare_compact_transition_clause(learner, path, **kwargs)
        finally:
            unchanged(learner, before)
    def reject(name, edit, expected):
        learner, kwargs = fresh()
        edit(learner, kwargs)
        try:
            prepare(learner, kwargs)
        except ValueError as exc:
            need(expected in str(exc), "Wrong refusal in " + name + ": " + str(exc))
        else:
            raise AssertionError("Unexpected acceptance: " + name)
        cases.append(name)

    learner, kwargs = fresh()
    prepared = prepare(learner, kwargs)
    selected_keys = [pivot_key] + [("d", a, l, 0) for a in range(36) for l in range(19)]
    selected_ids = [pool[key] for key in selected_keys]
    need(prepared["clause"] == [-value for value in selected_ids], "Exact negative-ID order")
    need(prepared["key_id_bindings"] == [[list(k), pool[k]] for k in selected_keys],
         "Exact asymmetric native key binding")
    need(len(prepared["clause"]) == 685 and len(set(selected_ids)) == 685, "Exact 685 literals")
    need(prepared["new_variables"] == 0 and prepared["adapter_emission_calls"] == 0,
         "Pure existing-ID construction")
    need(prepared["native_enablement"] is None and prepared["Lean_acceptance"] is None and
         prepared["full_cnf_equivalence"] is False and prepared["solver_model_accepted"] is False,
         "No invented acceptance")
    need(prepared["finite_certificate_checked"] is True and
         prepared["supplied_signed_assignment_falsifies_clause"] is True, "Checked certificate")
    values = {abs(x): x > 0 for x in model}
    selected_values = [values[i] for i in selected_ids]
    need(all(selected_values), "Reference falsifies all negative literals")
    for j in range(685):
        flipped = selected_values.copy()
        flipped[j] = False
        need(any(not value for value in flipped), "Each selected-bit flip satisfies clause")
    cases += ["exact685_existing_ID_order", "asymmetric_native_pivot_binding",
              "reference_falsity_and_each_single_bit_flip", "read_only_no_acceptance_claim"]
    learner, kwargs = fresh()
    kwargs["closed_cells"] = [[i, a, b] for i in reps for a in range(36)
                             for b in range(36) if [i, a, b] != pivot]
    superset = prepare(learner, kwargs)
    need(superset["certificate_cells"] == 27*36*36-1, "Closed superset accepted")
    need(superset["clause"] == prepared["clause"], "Certificate choice preserves fixed clause")
    cases.append("closed_nonleast_superset_accepted")
    for flag in FLAGS:
        for bad in (False, 1):
            reject("flag_" + flag + "_" + repr(bad),
                   lambda l, k, f=flag, v=bad: setattr(l, f, v), "inherited native block")
    for marker in MARKERS:
        for bad in (True, 0, None):
            reject("marker_" + marker + "_" + repr(bad),
                   lambda l, k, f=marker, v=bad: setattr(l, f, v), "already started")
    reject("wrong_N", lambda l, k: setattr(l, "k", 35), "fixed to original N36")
    reject("bool_N", lambda l, k: setattr(l, "k", True), "fixed to original N36")
    reject("wrong_seed", lambda l, k: setattr(l, "seed", 197), "unchanged decimal196")
    reject("closure_record_extra", lambda l, k: k["closure_record"].update(extra=1),
           "full incoming-profile record differs")
    first = ("d", 0, 0, 0)
    second = ("d", 0, 0, 1)
    reject("missing_d", lambda l, k: l.ids.obj2id.pop(first), "Incomplete original")
    reject("missing_Rc", lambda l, k: l.ids.obj2id.pop(pivot_key), "Incomplete original")
    def add_outside(l, k):
        l.ids.top += 1
        l.ids.obj2id[("d", 36, 0, 0)] = l.ids.top
    reject("outside_d_key", add_outside, "Malformed transition key")
    def bool_key(l, k):
        value = l.ids.obj2id.pop(first)
        l.ids.obj2id[("d", False, 0, 0)] = value
    reject("bool_d_coordinate", bool_key, "Malformed transition key")
    def noncanonical_key(l, k):
        value = l.ids.obj2id.pop(pivot_key)
        l.ids.obj2id[("Rc", 35, 34, native_state(14))] = value
    reject("noncanonical_Rc", noncanonical_key, "canonical native tuple")
    for bad in (0, -1, True, 1.5):
        reject("invalid_ID_" + repr(bad),
               lambda l, k, v=bad: l.ids.obj2id.__setitem__(first, v), "distinct positive")
    reject("duplicate_ID", lambda l, k: l.ids.obj2id.__setitem__(first, l.ids.obj2id[second]),
           "distinct positive")
    reject("top_too_small", lambda l, k: setattr(l.ids, "top", 1), "distinct positive")
    def swap_pivot_ids(l, k):
        other = ("Rc", 34, 35, native_state(1))
        l.ids.obj2id[pivot_key], l.ids.obj2id[other] = l.ids.obj2id[other], l.ids.obj2id[pivot_key]
    reject("asymmetric_pivot_ID_swap_fixed_model", swap_pivot_ids, "does not make the pivot true")

    reject("short_reference_row", lambda l, k: k["reference_delta"][0].pop(), "transition domain")
    reject("bool_reference_successor", lambda l, k: k["reference_delta"][0].__setitem__(0, False),
           "transition domain")
    reject("noncanonical_pivot", lambda l, k: k.__setitem__("pivot", [14, 35, 34]), "canonical")
    reject("bool_pivot", lambda l, k: k.__setitem__("pivot", [1, True, 34]), "canonical")
    reject("empty_certificate", lambda l, k: k.__setitem__("closed_cells", []), "Finite certificate")
    reject("duplicate_certificate", lambda l, k: k["closed_cells"].append(k["closed_cells"][0]),
           "sorted and unique")
    reject("unsorted_certificate", lambda l, k: k["closed_cells"].reverse(), "sorted and unique")
    reject("missing_seed", lambda l, k: k["closed_cells"].remove([0, 0, 0]), "INIT seed")
    def include_pivot(l, k):
        k["closed_cells"] = sorted(k["closed_cells"] + [k["pivot"]])
    reject("pivot_inside_certificate", include_pivot, "inside the certificate")
    need(len(cells) > 1, "Nontrivial closed-certificate fixture")
    missing = next(c for c in cells if c != [0, 0, 0])
    reject("omitted_actual_successor", lambda l, k: k["closed_cells"].remove(missing),
           "actual canonical native successor")
    def remove_model_id(k, value):
        k["reference_model"] = [x for x in k["reference_model"] if abs(x) != value]
    def change_model(k, value, truth):
        k["reference_model"] = [(value if truth else -value) if abs(x) == value else x
                                for x in k["reference_model"]]
    reject("missing_transition_assignment", lambda l, k: remove_model_id(k, pool[first]),
           "omits an original transition")
    reject("repeated_assignment", lambda l, k: k["reference_model"].append(k["reference_model"][0]),
           "repeats a variable")
    reject("zero_assignment_literal", lambda l, k: k["reference_model"].__setitem__(0, 0),
           "invalid literal")
    reject("no_true_successor", lambda l, k: change_model(k, pool[first], False),
           "not exactly the supplied one-hot")
    reject("two_true_successors", lambda l, k: change_model(k, pool[second], True),
           "not exactly the supplied one-hot")
    reject("missing_pivot_assignment", lambda l, k: remove_model_id(k, pivot_id),
           "does not make the pivot true")
    reject("false_pivot_assignment", lambda l, k: change_model(k, pivot_id, False),
           "does not make the pivot true")
    def delta_model_disagreement(l, k):
        k["reference_delta"] = [[1]*19 for _ in range(36)]
        k["closed_cells"] = produce(k["reference_delta"])
    reject("delta_model_disagreement", delta_model_disagreement, "not exactly the supplied one-hot")
    with tempfile.TemporaryDirectory(prefix="p196-new-compact-fixture-") as temporary:
        temp = Path(temporary)
        original_table = Path(table_path).read_bytes()
        bad = temp / "wrong_table.json"
        bad.write_bytes(b"x" + original_table[1:])
        link = temp / "table_link.json"
        link.symlink_to(Path(table_path).resolve())
        for label, path, reason in (("table_hash", bad, "route bytes differ"),
                                    ("table_symlink", link, "absent or different")):
            learner, kwargs = fresh()
            try:
                prepare(learner, kwargs, path)
            except ValueError as exc:
                need(reason in str(exc), "Exact table refusal")
            else:
                raise AssertionError("Bad table accepted")
            cases.append(label)
        for label, module in (("route", adapter.route), ("profile", adapter.route.profile),
                               ("narrow", adapter.route.narrow)):
            original_file = module.__file__
            altered = temp / (label + "_altered.py")
            altered.write_bytes(Path(original_file).read_bytes() + b"\n")
            try:
                module.__file__ = str(altered)
                learner, kwargs = fresh()
                try:
                    prepare(learner, kwargs)
                except ValueError as exc:
                    need("original key/record helper changed" in str(exc), "Exact helper refusal")
                else:
                    raise AssertionError("Altered helper locator accepted")
            finally:
                module.__file__ = original_file
            cases.append("retained_" + label + "_hash")
    calls["frozen_append_refusal"] += 1
    try:
        adapter.append_compact_transition_clause_once(None, None, closure_record=None,
            reference_delta=None, pivot=None, closed_cells=None, reference_model=None)
    except ValueError as exc:
        need("UNBOUND" in str(exc), "Frozen append gate refusal")
    else:
        raise AssertionError("Frozen append gate accepted")
    cases.append("unbound_append_refuses_before_argument_access")
    for name, before in source_before.items():
        need((Path(directory)/(name + ".py")).read_bytes() == before, "Source bytes unchanged")
    need(sha(Path(table_path).read_bytes()) == TABLE_SHA and adapter.NATIVE_ENABLEMENT is None,
         "Table and gate unchanged")
    return {
        "schema": "p196-new-compact-numeric-fixture-controls-v1",
        "status": "PASS_NEW_COMPACT_ADAPTER_FIXTURE_CONTROLS_ONLY",
        "control_source_sha256": sha(Path(__file__).read_bytes()),
        "source_pins": PINS, "table_sha256": TABLE_SHA,
        "case_count": len(cases), "passed_cases": cases, "subject_calls": calls,
        "independent_finite_fixtures": 4, "selected_bit_flip_cases": 685,
        "fixture_pool_keys": 59616, "prepared_clause_literals": 685,
        "closed_superset_cells": 34991, "existing_source_bytes_unchanged": True,
        "unused_parent_imports": ["inactive_tail_adapter", "reachable_cutoff_adapter"],
        "temporary_exercised_module_file_locator_overrides_restored": 3,
        "native_learner_imports": 0, "native_census_calls": 0,
        "solver_calls": 0, "old_control_calls": 0, "compiler_calls": 0, "proof_calls": 0,
        "adapter_emissions": 0, "native_enablement": None,
        "full_cnf_equivalence": False, "Lean_acceptance": None, "P196": "UNRESOLVED",
    }

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--subjects", required=True)
    parser.add_argument("--table", required=True)
    args = parser.parse_args()
    print(json.dumps(run(args.subjects, args.table), indent=2, sort_keys=True))
if __name__ == "__main__":
    main()
