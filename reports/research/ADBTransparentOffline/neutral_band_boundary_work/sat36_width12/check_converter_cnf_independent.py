"""Independent converter CNF controls. No solver or word census is run."""
from collections import Counter
import hashlib
import importlib.util
import itertools
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def load(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    spec.loader.exec_module(module)
    return module


def holds(clauses, truth):
    return all(any(truth[abs(x)] == (x > 0) for x in c) for c in clauses)


def select(truth, group, value):
    for i, v in enumerate(group):
        truth[v] = i == value


def reject(function):
    try:
        function()
    except (ValueError, TypeError):
        return
    raise AssertionError("invalid input accepted")


def main():
    files = [HERE / n for n in ("converter_cnf.py", "converter12_model.py",
                               "MODEL_DERIVATION.json")]
    files.append(Path(__file__))
    pins = {p.name: sha(p) for p in files}
    cnf = load("review_converter_cnf", files[0])
    model = load("review_converter_model", files[1])
    derivation = json.loads(files[2].read_text())
    original = HERE.parents[1] / derivation["source"]
    assert sha(original) == derivation["source_sha256"]
    derived = original.read_text()
    for old, new in derivation["only_replacements"]:
        assert old in derived
        derived = derived.replace(old, new)
    assert derived.encode() == files[1].read_bytes()
    assert sha(files[1]) == derivation["target_sha256"]

    counts = Counter()
    for size in (10, 19):
        group = list(range(1, size + 1))
        cs = list(cnf.exactly_one(group))
        active_sets = [()] + [(v,) for v in group]
        active_sets += list(itertools.combinations(group, 2))
        for active in active_sets:
            assert holds(cs, {v: v in active for v in group}) == (len(active) == 1)
            counts["one_hot_assignments"] += 1

    q, d, incoming, outgoing = list(range(1, 20)), list(range(20, 30)), 30, 31
    cs = list(cnf.norm_clauses(q, d, incoming, outgoing))
    assert len(cs) == 76
    for a in range(19):
        for carry in (0, 1):
            accepted = 0
            for digit in range(10):
                for quotient in (0, 1):
                    truth = {v: False for v in range(1, 32)}
                    select(truth, q, a)
                    select(truth, d, digit)
                    truth[incoming], truth[outgoing] = bool(carry), bool(quotient)
                    expected = a + carry == 10 * quotient + digit
                    assert holds(cs, truth) == expected
                    accepted += expected
                    counts["normalization_assignments"] += 1
                    counts["wrong_normalization_outputs_rejected"] += not expected
            assert accepted == 1
            counts["normalization_input_cases"] += 1

    left, right, target = list(range(1, 11)), list(range(11, 21)), list(range(21, 40))
    cs = list(cnf.sum_clauses(left, right, target))
    assert len(cs) == 100
    for a in range(10):
        for b in range(10):
            accepted = 0
            for c in range(19):
                truth = {v: False for v in range(1, 40)}
                select(truth, left, a)
                select(truth, right, b)
                select(truth, target, c)
                expected = c == a + b
                assert holds(cs, truth) == expected
                accepted += expected
                counts["sum_assignments"] += 1
                counts["wrong_sum_outputs_rejected"] += not expected
            assert accepted == 1
            counts["sum_input_pairs"] += 1

    layout = cnf.Layout(width=12, period=36)
    owners, groups = {}, {}
    for role in ("Q", "L", "H"):
        for t, row in enumerate(getattr(layout, role)):
            for i, group in enumerate(row):
                assert len(group) == (19 if role == "Q" else 10)
                groups[(role, t, i)] = group
                for a, v in enumerate(group):
                    assert v not in owners
                    owners[v] = (role, t, i, a)
    for role in ("LC", "HC"):
        for t, row in enumerate(getattr(layout, role)):
            assert len(row) == 13
            for i, v in enumerate(row):
                assert v not in owners
                owners[v] = (role, t, i)
    assert set(owners) == set(range(2, layout.variables + 1))
    assert layout.variables == 17785

    kinds, positive, negative = Counter(), Counter(), Counter()
    ports, norms, sums, borders = set(), set(), set(), set()
    edges = {t: [] for t in (0, 1, 2, 3, 35)}
    body_hash = hashlib.sha256()
    literals = 0
    for kind, clause in cnf.clauses(layout, root_head_zero=True):
        assert type(clause) is tuple and clause
        assert all(type(x) is int and 1 <= abs(x) <= layout.variables for x in clause)
        kinds[kind] += 1
        literals += len(clause)
        body_hash.update((" ".join(map(str, clause)) + " 0\n").encode())
        source_t = None
        if kind == "reserved_true":
            assert clause == (1,)
        elif kind == "construction_root_head_zero":
            assert clause == (layout.Q[0][0][0],)
        elif kind.startswith("domain_"):
            own = [owners[abs(x)] for x in clause]
            key = own[0][:3]
            assert key[0] == kind[7:] and all(o[:3] == key for o in own)
            if all(x > 0 for x in clause):
                assert tuple(groups[key]) == clause
                positive[key] += 1
            else:
                assert len(clause) == 2 and all(x < 0 for x in clause)
                assert own[0][3] < own[1][3]
                negative[key] += 1
        elif kind == "actual_port":
            assert len(clause) == 1
            role, t, i = owners[abs(clause[0])]
            source_t = t
            e = 1 if t % 2 == 0 else 0
            c = 1 if t % 4 in (0, 3) else 0
            expected = {("LC", 0): e, ("LC", 12): c,
                        ("HC", 12): 1-c, ("HC", 0): 1-e}
            assert (role, i) in expected
            assert int(clause[0] > 0) == expected[(role, i)]
            key = (t, role, i)
            assert key not in ports
            ports.add(key)
        elif kind in ("low_normalization", "high_normalization"):
            assert len(clause) == 3 and clause[0] < 0
            role, t, i, a = owners[-clause[0]]
            assert role == "Q"
            source_t = t
            side = "LC" if kind == "low_normalization" else "HC"
            digit_role = "L" if side == "LC" else "H"
            inlet_i, outlet_i = (i, i+1) if side == "LC" else (i+1, i)
            assert owners[abs(clause[1])] == (side, t, inlet_i)
            inlet = int(clause[1] < 0)
            own = owners[abs(clause[2])]
            if own[0] == digit_role:
                assert clause[2] > 0 and own[:3] == (digit_role, t, i)
                assert own[3] == (a+inlet) % 10
                output_kind = "digit"
            else:
                assert own == (side, t, outlet_i)
                assert int(clause[2] > 0) == (a+inlet) // 10
                output_kind = "carry"
            key = (side, t, i, a, inlet, output_kind)
            assert key not in norms
            norms.add(key)
        elif kind in ("unshifted_next_row", "shifted_next_row"):
            assert len(clause) == 3 and clause[0] < 0 and clause[1] < 0 and clause[2] > 0
            lr, t, i, a = owners[-clause[0]]
            hr, ht, hi, b = owners[-clause[1]]
            qr, qt, qi, c = owners[clause[2]]
            source_t = t
            assert (lr, hr, qr) == ("L", "H", "Q")
            assert ht == t and qt == (t+1) % 36 and qi == i and c == a+b
            if kind == "unshifted_next_row":
                assert t % 2 == 1 and hi == i
            else:
                assert t % 2 == 0 and 1 <= i < 12 and hi == i-1
            key = (kind, t, i, a, b)
            assert key not in sums
            sums.add(key)
        elif kind == "shifted_first_cell":
            assert len(clause) == 2 and clause[0] < 0 and clause[1] > 0
            role, t, i, a = owners[-clause[0]]
            source_t = t
            assert role == "L" and t % 2 == 0 and i == 0
            assert owners[clause[1]] == ("Q", (t+1) % 36, 0, a+9)
            key = (kind, t, a)
            assert key not in sums
            sums.add(key)
        elif kind == "appended_neutral_nine":
            assert len(clause) == 1 and clause[0] > 0
            role, t, i, digit = owners[clause[0]]
            source_t = t
            assert role == "H" and t % 2 == 0 and i == 11
            c = 1 if t % 4 in (0, 3) else 0
            assert (9+c) % 10 + digit == 9
            assert t not in borders
            borders.add(t)
        else:
            raise AssertionError("unexpected additional relation: " + kind)
        if source_t in edges:
            edges[source_t].append(clause)

    expected_counts = {
        "reserved_true": 1, "construction_root_head_zero": 1,
        "domain_Q": 36*12*(1+19*18//2),
        "domain_L": 36*12*(1+10*9//2), "domain_H": 36*12*(1+10*9//2),
        "actual_port": 36*4,
        "low_normalization": 36*12*19*2*2,
        "high_normalization": 36*12*19*2*2,
        "unshifted_next_row": 18*12*100,
        "shifted_first_cell": 18*10, "shifted_next_row": 18*11*100,
        "appended_neutral_nine": 18,
    }
    assert dict(kinds) == expected_counts
    assert sum(kinds.values()) == 221456 and literals == 564068
    for key, group in groups.items():
        assert positive[key] == 1
        assert negative[key] == len(group)*(len(group)-1)//2
    assert len(ports) == 144 and len(borders) == 18
    assert len(norms) == 36*12*19*2*2*2

    def edge_truth(t, source, target):
        truth = {v: False for v in range(1, layout.variables+1)}
        truth[1] = True
        for group in groups.values():
            truth[group[0]] = True
        for i, a in enumerate(source):
            select(truth, layout.Q[t][i], a)
        for i, a in enumerate(target):
            select(truth, layout.Q[(t+1) % 36][i], a)
        e, c = 1-t % 2, int(t % 4 in (0, 3))
        low_carries = [e]
        for i, a in enumerate(source):
            value = a + low_carries[-1]
            select(truth, layout.L[t][i], value % 10)
            low_carries.append(value // 10)
        high_carries = [0]*13
        high_carries[12] = 1-c
        for i in reversed(range(12)):
            value = source[i] + high_carries[i+1]
            select(truth, layout.H[t][i], value % 10)
            high_carries[i] = value // 10
        for ids, values in ((layout.LC[t], low_carries), (layout.HC[t], high_carries)):
            for variable, value in zip(ids, values):
                assert value in (0, 1)
                truth[variable] = bool(value)
        return truth

    fixtures = [
        (0, (0,10)+(9,)*10, (10,1,0)+(9,)*9),
        (1, (10,1,0)+(9,)*9, (0,3,1)+(9,)*9),
        (2, (0,3,1)+(9,)*9, (10,3,4,11)+(9,)*8),
        (3, (10,3,4,11)+(9,)*8, (0,7,9,2)+(9,)*8),
        (35, (10,3,4,11)+(9,)*8, (0,7,9,2)+(9,)*8),
    ]
    for t, source, target in fixtures:
        assert model.accepts_step(source, target, t)
        truth = edge_truth(t, source, target)
        assert holds(edges[t], truth)
        counts["valid_explicit_edge_fixtures"] += 1
        for i in range(12):
            bad = list(target)
            bad[i] = (bad[i]+1) % 19
            assert not model.accepts_step(source, bad, t)
            assert not holds(edges[t], edge_truth(t, source, bad))
            counts["wrong_target_fixtures_rejected"] += 1
        for variable in layout.LC[t] + layout.HC[t]:
            altered = dict(truth)
            altered[variable] = not altered[variable]
            assert not holds(edges[t], altered)
            counts["wrong_carry_fixtures_rejected"] += 1
        for group in layout.L[t] + layout.H[t]:
            selected = next(i for i, v in enumerate(group) if truth[v])
            altered = dict(truth)
            select(altered, group, (selected+1) % 10)
            assert not holds(edges[t], altered)
            counts["wrong_digit_fixtures_rejected"] += 1

    invalid_sources = [
        (0, (0,)*12, "low_exit"),
        (0, (18,)*12, "high_exit"),
        (0, (0,10)+(0,)*9+(18,), "neutral_continuation"),
        (2, (0,)*11+(8,), "neutral_continuation"),
    ]
    for t, source, reason in invalid_sources:
        selected, failure = model.successor(source, t)
        assert selected is None and failure == reason
        assert not model.accepts_step(source, (0,)*12, t)
        assert not holds(edges[t], edge_truth(t, source, (0,)*12))
        counts["invalid_physical_guard_fixtures_rejected"] += 1

    truth = edge_truth(*fixtures[0])
    assignment = [v if truth[v] else -v for v in range(1, layout.variables+1)]
    decoded = cnf.decode(assignment, layout)
    assert decoded["rows"][0] == list(fixtures[0][1])
    assert decoded["rows"][1] == list(fixtures[0][2])
    assert decoded["low_carries"][0][0] == 1 and decoded["high_carries"][0][-1] == 0
    assert model.validate_cycle(decoded["rows"], 12)[0] is False
    bad_assignments = [
        assignment[:-1], [assignment[0]]+assignment[:-1],
        [0]+assignment[1:], [-1]+assignment[1:],
        [layout.variables+1]+assignment[1:],
        [True]+assignment[1:], [1.0]+assignment[1:],
    ]
    for active in (0, 2):
        altered = dict(truth)
        for i, v in enumerate(layout.Q[0][0]):
            altered[v] = i < active
        bad_assignments.append([v if altered[v] else -v for v in range(1, layout.variables+1)])
    for bad in bad_assignments:
        reject(lambda bad=bad: cnf.decode(bad, layout))
        counts["invalid_decoder_inputs_rejected"] += 1
    for width in (True, 0, -1, 12.0):
        reject(lambda width=width: cnf.Layout(width=width))
        counts["invalid_layout_inputs_rejected"] += 1
    for period in (True, 0, 1, 2, 3, 5, 37, 36.0):
        reject(lambda period=period: cnf.Layout(period=period))
        counts["invalid_layout_inputs_rejected"] += 1

    assert pins == {p.name: sha(p) for p in files}
    report = {
        "status": "PASS_INDEPENDENT_FINITE_RELATION_AND_WIRING_CONTROLS",
        "source_pins": pins,
        "original_model_sha256": sha(original),
        "counts": dict(counts),
        "layout_variables": layout.variables,
        "layout_record_sha256": hashlib.sha256(json.dumps(layout.record(), sort_keys=True, separators=(",", ":")).encode()).hexdigest(),
        "clause_counts_by_kind": dict(kinds),
        "clause_count": sum(kinds.values()),
        "literal_count": literals,
        "raw_clause_body_sha256": body_hash.hexdigest(),
        "all36_rows_independent": True,
        "closing_edge35_targets_original_row0": True,
        "root_head_zero_scope": "explicit restricted construction class; no all-width completeness inference",
        "full_recursive_reference_model_used": True,
        "actual_cycle_candidates": 0,
        "production_solver_calls": 0,
        "native_solver_objects": 0,
        "full_word_census_roots": 0,
        "production_cnf_files_written": 0,
    }
    output = HERE / "INDEPENDENT_ENCODER_CONTROLS.json"
    output.write_text(json.dumps(report, indent=2, sort_keys=True)+"\n")
    print(json.dumps({"status": report["status"], "receipt_sha256": sha(output),
                      "source_pins": pins, "counts": dict(counts),
                      "variables": layout.variables, "clauses": report["clause_count"],
                      "body_sha256": body_hash.hexdigest()}, sort_keys=True))


if __name__ == "__main__":
    main()
