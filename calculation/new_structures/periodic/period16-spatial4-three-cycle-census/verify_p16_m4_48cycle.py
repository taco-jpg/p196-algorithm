#!/usr/bin/env python3
"""Reproduce the bounded U32 census, carry comparisons and cut-charge checks.

The original source was damaged and incomplete; its exact bytes are preserved
in history/verify_p16_m4_48cycle.py.original.bin. The surviving mathematical
helpers below are retained. This single driver extends the published recovery
entry point with a new independent carry solver, local-equation checks and
fixed-point lift controls. It does not recover the historical bigint controls
or prove the general paper lemma. See RECOVERY.md for exact coverage.
"""
import argparse
from collections import Counter
import csv
from functools import lru_cache
import hashlib
import json
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent

B = 10
M = 4
P = 16
CLOCK = tuple(t & 1 for t in range(P))


def low_carry_solutions(row):
    """Solve A[i+1]=floor((row[i]+A[i])/10) cyclically by trying A[0]."""
    m = len(row)
    sols = []
    for a0 in (0, 1):
        a = a0
        carries = [a0]
        for i in range(m):
            a = (row[i] + a) // B
            carries.append(a)
        if a == a0:
            sols.append(carries[:-1])
    return sols


def high_carry_solutions(row):
    """Solve D[i-1]=floor((row[i]+D[i])/10), cyclically, from each D[0]."""
    m = len(row)
    sols = []
    for d0 in (0, 1):
        d = [None] * m
        d[0] = d0
        carry = d0
        for j in range(m):
            i = (-j) % m
            prev = (i - 1) % m
            carry = (row[i] + carry) // B
            d[prev] = carry
        if carry == d0:
            sols.append(d)
    return sols


def phi(row, gamma):
    """Exact cyclic bulk row map, using independently solved cyclic carries."""
    row = tuple(row)
    if all(x == 9 for x in row):
        return None
    aa = low_carry_solutions(row)
    dd = high_carry_solutions(row)
    assert len(aa) == len(dd) == 1, (row, aa, dd)
    A, D = aa[0], dd[0]
    low = [(row[i] + A[i]) % B for i in range(len(row))]
    high = [(row[i] + D[i]) % B for i in range(len(row))]
    out = tuple(low[i] + (high[(i - 1) % len(row)] if gamma else high[i])
                for i in range(len(row)))
    return out, A, D


def encode(row):
    value = 0
    for x in reversed(row):
        value = value * 19 + x
    return value


def decode(value):
    row = []
    for _ in range(M):
        row.append(value % 19)
        value //= 19
    return tuple(row)


def reflection_axes(row):
    return [a for a in range(M)
            if all(row[i] == row[(a - i) % M] for i in range(M))]


def primitive_m4(row):
    return all(any(row[i] != row[(i + d) % M] for i in range(M))
               for d in (1, 2))


def enumerate_functional_graph():
    size = 19 ** M
    next_state = [-1] * size
    valid = 0
    dead = 0
    for code in range(size):
        row = decode(code)
        for gamma in CLOCK:
            result = phi(row, gamma)
            if result is None:
                break
            row = result[0]
        else:
            next_state[code] = encode(row)
            valid += 1
            continue
        dead += 1

    status = [0] * size
    pos = [-1] * size
    cycles = []
    for start in range(size):
        if status[start]:
            continue
        path = []
        cur = start
        while cur >= 0 and status[cur] == 0:
            status[cur] = 1
            pos[cur] = len(path)
            path.append(cur)
            cur = next_state[cur]
        if cur >= 0 and status[cur] == 1 and pos[cur] >= 0:
            cycles.append([decode(x) for x in path[pos[cur]:]])
        for x in path:
            status[x] = 2
            pos[x] = -1

    primitive_reflected_fixed = []
    primitive_reflected_3cycles = []
    for cycle in cycles:
        if len(cycle) == 1 and reflection_axes(cycle[0]) and primitive_m4(cycle[0]):
            primitive_reflected_fixed.append(cycle)
        if len(cycle) == 3 and any(reflection_axes(row) and primitive_m4(row) for row in cycle):
            assert all(reflection_axes(row) and primitive_m4(row) for row in cycle)
            primitive_reflected_3cycles.append(cycle)
    assert (size, valid, dead) == (130321, 128126, 2195)
    assert len(cycles) == 110
    assert Counter(map(len, cycles)) == Counter({1: 60, 3: 50})
    assert len(primitive_reflected_fixed) == 48
    assert len(primitive_reflected_3cycles) == 16
    return primitive_reflected_3cycles, primitive_reflected_fixed, (size, valid, dead, len(cycles))


def phase48(cycle):
    """Lift a 3-cycle of the 16-step map to its exact 48-phase row orbit."""
    rows = []
    row = tuple(cycle[0])
    for epoch in range(3):
        for t in range(P):
            rows.append(row)
            result = phi(row, t & 1)
            assert result is not None
            row = result[0]
        assert row == tuple(cycle[(epoch + 1) % 3])
    assert len(rows) == 48 and row == tuple(cycle[0])
    return rows


def cut_state(rows, k):
    low_carries, high_carries, ydigits = [], [], []
    for t, row in enumerate(rows):
        result = phi(row, t & 1)
        assert result is not None
        _, A, D = result
        low_carries.append(A[k])
        # H_t is the carry passed from this coefficient toward the lower side.
        high_carries.append((row[k] + D[k]) // B)
        if t & 1:
            ydigits.append((row[(k - 1) % M] + D[(k - 1) % M]) % B)
    assert len(low_carries) == len(high_carries) == 48 and len(ydigits) == 24
    return low_carries, high_carries, ydigits


def charge9(state):
    """Q(S)=sum 5nt (L_t-H_t+gamma_t Y_t) mod 9 for the 48-phase clock."""
    L, H, Y = state
    yi = 0
    q = 0
    for t in range(48):
        gamma = t & 1
        y = Y[yi] if gamma else 0
        if gamma:
            yi += 1
        q = (q + pow(5, t, 9) * (L[t] - H[t] + gamma * y)) % 9
    assert yi == 24
    return q


def tonum_lsd(digits):
    value = 0
    for digit in reversed(digits):
        value = value * 10 + digit
    return value


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def anchored_carries(row):
    """A newly implemented second solver for the documented carry recurrences.

    A coefficient below 9 forces outgoing carry 0; one above 9 forces carry 1,
    independently of the incoming bit. Start at that coefficient and propagate
    once around the four-cell ring, in each direction. The all-9 row has no such
    anchor and is excluded by the historical map.
    """
    m = len(row)
    anchor = next((i for i, x in enumerate(row) if x != 9), None)
    if anchor is None:
        return None
    forced = int(row[anchor] >= 10)
    low, high = [None] * m, [None] * m
    low[(anchor + 1) % m] = forced
    high[(anchor - 1) % m] = forced
    for offset in range(1, m):
        i = (anchor + offset) % m
        low[(i + 1) % m] = (row[i] + low[i]) // 10
        i = (anchor - offset) % m
        high[(i - 1) % m] = (row[i] + high[i]) // 10
    for i in range(m):
        require(low[(i + 1) % m] == (row[i] + low[i]) // 10,
                f"Anchored low-carry closure failed: {row}")
        require(high[(i - 1) % m] == (row[i] + high[i]) // 10,
                f"Anchored high-carry closure failed: {row}")
    return low, high


def check_carry_maps():
    checked = 0
    for code in range(19 ** 4):
        row = decode(code)
        carries = anchored_carries(row)
        if carries is None:
            require(row == (9, 9, 9, 9), "Unexpected neutral row")
            require(all(phi(row, g) is None for g in (0, 1)),
                    "The neutral row must be undefined")
            continue
        low_carry, high_carry = carries
        low_digit = [(row[i] + low_carry[i]) % 10 for i in range(4)]
        high_digit = [(row[i] + high_carry[i]) % 10 for i in range(4)]
        for gamma in (0, 1):
            output = tuple(low_digit[i] + high_digit[(i - gamma) % 4]
                           for i in range(4))
            expected = (output, low_carry, high_carry)
            require(phi(row, gamma) == expected,
                    f"Carry solvers disagree: row={row}, gamma={gamma}")
            require(all(0 <= x <= 18 for x in output), "Output leaves row space")
            checked += 1
    require(checked == 260640, f"Incomplete carry-map comparison: {checked}")
    return checked


def canonical_cycle(cycle):
    """Ignore a directed cycle's starting point, without reversing its order."""
    cycle = tuple(tuple(row) for row in cycle)
    return min(cycle[i:] + cycle[:i] for i in range(len(cycle)))


def parse_row(text):
    row = tuple(int(x) for x in text.split())
    require(len(row) == 4 and all(0 <= x <= 18 for x in row),
            f"Invalid recorded coefficient row: {text!r}")
    return row


def check_local_relations(rows):
    """Check the paper's four local equations on these finite orbit instances."""
    checked = 0
    for t, row in enumerate(rows):
        gamma = t & 1
        output, low, high = phi(row, gamma)
        require(tuple(output) == tuple(rows[(t + 1) % len(rows)]),
                f"Incorrect phase successor at phase {t}")
        for k in range(4):
            x = row[k]
            left = low[k]
            next_left = low[(k + 1) % 4]
            passed_high = (x + high[k]) // 10
            next_high = (row[(k + 1) % 4] + high[(k + 1) % 4]) // 10
            a = (x + left) % 10
            b = (x + next_high) % 10
            y = (row[(k - 1) % 4] + high[(k - 1) % 4]) % 10
            require(x + left == a + 10 * next_left, "Low-side equation failed")
            require(x + next_high == b + 10 * passed_high, "High-side equation failed")
            require(output[k] == a + gamma * y + (1 - gamma) * b,
                    "Coefficient transition equation failed")
            if gamma:
                next_y = (row[k] + high[k]) % 10
                require(next_y == b, "Overflow partner equation failed")
            checked += 1
    return checked


def check_recorded_cycles(cycles):
    with (HERE / "cycle_data.csv").open(newline="", encoding="utf-8") as handle:
        records = list(csv.DictReader(handle))
    require(len(records) == 16, "Historical CSV must contain 16 target cycles")
    require({int(r["cycle_id"]) for r in records} == set(range(16)),
            "Historical cycle IDs must be unique and cover 0..15")
    recorded = [tuple(parse_row(r[f"row{i}"]) for i in range(3)) for r in records]
    recorded_keys = [canonical_cycle(c) for c in recorded]
    require(len(set(recorded_keys)) == 16, "Duplicate directed three-cycle in CSV")
    require(set(recorded_keys) == {canonical_cycle(c) for c in cycles},
            "Historical CSV does not match the exhaustive target-cycle census")

    charges = Counter()
    local_instances = 0
    for record, cycle in zip(records, recorded):
        rows = phase48(cycle)
        local_instances += check_local_relations(rows)
        actual = tuple(charge9(cut_state(rows, k))
                       for k in range(4))
        saved = tuple(int(x) for x in record["Q_all_cuts"].split())
        require(actual == saved, f"Recorded cut charges differ for cycle {record['cycle_id']}")
        require(len(set(actual)) == 1, "Charge changes across a target's spatial cuts")
        require(actual[0] == int(record["Q_mod9"]), "Recorded summary charge differs")
        charges[actual[0]] += 1
    require(charges == Counter({3: 8, 6: 8}), f"Unexpected target charges: {charges}")
    return charges, local_instances


def main():
    global phi
    argparse.ArgumentParser(description=__doc__).parse_args()
    require(__debug__, "Run without -O: the retained helper contains essential census assertions")
    require((B, M, P) == (10, 4, 16),
            "This driver is restricted to the documented base10/p16/m4 instance")
    require(CLOCK == tuple(t & 1 for t in range(16)),
            "Historical overflow clock differs from (01)^8")

    # Reuse the retained census and phase helpers. Memoize their deterministic
    # row map over its explicitly bounded domain; do not change the helper file.
    phi = lru_cache(maxsize=2 * 19 ** 4)(phi)
    print("Checking both carry solvers on all non-neutral four-cell rows...", file=sys.stderr, flush=True)
    map_checks = check_carry_maps()
    print("Running the retained exhaustive 16-step functional-graph census...", file=sys.stderr, flush=True)
    cycles, fixed, census = enumerate_functional_graph()
    print("Checking the recorded three-cycles, local equations, and cut charges...", file=sys.stderr, flush=True)
    charges, local_instances = check_recorded_cycles(cycles)

    fixed_charges = Counter()
    for component in fixed:
        rows = phase48([component[0]] * 3)
        cuts = [charge9(cut_state(rows, k)) for k in range(4)]
        require(cuts == [0] * 4, f"Nonzero fixed-point lift charge: {component[0]}")
        fixed_charges[cuts[0]] += 1
    require(fixed_charges == Counter({0: 48}), "Incomplete fixed-point charge check")

    root = ([0] * 48, [t & 1 for t in range(48)], [1] * 24)
    require(charge9(root) == 0, "Canonical-root charge must be zero")
    inputs = {name: hashlib.sha256((HERE / name).read_bytes()).hexdigest()
              for name in ("verify_p16_m4_48cycle.py", "cycle_data.csv",
                           "history/verify_p16_m4_48cycle.py.original.bin")}
    result = {
        "status": "bounded_census_and_charge_checks_passed",
        "driver_provenance": "Extended published recovery driver using surviving historical helpers and new independent finite checks; not recovered historical code",
        "bounds": {"base": 10, "spatial_period": 4, "epoch_steps": 16,
                   "clock": "01" * 8, "target_phases": 48},
        "independent_carry_map_comparisons": map_checks,
        "census": {"starting_rows": census[0], "complete_16_step_maps": census[1],
                   "neutral_row_hits": census[2], "functional_graph_cycles": census[3],
                   "cycle_length_counts_checked_by_retained_assertions": {"1": 60, "3": 50},
                   "primitive_reflected_fixed_points": len(fixed),
                   "primitive_reflected_three_cycles": len(cycles)},
        "historical_csv_cycles_matched": 16,
        "historical_csv_fields_reproduced": ["row0", "row1", "row2", "Q_mod9", "Q_all_cuts"],
        "target_cut_checks": 64,
        "local_column_phase_instances_checked": local_instances,
        "target_charge_histogram": dict(sorted(charges.items())),
        "fixed_point_48_phase_charge_histogram": dict(sorted(fixed_charges.items())),
        "canonical_root_charge": 0,
        "historical_bigint_controls": {
            "status": "not_reproduced",
            "missing_specification": ["initial digit splitting and seed construction",
                                      "band alignment, padding, and boundary convention",
                                      "interior extraction and boundary erosion over 48 steps",
                                      "which q corresponds to the one recorded overflow stream per cycle"],
            "columns_not_reproduced": ["q20_digits", "q40_digits", "q80_digits", "q160_digits",
                                       "measured_overflow_48steps", "matches_target_g"]},
        "scope": "Finite computed checks only. The general cut-charge lemma remains a paper argument; no Lean formalization, rooted-template certificate, or Lychrel result is supplied.",
        "input_sha256": inputs,
    }
    print(json.dumps(result, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (AssertionError, OSError, ValueError, KeyError) as error:
        print(f"U32 reproduction failed: {error}", file=sys.stderr)
        sys.exit(1)
