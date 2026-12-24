"""Evaluate exactly the prescribed width34 predecessor; no seed search."""
from pathlib import Path
import hashlib
import json
import sys


def digits(n):
    return [int(c) for c in str(n)[::-1]]


def paired(ds):
    return [ds[i] + ds[len(ds) - 1 - i] for i in range(len(ds))]


def reverse10(n):
    return int(str(n)[::-1])


def step(n):
    return n + reverse10(n)


def carries(q):
    result = [0]
    for x in q:
        result.append((x + result[-1]) // 10)
    return result


def main():
    half = [5, 8, 15, 8] * 4 + [8]
    differences = []
    odd_seen = 0
    for q in half:
        if q % 2:
            differences.append(1 if odd_seen < 4 else -1)
            odd_seen += 1
        else:
            differences.append(0)
    ds = [0] * 34
    for i, (q, difference) in enumerate(zip(half, differences)):
        ds[i] = (q + difference) // 2
        ds[33 - i] = (q - difference) // 2
    seed = sum(d * 10 ** i for i, d in enumerate(ds))
    values = [seed]
    for _ in range(5):
        values.append(step(values[-1]))

    reference = 196
    reference_values = []
    for clock in range(125):
        if clock >= 119:
            reference_values.append(reference)
        if clock < 124:
            reference = step(reference)

    expected_widths = [34, 34, 35, 35, 35, 35]
    expected_clock = [0, 1, 0, 0, 0]
    expected_residues = [44, 88, 77, 55, 11, 22]
    expected_entry_word = [10, 17] * 8 + [16, 16] + [17, 10] * 8
    expected_postgrowth_frame = [1] + [9] * 15 + [15, 14, 15] + [9] * 15 + [1]
    states = []
    for k, n in enumerate(values):
        nds = digits(n)
        q = paired(nds)
        canonical = (
            len(nds) > 0
            and all(0 <= d <= 9 for d in nds)
            and nds[-1] > 0
            and sum(d * 10 ** i for i, d in enumerate(nds)) == n
        )
        states.append({
            "stage": k,
            "value_decimal": str(n),
            "reverse_decimal": str(reverse10(n)),
            "digits_little_endian": nds,
            "width": len(nds),
            "canonical_digit_checks": canonical,
            "full_pair_word": q,
            "outgoing_carries": carries(q) if k < 5 else None,
            "outgoing_terminal_carry": carries(q)[-1] if k < 5 else None,
            "palindrome": n == reverse10(n),
            "mod99": n % 99,
            "mod11": n % 11,
            "mod9": n % 9,
            "comparison_clock": 119 + k,
            "actual196_value_decimal": str(reference_values[k]),
            "actual196_mod99": reference_values[k] % 99,
            "actual196_mod11": reference_values[k] % 11,
            "actual196_mod9": reference_values[k] % 9,
            "lower_width_lhs": 119 + k + 11,
            "lower_width_rhs": 4 * len(nds),
            "upper_width_lhs": 2 * len(nds),
            "upper_width_rhs": 119 + k + 7,
        })

    checks = {
        "one_prescribed_construction": len(half) == 17 and odd_seen == 8,
        "exact_constructed_digits": digits(seed) == ds,
        "initial_full_pair_word": states[0]["full_pair_word"] == half + half[::-1],
        "initial_mod11_zero": seed % 11 == 0,
        "all_canonical": all(s["canonical_digit_checks"] for s in states),
        "exact_widths": [s["width"] for s in states] == expected_widths,
        "exact_01000_carry_clock": [s["outgoing_terminal_carry"] for s in states[:-1]] == expected_clock,
        "entry_full_pair_word": states[1]["full_pair_word"] == expected_entry_word,
        "postgrowth_full_frame": states[2]["full_pair_word"] == expected_postgrowth_frame,
        "first_palindrome_at_five_including_zero": [s["palindrome"] for s in states] == [False] * 5 + [True],
        "exact_residue_table": [s["mod99"] for s in states] == expected_residues,
        "same_actual196_mod99_phase": all(s["mod99"] == s["actual196_mod99"] for s in states),
        "all_mod11_zero": all(s["mod11"] == 0 for s in states),
        "same_actual196_mod11_phase": all(s["mod11"] == s["actual196_mod11"] for s in states),
        "same_actual196_mod9_phase": all(s["mod9"] == s["actual196_mod9"] for s in states),
        "both_coarse_width_bounds": all(
            s["lower_width_lhs"] <= s["lower_width_rhs"]
            and s["upper_width_lhs"] <= s["upper_width_rhs"] for s in states
        ),
        "genuine_positive_predecessor": seed > 0 and step(seed) == values[1],
    }
    result = {
        "schema": "p196-one-prescribed-original1000-predecessor-arithmetic-v1",
        "status": "ALL_PRESCRIBED_CHECKS_PASSED" if all(checks.values()) else "PRESCRIBED_CHECK_FAILED",
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "construction_count": 1,
        "seed_census_performed": False,
        "half_pair_coefficients": half,
        "half_pair_differences": differences,
        "constructed_digits_little_endian": ds,
        "seed_decimal": str(seed),
        "entry_decimal": str(values[1]),
        "expected_widths": expected_widths,
        "expected_terminal_carries": expected_clock,
        "expected_mod99": expected_residues,
        "expected_entry_full_pair_word": expected_entry_word,
        "expected_postgrowth_full_frame": expected_postgrowth_frame,
        "states": states,
        "checks": checks,
        "verification_scope": "Python arithmetic only; no Lean compilation, kernel replay, or imported audit. No actual196 occurrence or conjecture verdict.",
    }
    output = Path(__file__).with_suffix(".json")
    with output.open("x") as stream:
        json.dump(result, stream, indent=2)
        stream.write("\n")
    print(json.dumps({
        "status": result["status"],
        "seed": str(seed),
        "trace": [str(n) for n in values],
        "widths": [s["width"] for s in states],
        "clock": [s["outgoing_terminal_carry"] for s in states[:-1]],
        "residues": [s["mod99"] for s in states],
        "failed_checks": [name for name, passed in checks.items() if not passed],
        "raw_json": str(output),
        "raw_json_sha256": hashlib.sha256(output.read_bytes()).hexdigest(),
        "script_sha256": result["script_sha256"],
    }, indent=2))
    return 0 if all(checks.values()) else 1


if __name__ == "__main__":
    sys.exit(main())
