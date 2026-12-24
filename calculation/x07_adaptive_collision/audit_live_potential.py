"""Finite independent audit of the proposed singleton live-potential step.

This is computational evidence only, not a Lean verification receipt.
It enumerates every Admissible folded word of widths 3..8 with the chosen
internal singleton equal to zero, respecting symmetry and center parity.
The output is computed by direct carry normalization and refolding.
"""
from collections import defaultdict
from itertools import product
import json
from pathlib import Path


def potential(p):
    return 0 if p <= 1 else 1 if p <= 3 else 2 if p <= 7 else 3


def lower(p):
    return 4 if p == 1 else 3 if p == 2 else 2 if p in (3, 4, 5) else 1 if 6 <= p <= 10 else 0


def main():
    counts = defaultdict(int)
    minima = {}
    examples = {}
    failures = []
    normalization_failures = []
    tested = 0
    for width in range(3, 9):
        half = (width + 1) // 2
        for lo in range(1, width - 1):
            hi = lo + 1
            zero_index = min(lo, width - 1 - lo)
            ranges = []
            for i in range(half):
                ranges.append([0] if i == zero_index else
                              range(1, 19) if i == 0 else
                              range(0, 19, 2) if i == width - 1 - i else
                              range(19))
            for left_half in product(*ranges):
                q = [left_half[min(i, width - 1 - i)] for i in range(width)]
                carries = [0]
                digits = []
                for value in q:
                    total = value + carries[-1]
                    digits.append(total % 10)
                    carries.append(total // 10)
                terminal = carries[-1]
                if terminal:
                    digits.append(terminal)
                next_width = len(digits)
                q_next = [digits[i] + digits[-1 - i] for i in range(next_width)]
                entry_left = carries[lo]
                entry_right = carries[width - hi]
                next_lo = lo + (entry_left if terminal == 0 else 1)
                next_hi = hi - (entry_right if terminal == 0 else 0)
                old_live = potential(q[lo - 1]) + potential(q[hi])
                next_live = (potential(q_next[next_lo - 1]) + potential(q_next[next_hi])
                             if next_lo < next_hi else 0)
                next_gap = max(next_hi - next_lo, 0)
                lhs = 4 + next_live
                rhs = 4 * next_gap + old_live + 2 + 2 * terminal
                key = f"g{terminal}:entries{entry_left}{entry_right}"
                tested += 1
                counts[key] += 1
                slack = rhs - lhs
                if key not in minima or slack < minima[key]:
                    minima[key] = slack
                    examples[key] = {"width": width, "lo": lo, "q": q,
                                     "q_next": q_next, "next_bounds": [next_lo, next_hi]}
                if slack < 0:
                    failures.append(examples[key])
                if terminal == 0 and entry_left == entry_right == 0:
                    expected_left = 2 * q[lo - 1] + carries[lo - 1]
                    expected_right = 2 * q[hi] + carries[width - hi - 1]
                    if (q_next[next_lo - 1], q_next[next_hi]) != (expected_left, expected_right):
                        normalization_failures.append(examples[key])
                # Independent check of the combined one-step width charge.
                charge_lhs = 4 + next_live + 2 * lower(q_next[0]) + 10 * width
                charge_rhs = 4 * next_gap + old_live + 2 * lower(q[0]) + 10 * next_width
                if charge_lhs > charge_rhs:
                    failures.append({"combined_width_charge": examples[key]})
    result = {
        "status": "COMPUTATIONAL_AUDIT_NOT_LEAN_VERIFIED",
        "scope": "All admissible folded words of widths 3..8 with each internal chosen singleton zero",
        "rows_tested": tested,
        "branch_counts": dict(sorted(counts.items())),
        "minimum_live_step_slack": dict(sorted(minima.items())),
        "examples_attaining_minima": examples,
        "live_or_width_charge_failures": failures,
        "zero_entry_singleton_front_formula_failures": normalization_failures,
        "return_arithmetic": {
            "initial": "ell=r-8, liveS=3, lower=1, L=2r+10",
            "target": "ell=0, liveS=0, lower=4, L=2s+4",
            "substituted": "24r+76 <= 20s+45",
            "reduced": "24r+31 <= 20s",
            "integer_rounded": "6r+8 <= 5s"
        }
    }
    path = Path(__file__).with_name("audit_live_potential.json")
    path.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({k: v for k, v in result.items() if k != "examples_attaining_minima"}, indent=2))


if __name__ == "__main__":
    main()
