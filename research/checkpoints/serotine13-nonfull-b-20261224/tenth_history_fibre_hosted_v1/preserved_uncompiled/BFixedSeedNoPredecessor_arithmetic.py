"""Outer-pair digit/carry inversion for exactly two saved integers.

This performs no coefficient-fibre search or graph census. Every positive
ordinary predecessor has output width L or L+1. Each fixed target already
fails the necessary equations in its first mirrored pair.
"""
from pathlib import Path
import hashlib
import json

TARGETS = (3391995599996000070007, 9991995599996000070931)


def fixed_outer_inverse(target):
    digits = [int(c) for c in str(target)[::-1]]
    width, units, leading = len(digits), digits[0], digits[-1]
    assert width == 22
    assert units == target % 10
    assert leading == target // 10 ** (width - 1)
    cases = []
    for low_out in (0, 1):
        for high_in in (0, 1):
            low_sum = units + 10 * low_out
            high_sum = leading - high_in
            cases.append({
                "low_carry_out": low_out,
                "high_carry_in": high_in,
                "pair_sum_from_low_digit": low_sum,
                "pair_sum_from_high_digit": high_sum,
                "within_column_sum_range": 1 <= low_sum <= 18,
                "same_pair_sum": low_sum == high_sum,
            })
    compatible = [c for c in cases if c["within_column_sum_range"]
                  and c["same_pair_sum"]]
    assert not compatible
    assert leading != 1
    return {
        "target": str(target), "target_width": width,
        "units_digit": units, "leading_digit": leading,
        "zero_input_excluded": target != 0,
        "possible_positive_source_widths": [width - 1, width],
        "overflow_source": {
            "width": width - 1,
            "forced_final_carry": leading,
            "required_final_carry": 1,
            "compatible": leading == 1,
        },
        "nongrowth_source": {
            "width": width, "final_carry": 0,
            "complete_outer_carry_cases": cases,
            "compatible_outer_cases": compatible,
        },
        "ordinary_predecessor_obstruction": "Every possible source width fails its outer pair.",
        "W3_lookup_needed": False,
    }


def main():
    here = Path(__file__).resolve().parent
    source = here / "BFixedSeedNoPredecessor.lean.txt"
    result = {
        "status": "EXACT_FIXED_INTEGER_OUTER_CARRY_CHECK_PENDING_LEAN",
        "targets": [fixed_outer_inverse(n) for n in TARGETS],
        "target_count": 2,
        "positive_input_width_exhaustiveness": "The accepted canonical-next split gives width L or L+1.",
        "Lean_source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
        "script_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        "new_graph_census": False,
        "coefficient_fibre_search": False,
        "other_integers_inverted": False,
        "native_processes_started": 0,
        "P196_resolution_claimed": False,
        "scope_limit": "Only the two literal ordinary seeds are excluded; their full coefficient fibres are not excluded.",
    }
    out = here / "BFixedSeedNoPredecessor_arithmetic.json"
    if out.exists():
        raise RuntimeError("Preserve existing arithmetic evidence")
    out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"target_count": 2, "compatible_outer_cases": [0, 0],
                      "Lean_verification": "pending"}))


if __name__ == "__main__":
    main()
