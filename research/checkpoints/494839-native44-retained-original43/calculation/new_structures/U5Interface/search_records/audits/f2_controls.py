#!/usr/bin/env python3
"""Verify the saved U5 F2 certificate data, without generating a new search.

Reconstructed from the already executed independent audit command. This archive
step did not rerun the controls. The script checks all stored local transitions,
forward/backward masks, and all 372 witness transitions, including cyclic closure.
"""
import argparse
import hashlib
import json
from pathlib import Path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--frontier-dir", type=Path,
                        default=Path(__file__).resolve().parents[1])
    parser.add_argument("--data", type=Path)
    parser.add_argument("--source", type=Path)
    parser.add_argument("--first", type=Path)
    parser.add_argument("--target", type=Path)
    args = parser.parse_args()
    frontier = args.frontier_dir.resolve()
    target_dir = frontier if (frontier / "target.json").exists() else frontier.parent / "u5_candidate"
    data_path = args.data or frontier / "u5_f2_dp.json"
    source_path = args.source or frontier / "u5_f2_dp.py"
    first_path = args.first or target_dir / "root_first_column.json"
    target_path = args.target or target_dir / "target.json"
    data = json.loads(data_path.read_text())
    assert data["first_input_sha256"] == hashlib.sha256(first_path.read_bytes()).hexdigest()
    assert data["target_sha256"] == hashlib.sha256(target_path.read_bytes()).hexdigest()
    assert data["source_sha256"] == hashlib.sha256(source_path.read_bytes()).hexdigest()
    assert data["first"] == json.loads(first_path.read_text())["coefficients"]
    assert data["clock"] == list(map(int, json.loads(target_path.read_text())["clock"]))
    period = data["period"]
    assert period == 124

    choices_checked = 0
    for phase in range(period):
        first = data["first"][phase]
        growth = data["clock"][phase]
        next_first = data["first"][(phase + 1) % period]
        for second in range(19):
            choices = []
            for inner in (0, 1):
                low = [first % 10, (second + first // 10) % 10]
                high_second = (second + inner) % 10
                middle = (second + inner) // 10
                high_first = (first + middle) % 10
                actual_growth = (first + middle) // 10
                upper = [high_first, high_second]
                partners = [1, high_first] if actual_growth else upper
                daughter = [low[i] + partners[i] for i in range(2)]
                if actual_growth == growth and daughter[0] == next_first:
                    choices.append([daughter[1], inner])
                choices_checked += 1
            assert choices == data["carry_choices"][phase][second], (phase, second)
            expected_mask = sum(1 << y for y in {entry[0] for entry in choices})
            assert data["edges"][phase][second] == expected_mask

    maximum_mask = (1 << 19) - 1
    for seed in range(19):
        forward = data["forward"][seed]
        backward = data["backward"][seed]
        assert len(forward) == len(backward) == period + 1
        assert forward[0] == backward[period] == 1 << seed
        assert all(0 <= value <= maximum_mask for value in forward + backward)
        for phase in range(period):
            expected = 0
            for second in range(19):
                if forward[phase] >> second & 1:
                    expected |= data["edges"][phase][second]
            assert forward[phase + 1] == expected, (seed, phase, "forward")
            expected = sum(
                1 << second for second in range(19)
                if data["edges"][phase][second] & backward[phase + 1]
            )
            assert backward[phase] == expected, (seed, phase, "backward")
    closed = [
        seed for seed in range(19)
        if data["forward"][seed][period] >> seed & 1
    ]
    assert data["closed_seeds"] == closed == [1, 2, 3]
    for phase in range(period):
        domain = 0
        for seed in closed:
            domain |= data["forward"][seed][phase] & data["backward"][seed][phase]
        assert domain == data["domains"][phase]
        assert data["domain_values"][phase] == [
            second for second in range(19) if domain >> second & 1
        ]

    for witness in data["witnesses"]:
        assert witness["seed"] == witness["second"][0]
        assert len(witness["second"]) == len(witness["inner_high"]) == period
        for phase in range(period):
            coefficients = [data["first"][phase], witness["second"][phase]]
            carry = 0
            low = []
            for coefficient in coefficients:
                carry, digit = divmod(coefficient + carry, 10)
                low.append(digit)
            carry = witness["inner_high"][phase]
            high = []
            for coefficient in reversed(coefficients):
                carry, digit = divmod(coefficient + carry, 10)
                high.append(digit)
            assert carry == data["clock"][phase]
            high.reverse()
            if carry:
                high = [1] + high[:-1]
            assert [a + b for a, b in zip(low, high)] == [
                data["first"][(phase + 1) % period],
                witness["second"][(phase + 1) % period],
            ]

    print(json.dumps({
        "result": "PASS",
        "raw_local_choices_checked": choices_checked,
        "stored_forward_equalities": 19 * period,
        "stored_backward_equalities": 19 * period,
        "closed_seeds": closed,
        "phase0_domain": data["domain_values"][0],
        "singleton_phases": sum(len(values) == 1 for values in data["domain_values"]),
        "maximum_domain_size": max(map(len, data["domain_values"])),
        "witness_cycles": len(data["witnesses"]),
        "witness_phase_replays": len(data["witnesses"]) * period,
        "forbidden_coefficient_units": sum(19 - len(values) for values in data["domain_values"]),
        "scope": "Verification of already computed F2 artifact only; no F1/F3 or new search."
    }, indent=2))


if __name__ == "__main__":
    main()
