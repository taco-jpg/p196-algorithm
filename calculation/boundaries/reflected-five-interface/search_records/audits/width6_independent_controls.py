#!/usr/bin/env python3
"""Verify the saved width-six rejection certificate with integer arithmetic.

This checks recorded failure traces, ranks, reasons, and survivor masks. It does
not run SAT or construct a higher-column graph. The fourteen traces originally
rejected by a guard are continued without that guard through the same seven
physical steps, matching the stronger predicate in the companion Lean source.
"""
import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def check_row(row, phase, target, port, with_guard=True):
    """Normalize via two whole integers; do not reuse the source's carry loop."""
    assert len(row) == 6 and all(0 <= value < 19 for value in row)
    if row[0] == 0:
        return None, "root_positivity"
    lower = sum(value * 10**i for i, value in enumerate(row))
    upper = sum(value * 10**(5-i) for i, value in enumerate(row)) + port["high"][phase]
    low_digits = [(lower // 10**i) % 10 for i in range(6)]
    high_digits = [(upper // 10**(5-i)) % 10 for i in range(6)]
    growth = int(target["clock"][phase])
    if lower // 10**6 != port["low"][phase]:
        return None, "low_endpoint"
    if upper // 10**6 != growth:
        return None, "true_overflow"
    if growth and high_digits[-1] != port["lag"][phase]:
        return None, "growth_lag"
    if with_guard and target["rows"][phase]["needs_exterior_guard"] and max(row) < 10:
        return None, "nongrowth_guard"
    partners = [1] + high_digits[:-1] if growth else high_digits
    daughter = [a + b for a, b in zip(low_digits, partners)]
    assert all(0 <= value < 19 for value in daughter)
    return daughter, None


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--frontier-dir", type=Path,
                        default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    frontier = args.frontier_dir.resolve()
    target_dir = frontier if (frontier / "target.json").exists() else frontier.parent / "u5_candidate"
    data_path = frontier / "u5_width6_certificate.json"
    data = json.loads(data_path.read_text())
    target = json.loads((target_dir / "target.json").read_text())
    cuts = json.loads((frontier / "u5_cut_interfaces.json").read_text())
    assert sha(data_path) == "9cf5a3074768133e76ebba283702bad254adc4e8e0ee7df6bf0b5b66fe1ca5f5"
    assert data["source_sha256"] == sha(frontier / "u5_width6_certificate.py")
    assert data["normalization_source_sha256"] == sha(target_dir / "u5_table.py")
    assert data["target_sha256"] == sha(target_dir / "target.json")
    assert data["f3_sha256"] == sha(frontier / "u5_f3_graph.json")
    assert data["interfaces_sha256"] == hashlib.sha256(json.dumps(cuts, sort_keys=True).encode()).hexdigest()
    assert data["start_phase"] == 80 and data["max_phases"] == target["period"] == 124
    assert len(data["records"]) == 5 and data["total_seeds"] == 34295
    assert data["all_physically_rejected"] and data["shortest_common_horizon"] == 7
    reports = []
    calls = 0
    guard_extensions = []
    for cut, record in enumerate(data["records"]):
        port = cuts["interfaces"][cut]
        assert record["cut"] == cut and record["seeds"] == 19**3
        assert record["start_phase"] == 80
        rank = record["failure_rank"]
        reason = record["failure_reason"]
        assert len(rank) == len(reason) == 19**3
        assert all(1 <= value <= 7 for value in rank)
        assert max(rank) == record["steps_checked"] == record["shortest_rejection_horizon"]
        masks = list(map(lambda value: int(value, 16), record["survivor_masks_hex"]))
        assert len(masks) == len(record["counts"]) == max(rank) + 1
        for offset, mask in enumerate(masks):
            assert mask == sum(1 << seed for seed in range(19**3) if rank[seed] > offset)
            assert mask.bit_count() == record["counts"][offset]
        guard_free_rank = list(rank)
        for seed in range(19**3):
            a, b, c = seed % 19, (seed // 19) % 19, seed // 361
            assert a + 19*b + 361*c == seed and 0 <= c < 19
            row = [9, 9, 9, a, b, c]
            for step in range(1, rank[seed] + 1):
                phase = (80 + step - 1) % 124
                daughter, observed = check_row(row, phase, target, port)
                calls += 1
                if step < rank[seed]:
                    assert observed is None, (cut, seed, step)
                    row = daughter
                else:
                    assert observed == reason[seed], (cut, seed, step, observed)
            if reason[seed] == "nongrowth_guard":
                found = None
                for step in range(rank[seed], 8):
                    phase = (80 + step - 1) % 124
                    row, physical_reason = check_row(row, phase, target, port, with_guard=False)
                    calls += 1
                    if physical_reason is not None:
                        found = step
                        break
                assert found is not None, (cut, seed)
                guard_free_rank[seed] = found
                guard_extensions.append({"cut": cut, "seed": seed,
                                         "guard_rejection_step": rank[seed],
                                         "physical_rejection_step": found,
                                         "physical_reason": physical_reason})
        for step, phase_record in enumerate(record["phases"], 1):
            assert phase_record == {
                "phase": (80 + step - 1) % 124,
                "horizon": step,
                "entrants": sum(value >= step for value in rank),
                "survivors": sum(value > step for value in rank),
                "rejection_reasons": dict(Counter(reason[seed] for seed in range(19**3) if rank[seed] == step)),
            }
        assert record["all_physically_rejected"]
        assert record["surviving_terminal_rows"] == record["cyclic_return_seeds"] == record["cyclic_return_mismatch"] == []
        reports.append({"cut": cut, "saved_guarded_counts": record["counts"],
                        "saved_guarded_horizon": max(rank),
                        "guard_free_horizon": max(guard_free_rank),
                        "guard_free_counts": [sum(value > offset for value in guard_free_rank)
                                              for offset in range(8)]})
    assert len(guard_extensions) == 14
    print(json.dumps({"result": "PASS", "seeds_checked": 34295,
                      "whole_integer_normalizations": calls,
                      "original_guard_rejections_continued": guard_extensions,
                      "cuts": reports,
                      "scope": "Verification of saved width-six certificate only; no new SAT/graph/search scope."}, indent=2))


if __name__ == "__main__":
    main()
