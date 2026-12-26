#!/usr/bin/env python3
"""Reproduce the 55 isolated optional-mod11 controls recorded in audit_receipt.json.

This is a reconstruction of the already executed audit command. Archiving this
file did not rerun it. It fixes all 32 coefficients and checks only the modular
CNF, not the full P196 exterior problem.
"""
import argparse
import hashlib
import json
from pathlib import Path
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--frontier-dir", type=Path,
                        default=Path(__file__).resolve().parents[1])
    parser.add_argument("--target", type=Path)
    parser.add_argument("--solver", default="cadical195")
    args = parser.parse_args()
    frontier = args.frontier_dir.resolve()
    target_path = args.target or (
        frontier / "target.json" if (frontier / "target.json").exists()
        else frontier.parent / "u5_candidate" / "target.json"
    )
    sys.path.insert(0, str(frontier))
    import u5_multicut_sat as driver
    import phase0_mod11_filter as modular
    import root_sat as base
    # The later bundle preserves the original modular-only callback under this alias.
    add_modular = getattr(modular, "add_mod11_filter", modular.add_filter)

    target = json.loads(target_path.read_text())
    cuts = driver.derive(target)
    digest = hashlib.sha256(json.dumps(cuts, sort_keys=True).encode()).hexdigest()
    assert digest == modular.EXPECTED_INTERFACES_SHA256
    checks = 0
    sat = 0
    counts = set()
    for residue in range(11):
        coefficients = [14] + [0] * 30 + [(14 - residue) % 11]
        assert len(coefficients) == 32
        assert sum((1 if i % 2 == 0 else -1) * x
                   for i, x in enumerate(coefficients)) % 11 == residue
        encoder = base.Enc(solver=args.solver)
        try:
            selector = driver.CutSelector(cuts["interfaces"])
            selector.attach(encoder)
            row = [encoder.const(19, x) for x in coefficients]
            rows = [row for _ in range(124)]
            details = add_modular(
                encoder, rows, None, None, target, selector
            )
            counts.add((details["variables_added"], details["clauses_added"]))
            for cut, expected in enumerate((9, 7, 7, 9, 1)):
                result = encoder.S.solve(assumptions=[selector.literals[cut]])
                assert result == (residue == expected), (
                    residue, cut, expected, result
                )
                checks += 1
                sat += result
        finally:
            encoder.S.delete()
    assert (checks, sat) == (55, 5)
    print(json.dumps({
        "checks": checks,
        "sat_cases": sat,
        "unsat_cases": checks - sat,
        "target_interfaces_sha256": digest,
        "fixed_row_filter_sizes": sorted(counts),
        "scope": "Only isolated fixed-coefficient modular CNF controls; no full P196 query."
    }, indent=2))


if __name__ == "__main__":
    main()
