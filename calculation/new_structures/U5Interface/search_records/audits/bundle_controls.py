#!/usr/bin/env python3
"""Reproduce the recorded combined-extension clause audit without any solver.

This reconstructs the already completed audit. Archiving it did not rerun it.
The recorder uses actual-shaped coefficient literals and the forced first
column, then inspects the added clauses and the preserved modular callback.
"""
import argparse
import ast
import json
from pathlib import Path
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--frontier-dir", type=Path,
                        default=Path(__file__).resolve().parents[1])
    parser.add_argument("--target", type=Path)
    args = parser.parse_args()
    frontier = args.frontier_dir.resolve()
    target_path = args.target or (
        frontier / "target.json" if (frontier / "target.json").exists()
        else frontier.parent / "u5_candidate" / "target.json"
    )
    sys.path.insert(0, str(frontier))
    import u5_multicut_sat as driver
    import phase0_mod11_filter as bundle

    old = ast.parse((frontier / "phase0_mod11_filter.standalone.py").read_text())
    new = ast.parse((frontier / "phase0_mod11_filter.py").read_text())
    old_function = next(x for x in old.body
                        if isinstance(x, ast.FunctionDef) and x.name == "add_filter")
    new_function = next(x for x in new.body
                        if isinstance(x, ast.FunctionDef) and x.name == "add_filter")
    assert ast.dump(old_function, include_attributes=False) == ast.dump(
        new_function, include_attributes=False
    )
    true_literal, false_literal = 10**12, -(10**12)

    class Recorder:
        def __init__(self):
            self.nv = 124 * 32 * 19
            self.nc = 0
            self.clauses = []

        def new(self, count=1):
            value = self.nv + 1
            self.nv += count
            return value

        def varlits(self, count):
            start = self.new(count)
            return list(range(start, start + count))

        def add(self, clause):
            if true_literal in clause:
                return
            output = [value for value in clause if value != false_literal]
            assert output
            self.clauses.append(output)
            self.nc += 1

        def amo(self, literals):
            for i, first in enumerate(literals):
                for second in literals[i + 1:]:
                    self.add([-first, -second])

        def const(self, count, value):
            return [true_literal if i == value else false_literal
                    for i in range(count)]

    target = json.loads(target_path.read_text())
    data = json.loads((frontier / "u5_f2_dp.json").read_text())
    cuts = driver.derive(target)
    encoder = Recorder()
    coefficients = [
        [[(phase * 32 + column) * 19 + value + 1 for value in range(19)]
         for column in range(32)]
        for phase in range(124)
    ]
    for phase in range(124):
        coefficients[phase][0] = encoder.const(19, data["first"][phase])
    selector = driver.CutSelector(cuts["interfaces"])
    selector.attach(encoder)
    old_variables, old_clauses = encoder.nv, encoder.nc
    result = bundle.add_filter(
        encoder, coefficients, None, None, target, selector
    )
    expected_units = [
        [-coefficients[phase][1][value]]
        for phase, allowed in enumerate(data["domain_values"])
        for value in range(19) if value not in allowed
    ]
    assert len(expected_units) == 1992
    assert encoder.clauses[-1992:] == expected_units
    assert encoder.nv - old_variables == 352
    assert encoder.nc - old_clauses == 10269
    assert result["extension"] == "u5_verified_constraints_v1"
    assert [part["component"] for part in result["components"]] == [
        "phase0_mod11", "second_column_domains"
    ]
    assert result["components"][0]["standalone_source_sha256"] == (
        "d92d8e66dbb09bc13149dc189832f438d170efe67dcb37ea93727c18878139ec"
    )
    assert result["components"][1]["data_sha256"] == (
        "81301d9cfd3d927d3bd5db6b16eb3d36fc42900087924300d9278dcd4c905fdd"
    )
    print(json.dumps({
        "result": "PASS",
        "unchanged_modular_function_ast": True,
        "variables_added": encoder.nv - old_variables,
        "clauses_added": encoder.nc - old_clauses,
        "modular_clauses": result["components"][0]["clauses_added"],
        "f2_unit_clauses": len(expected_units),
        "exact_f2_literal_sequence": True,
        "scope": "Clause-recording bundle audit only; no solver, BFS, or DP invocation."
    }, indent=2))


if __name__ == "__main__":
    main()
