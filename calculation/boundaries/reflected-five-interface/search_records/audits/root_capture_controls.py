#!/usr/bin/env python3
"""Reproduce the 24 direct Boolean root-capture controls in audit_receipt.json.

Reconstructed from the already executed command; not rerun while archiving.
No solver is used: mux auxiliary values are evaluated directly.
"""
import argparse
import itertools
from pathlib import Path
import sys


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--frontier-dir", type=Path,
                        default=Path(__file__).resolve().parents[1])
    args = parser.parse_args()
    sys.path.insert(0, str(args.frontier_dir.resolve()))
    import conditional_suffix_filters as suffix

    existing = suffix.windows.existing
    true_literal, false_literal = existing.CT, existing.CF

    class Recorder:
        def __init__(self):
            self.nv = 3
            self.clauses = []

        def new(self, count=1):
            result = self.nv + 1
            self.nv += count
            return result

        def add(self, clause):
            if true_literal in clause:
                return
            self.clauses.append([x for x in clause if x != false_literal])

    def literal_value(literal, values):
        return (literal > 0) == values[abs(literal)]

    cases = [
        ("and", ([0, 1], [(1, 0, 1), (0, 0, 2)], 3)),
        ("true", ([0, 1], [], 1)),
        ("false", ([0, 1], [], 0)),
    ]
    checks = 0
    for name, diagram in cases:
        encoder = Recorder()
        capture = suffix.RootCapture(encoder)
        existing.add_diagram(capture, diagram, [1, 2])
        assert capture.root is not None
        assert all(len(clause) > 1 for clause in encoder.clauses)
        encoder.add([-3, capture.root])
        for a, b, selected in itertools.product((False, True), repeat=3):
            values = {1: a, 2: b, 3: selected, 4: b, 5: a and b}
            expected = (a and b) if name == "and" else name == "true"
            accepted = all(
                any(literal_value(x, values) for x in clause)
                for clause in encoder.clauses
            )
            assert accepted == ((not selected) or expected)
            checks += 1
    assert checks == 24
    print("24 direct Boolean root-capture controls passed; no solver or graph query.")


if __name__ == "__main__":
    main()
