#!/usr/bin/env python3
"""Check only the one-cell extension of the saved 24-edge prefix cycle.

No larger prefix graph is searched.  Every state is (phase, actual coefficient)
with phase in 0..23 and coefficient in 0..18; both actual inward carry bits at
the NEW 38-cell cut are included.  These bits are not the saved old-cut bits.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parent
DEFAULT_INPUT = ROOT.parent / "post_contact_clock_e764" / "abstract_cycle_witness.json"
DEFAULT_PRIMITIVE = ROOT.parent / "post_contact_clock_e764" / "clock_prefix_diagnostic.py"


def load_primitive(path: Path):
    spec = importlib.util.spec_from_file_location("p196_saved_clock_primitive", path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module.branch


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--witness", type=Path, default=DEFAULT_INPUT)
    parser.add_argument("--primitive", type=Path, default=DEFAULT_PRIMITIVE)
    parser.add_argument("--out", type=Path, default=ROOT / "onecell_certificate.json")
    args = parser.parse_args()
    witness_bytes = args.witness.read_bytes()
    primitive_bytes = args.primitive.read_bytes()
    saved = json.loads(witness_bytes)
    rows = saved["cyclePrefixes"]
    old_ports = saved["cyclePorts"]
    assert len(rows) == 24 and len(old_ports) == 24
    assert all(len(row) == 37 and all(0 <= x <= 18 for x in row) for row in rows)
    branch = load_primitive(args.primitive)
    for i, (row, old_port) in enumerate(zip(rows, old_ports)):
        out, gamma, ready = branch(row, old_port)
        assert ready and out == rows[(i + 1) % 24] and gamma == 1 - i % 2

    # Source index 19*i+x, target index 19*((i+1)%24)+y.
    edges: list[tuple[int, int, int]] = []
    adjacency: list[list[tuple[int, int]]] = [[] for _ in range(456)]
    rejected: list[tuple[int, int]] = []
    per_phase: list[int] = []
    for i, row in enumerate(rows):
        before = len(edges)
        for x in range(19):
            for inlet in (0, 1):
                out, gamma, ready = branch(row + [x], inlet)
                assert ready and len(out) == 38
                assert all(0 <= y <= 18 for y in out)
                assert gamma == 1 - i % 2
                state = 19 * i + x
                if out[:37] == rows[(i + 1) % 24]:
                    target = 19 * ((i + 1) % 24) + out[37]
                    edges.append((state, inlet, target))
                    adjacency[state].append((target, inlet))
                else:
                    rejected.append((state, inlet))
        per_phase.append(len(edges) - before)

    # Three-color recursion detects cycles of EVERY period, including periods
    # longer than 24.  A rank is the maximum number of retained future edges.
    color = [0] * 456
    ranks = [0] * 456
    longest_next: list[tuple[int, int] | None] = [None] * 456

    def rank(state: int) -> int:
        if color[state] == 1:
            raise AssertionError(("directed cycle", state))
        if color[state] == 2:
            return ranks[state]
        color[state] = 1
        for target, inlet in adjacency[state]:
            candidate = 1 + rank(target)
            if candidate > ranks[state]:
                ranks[state] = candidate
                longest_next[state] = (target, inlet)
        color[state] = 2
        return ranks[state]

    for state in range(456):
        rank(state)
    assert all(ranks[target] < ranks[state] for state, _, target in edges)
    maximum = max(ranks)
    maximum_states = [state for state in range(456) if ranks[state] == maximum]
    path: list[tuple[int, int, int]] = []
    cursor = maximum_states[0]
    while longest_next[cursor] is not None:
        target, inlet = longest_next[cursor]
        path.append((cursor, inlet, target))
        cursor = target
    assert len(path) == maximum
    assert not adjacency[cursor]

    result = {
        "status": "COMPUTATIONAL_EVIDENCE_PENDING_LEAN",
        "scope": "Only the one-cell extension of the specified 24-edge, 37-cell cycle",
        "sourcePin": saved.get("sourcePin"),
        "witnessGitBlob": "d0eca3df819a3e40e421a2c0b73c78ce3eb04130",
        "abstractLeanGitBlob": "5c644140b6790bb0102df4321edeee383cfd94cc",
        "witnessSHA256": hashlib.sha256(witness_bytes).hexdigest(),
        "primitiveSHA256": hashlib.sha256(primitive_bytes).hexdigest(),
        "states": 456,
        "branchesChecked": 912,
        "allBranchesReady": True,
        "allOutputsLength": 38,
        "gammaAtPhase": "1 - phase % 2",
        "retainedEdges": len(edges),
        "rejectedBranches": len(rejected),
        "edgesByPhase": per_phase,
        "acyclic": True,
        "maximumRank": maximum,
        "maximumStates": [[state // 19, state % 19] for state in maximum_states],
        "maximumRankByPhase": [max(ranks[19*i:19*i+19]) for i in range(24)],
        "rankRows": [ranks[19*i:19*i+19] for i in range(24)],
        "longestPath": [
            {"phase": state // 19, "x": state % 19, "inlet": inlet,
             "nextPhase": target // 19, "nextX": target % 19}
            for state, inlet, target in path
        ],
        "edges": edges,
        "physicalConditions": {
            "source": "actual sourceWord N has the specified 37-cell prefix",
            "firstHalfFit": "sourceWord N has length at least 76",
            "inlet": "actual full-centre inward carry at the 38-cell cut",
            "exclusion": "bounded repetition of this single prefix cycle, not all post-contact orbits"
        }
    }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({key: result[key] for key in
        ("states", "branchesChecked", "retainedEdges", "rejectedBranches",
         "acyclic", "maximumRank", "maximumStates", "maximumRankByPhase")}))


if __name__ == "__main__":
    main()
