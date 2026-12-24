#!/usr/bin/env python3
"""Check the same456 states against the union of the24 saved prefix rows.

Only acceptance changes from the prescribed successor row to ANY saved row.
The exact38-cell branch operation and both new-cut inlet bits are unchanged.
No graph enlargement or broader source census is performed.
"""
from __future__ import annotations
import argparse
import hashlib
import importlib.util
import json
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--witness", type=Path, default=REPO / "research/checkpoints/v3-post-contact-clock-e764/abstract_cycle_witness.json")
    ap.add_argument("--primitive", type=Path, default=REPO / "calculation/v3_late_refill/clock_prefix_diagnostic.py")
    ap.add_argument("--out", type=Path, default=REPO / "research/checkpoints/v3-post-contact-clock-e764/onecell_union_certificate.json")
    args = ap.parse_args()
    witness_bytes = args.witness.read_bytes()
    primitive_bytes = args.primitive.read_bytes()
    witness = json.loads(witness_bytes)
    rows = witness["cyclePrefixes"]
    assert len(rows) == 24 and all(len(p) == 37 for p in rows)
    lookup = {tuple(p): i for i, p in enumerate(rows)}
    assert len(lookup) == 24
    spec = importlib.util.spec_from_file_location("p196_saved_branch", args.primitive)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)

    edges = []
    added = []
    adjacency = [[] for _ in range(456)]
    for i, p in enumerate(rows):
        for x in range(19):
            for h in (0, 1):
                out, gamma, ready = module.branch(p + [x], h)
                assert ready and len(out) == 38 and gamma == 1-i%2
                assert all(0 <= y <= 18 for y in out)
                j = lookup.get(tuple(out[:37]))
                if j is None:
                    continue
                # This phase relation is checked, not imposed by acceptance.
                assert j%8 == (i+1)%8
                edge = (19*i+x, h, 19*j+out[37])
                edges.append(edge)
                adjacency[edge[0]].append((edge[2],h))
                if j != (i+1)%24:
                    added.append(edge)
    color = [0]*456
    ranks = [0]*456
    longest_next = [None]*456

    def visit(v):
        if color[v] == 1:
            raise AssertionError(("directed cycle",v))
        if color[v] == 2:
            return ranks[v]
        color[v] = 1
        for target, h in adjacency[v]:
            candidate = 1+visit(target)
            if candidate > ranks[v]:
                ranks[v] = candidate
                longest_next[v] = (target,h)
        color[v] = 2
        return ranks[v]

    for v in range(456):
        visit(v)
    assert all(ranks[t] < ranks[s] for s,h,t in edges)
    maximum = max(ranks)
    maximum_states = [v for v in range(456) if ranks[v] == maximum]
    path = []
    v = maximum_states[0]
    while longest_next[v] is not None:
        target,h = longest_next[v]
        path.append([v//19,v%19,h,target//19,target%19])
        v = target
    assert len(path) == maximum
    result = dict(status="COMPUTATIONAL_EVIDENCE_PENDING_LEAN",
        scope="Union of exactly the24 saved37-cell prefixes; all one-cell continuations",
        sourcePin=witness["sourcePin"],
        witnessGitBlob="d0eca3df819a3e40e421a2c0b73c78ce3eb04130",
        witnessSHA256=hashlib.sha256(witness_bytes).hexdigest(),
        primitiveSHA256=hashlib.sha256(primitive_bytes).hexdigest(),
        rowCount=24,distinctRows=24,states=456,branches=912,
        allBranchesReady=True,allOutputsLength=38,actualGamma="1-i%2",
        physicalPhaseRelationChecked=True,
        edges=len(edges),rejectedBranches=912-len(edges),
        allEdges=edges,added=added,acyclic=True,maximumRank=maximum,
        maximumRankByPhase=[max(ranks[19*i:19*i+19]) for i in range(24)],
        rankRows=[ranks[19*i:19*i+19] for i in range(24)],
        maximumStates=[[v//19,v%19] for v in maximum_states],
        longestPath=path,
        limitation="No conclusion that all post-contact fronts advance; only this complete saved prefix family is excluded.")
    args.out.parent.mkdir(parents=True,exist_ok=True)
    args.out.write_text(json.dumps(result,indent=2)+"\n")
    print(json.dumps({k:result[k] for k in
        ("distinctRows","states","branches","edges","rejectedBranches",
         "acyclic","maximumRank","maximumRankByPhase")}))

if __name__ == "__main__":
    main()
