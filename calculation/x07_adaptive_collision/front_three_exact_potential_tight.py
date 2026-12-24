#!/usr/bin/env python3
"""Exact matching-cycle check for the independently verified (3,7) table.

The previous (7,17) tight-graph computation is not rerun.  This tests the
new stronger coefficient and preserves an explicit finite-model witness.
"""
from collections import Counter, deque
from pathlib import Path
import array
import hashlib
import json
import sys
import time

from front_three_exact_potential_search import ROOT, N, edges, sha, enc
from front_three_cycle_lift import third_step


def dec(i):
    return [i//6859+1, i//361%19, i//19%19, i%19]


def main():
    started = time.monotonic()
    inp = ROOT/"front_three_exact_potential/w3_a7.json"
    table = inp.with_suffix(".u64le")
    checked = json.loads(inp.read_text())
    assert checked["status"] == "FEASIBLE"
    assert checked["independent_verification"]["table_sha256"] == sha(table)
    w, A = checked["weight"], checked["allowance"]
    H = array.array("Q");H.frombytes(table.read_bytes())
    if sys.byteorder != "little":H.byteswap()
    adjacency = [[] for _ in range(N)]
    indegree = [0]*N
    slacks = Counter()
    for old, new, g, er, d, u in edges():
        slack = H[old]+A*g-w*er-H[new]
        assert slack >= 0
        slacks[slack] += 1
        if slack == 0:
            adjacency[old].append((new, d, u, g, er))
            indegree[new] += 1
    queue = deque(i for i, k in enumerate(indegree) if k == 0)
    order = []
    while queue:
        old = queue.popleft();order.append(old)
        for new, *_ in adjacency[old]:
            indegree[new] -= 1
            if indegree[new] == 0:queue.append(new)
    report = {"status": "EXACT COMPUTATION; matching-cycle Lean proof pending",
              "weight": w, "allowance": A, "states": N, "edges": 4*N,
              "tight_edges": slacks[0], "slack_distribution": dict(slacks),
              "topologically_removed": len(order), "acyclic": len(order) == N,
              "source_pins": {str(p.relative_to(ROOT)): sha(p) for p in
                [Path(__file__), ROOT/"front_three_exact_potential_search.py",
                 ROOT/"front_three_cycle_lift.py", inp, table]}}
    cycle = None
    if len(order) != N:
        color = [0]*N
        parent = {}
        for start in range(N):
            if not indegree[start] or color[start]:continue
            color[start] = 1
            stack = [(start, iter(adjacency[start]))]
            while stack and cycle is None:
                old, it = stack[-1]
                edge = next(it, None)
                if edge is None:
                    color[old] = 2;stack.pop();continue
                new, d, u, g, er = edge
                if not indegree[new]:continue
                if color[new] == 0:
                    parent[new] = (old, edge)
                    color[new] = 1;stack.append((new, iter(adjacency[new])))
                elif color[new] == 1:
                    backwards = [(old, edge)]
                    cursor = old
                    while cursor != new:
                        previous, old_edge = parent[cursor]
                        backwards.append((previous, old_edge))
                        cursor = previous
                    backwards.reverse()
                    cycle = [{"source": dec(source), "target": dec(e[0]),
                              "outer_input": e[1], "deep_input": e[2],
                              "growth": e[3], "erosion": e[4]}
                             for source, e in backwards]
            if cycle is not None:break
        assert cycle is not None
        # Independent physical-formula recheck of every retained cycle edge.
        for i, edge in enumerate(cycle):
            a, p, f, t = edge["source"]
            d, u = edge["outer_input"], edge["deep_input"]
            g = (a+d)//10
            aa = 2*a+d if g == 0 else a%10+1
            er = 2*(1-g)*((p+(f+(t+u)//10)//10)//10)+g
            target = [aa, *third_step(g, p, f, t, u)]
            assert target == edge["target"] == cycle[(i+1) % len(cycle)]["source"]
            assert (g, er) == (edge["growth"], edge["erosion"])
            assert H[enc(*edge["source"])]+A*g == w*er+H[enc(*edge["target"])]
        growth = sum(e["growth"] for e in cycle)
        erosion = sum(e["erosion"] for e in cycle)
        assert growth > 0 and w*erosion == A*growth
        report.update(cycle=cycle, cycle_edges=len(cycle), cycle_growth=growth,
                      cycle_erosion=erosion,
                      optimality="The exact finite relaxation requires allowance/weight >= 7/3; the preserved natural table attains equality.")
    else:
        ranks = [0]*N
        for old in reversed(order):
            if adjacency[old]:ranks[old] = 1+max(ranks[e[0]] for e in adjacency[old])
        assert all(ranks[old] > ranks[e[0]] for old in range(N) for e in adjacency[old])
        report.update(maximum_rank=max(ranks), ranks=ranks)
    report["wall_seconds"] = time.monotonic()-started
    out = ROOT/"front_three_exact_potential_tight.json"
    out.write_text(json.dumps(report, indent=2)+"\n")
    print(json.dumps({k: v for k, v in report.items() if k not in ["cycle", "ranks", "source_pins"]}))


if __name__ == "__main__":main()
