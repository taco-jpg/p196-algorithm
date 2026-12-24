#!/usr/bin/env python3
"""Complete zero-slack graph for the specified outer/near/far relaxation.

No wider collar, generic cap synthesis, or ordinary-orbit realization is used.
The strict descending rank is exported as candidate finite-certificate data.
"""
from collections import Counter, deque
from pathlib import Path
import hashlib
import json

from front_pair_cycle_probe import front_pair_step

ROOT = Path(__file__).resolve().parent
LEAN_ROOT = ROOT/'lean' if (ROOT/'lean').is_dir() else ROOT.parents[1]/'lean'


def front_potential(p):
    return 0 if p <= 1 else 1 if p <= 3 else 2 if p <= 7 else 3


def lower_potential(a):
    if a == 1:
        return 4
    if a == 2:
        return 3
    if a in (3, 4, 5):
        return 2
    return 1 if 6 <= a <= 10 else 0


def encode(a, p, f):
    return ((a - 1) * 19 + p) * 19 + f


def decode(v):
    return v // 361 + 1, v // 19 % 19, v % 19


def main():
    n = 18 * 19 * 19
    adj = [[] for _ in range(n)]
    indegree = [0] * n
    edges = []
    slacks = Counter()
    for a in range(1, 19):
        for p in range(19):
            for f in range(19):
                u = encode(a, p, f)
                potential = 2 * front_potential(p) + 2 * lower_potential(a)
                for d in (0, 1):
                    for e in (0, 1):
                        g = (a + d) // 10
                        a1 = 2 * a + d if g == 0 else a % 10 + 1
                        carry, (p1, f1) = front_pair_step(g, p, f, e)
                        assert 1 <= a1 <= 18 and 0 <= p1 <= 18 and 0 <= f1 <= 18
                        entry = (p + carry) // 10
                        cost = 2 * (1 - g) * entry + g
                        potential1 = 2 * front_potential(p1) + 2 * lower_potential(a1)
                        slack = potential + 10 * g - 4 * cost - potential1
                        assert slack >= 0
                        slacks[slack] += 1
                        v = encode(a1, p1, f1)
                        edges.append((u, v, d, e, g, cost, slack))
                        if slack == 0:
                            adj[u].append(v)
                            indegree[v] += 1

    # Kahn's algorithm is independent of the first in-session SCC computation.
    queue = deque(i for i, count in enumerate(indegree) if count == 0)
    order = []
    while queue:
        u = queue.popleft()
        order.append(u)
        for v in adj[u]:
            indegree[v] -= 1
            if indegree[v] == 0:
                queue.append(v)
    assert len(order) == n, 'A zero-slack directed cycle remains'

    # Rank is the maximum number of tight edges in a path starting at u.
    rank = [0] * n
    successor = [None] * n
    for u in reversed(order):
        if adj[u]:
            v = max(adj[u], key=lambda x: rank[x])
            rank[u] = rank[v] + 1
            successor[u] = v
    assert all(rank[u] > rank[v] for u in range(n) for v in adj[u])
    longest = max(range(n), key=lambda x: rank[x])
    longest_path = [longest]
    while successor[longest_path[-1]] is not None:
        longest_path.append(successor[longest_path[-1]])
    max_rank = max(rank)
    assert len(longest_path) == max_rank + 1

    source_paths = [LEAN_ROOT / 'P196/X07AdaptiveZeros/FrontPairModel.lean',
                    LEAN_ROOT / 'P196/X07AdaptiveZeros/Potential.lean',
                    LEAN_ROOT / 'P196/Foundations/LychrelDigitSums.lean']
    report = {
        'status': 'COMPUTED: complete zero-slack graph is acyclic; Lean certificate pending',
        'scope': 'States a=1..18,p=0..18,f=0..18; independent binary d,e; exactly the requested two-cell model',
        'source_pins': {str(path): hashlib.sha256(path.read_bytes()).hexdigest() for path in source_paths},
        'state_count': n, 'edge_count': len(edges), 'zero_slack_edge_count': slacks[0],
        'slack_counts': dict(sorted(slacks.items())),
        'all_legacy_slacks_nonnegative': True,
        'topological_vertex_count': len(order),
        'acyclic': True,
        'rank_definition': 'Maximum number of tight edges from a vertex to a sink',
        'rank_range': [0, max_rank],
        'rank_histogram': dict(sorted(Counter(rank).items())),
        'every_tight_edge_strictly_decreases_rank': True,
        'longest_tight_path': [decode(v) for v in longest_path],
        'ranks_outer_near_far': [
            [[rank[encode(a, p, f)] for f in range(19)] for p in range(19)]
            for a in range(1, 19)
        ],
        'limitations': [
            'The actual two-front normalization adapter remains separately owned.',
            'No coefficient improvement is a Lean-verified theorem from this computation alone.',
            'Root owns the subsequent integer-potential certificate; no duplicate optimizer is run here.',
            'No ordinary decimal realization, seed196 reachability, or P196 verdict is asserted.'
        ]
    }
    target = ROOT / 'front_pair_zero_slack.json'
    target.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({k: report[k] for k in ['state_count','edge_count',
          'zero_slack_edge_count','slack_counts','topological_vertex_count','rank_range']}))


if __name__ == '__main__':
    main()
