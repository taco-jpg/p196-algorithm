#!/usr/bin/env python3
"""Find and exactly check a joint outer/two-neighbor erosion potential.

The LP proposes a rational coefficient only. Integer difference constraints
are checked on every edge; Lean receives the full integer table separately.
No arithmetic assertion or ordinary orbit conclusion is trusted from this script.
"""
from collections import deque, Counter
from fractions import Fraction
from pathlib import Path
import hashlib
import json
import time

import numpy as np
from scipy.optimize import linprog
from scipy.sparse import coo_matrix

from front_pair_cycle_probe import front_pair_step
from front_pair_zero_slack import encode, decode

ROOT = Path(__file__).resolve().parent


def graph():
    edges = []
    for a in range(1, 19):
        for p in range(19):
            for f in range(19):
                u = encode(a, p, f)
                for d in (0, 1):
                    g = (a+d)//10
                    a1 = 2*a+d if g == 0 else a % 10+1
                    for e in (0, 1):
                        c, (p1, f1) = front_pair_step(g, p, f, e)
                        erosion = 2*(1-g)*((p+c)//10)+g
                        edges.append((u, encode(a1, p1, f1), g, erosion, d, e))
    return edges


def integer_potential(n, edges, w, budget):
    """SPFA from a zero-cost supersource, with exact integer arithmetic."""
    outgoing = [[] for _ in range(n)]
    for ei, (u, v, g, erosion, d, e) in enumerate(edges):
        outgoing[u].append((v, budget*g-w*erosion, ei))
    dist, pred, depth = [0]*n, [-1]*n, [0]*n
    queue, pending = deque(range(n)), [True]*n
    updates = 0
    while queue:
        u = queue.popleft()
        pending[u] = False
        for v, cost, ei in outgoing[u]:
            if dist[v] > dist[u]+cost:
                dist[v] = dist[u]+cost
                pred[v] = ei
                depth[v] = depth[u]+1
                updates += 1
                if depth[v] >= n:
                    x = v
                    for _ in range(n):
                        x = edges[pred[x]][0]
                    cycle, y = [], x
                    while True:
                        ei = pred[y]
                        cycle.append(ei)
                        y = edges[ei][0]
                        if y == x:
                            break
                    cycle.reverse()
                    return None, cycle, updates
                if not pending[v]:
                    queue.append(v)
                    pending[v] = True
    lo = min(dist)
    potential = [x-lo for x in dist]
    assert all(w*er+potential[v] <= potential[u]+budget*g
               for u, v, g, er, d, e in edges)
    return potential, None, updates


def main():
    begin = time.monotonic()
    n, edges = 18*19*19, graph()
    m = len(edges)
    row, col, values, rhs = [], [], [], []
    for i, (u, v, g, erosion, d, e) in enumerate(edges):
        row.extend((i, i, i))
        col.extend((v, u, n))
        values.extend((1, -1, -g))
        rhs.append(-erosion)
    matrix = coo_matrix((values, (row, col)), shape=(m, n+1)).tocsr()
    objective = np.zeros(n+1)
    objective[-1] = 1
    result = linprog(objective, A_ub=matrix, b_ub=np.array(rhs),
                     bounds=[(None, None)]*n+[(0, None)], method='highs')
    assert result.success, result.message
    ratio = Fraction(float(result.fun)).limit_denominator(10000)
    print(json.dumps({'lp_ratio': result.fun, 'rational_candidate': str(ratio),
                      'seconds': time.monotonic()-begin}), flush=True)
    w, budget = ratio.denominator, ratio.numerator
    potential, cycle, updates = integer_potential(n, edges, w, budget)
    assert potential is not None, {'rational_reconstruction_failed': cycle}
    # The dual support often reveals a tight critical cycle. Extract one
    # from the exact tight graph, using an ordinary depth-first search.
    adj = [[] for _ in range(n)]
    slack_histogram = Counter()
    for ei, (u, v, g, erosion, d, e) in enumerate(edges):
        slack = potential[u]+budget*g-w*erosion-potential[v]
        slack_histogram[slack] += 1
        if slack == 0:
            adj[u].append((v, ei))
    color, parent, tight_cycle = [0]*n, [None]*n, None
    for start in range(n):
        if color[start]:
            continue
        color[start] = 1
        stack = [(start, iter(adj[start]))]
        while stack and tight_cycle is None:
            u, it = stack[-1]
            item = next(it, None)
            if item is None:
                color[u] = 2
                stack.pop()
                continue
            v, ei = item
            if color[v] == 0:
                color[v], parent[v] = 1, (u, ei)
                stack.append((v, iter(adj[v])))
            elif color[v] == 1:
                chain, x = [], u
                while x != v:
                    pu, pe = parent[x]
                    chain.append(pe)
                    x = pu
                tight_cycle = list(reversed(chain))+[ei]
        if tight_cycle is not None:
            break
    cycle_data = [dict(zip(('u','v','growth','erosion','outer_control','front_control'), edges[ei]))
                  | {'source': decode(edges[ei][0]), 'target': decode(edges[ei][1])}
                  for ei in tight_cycle or []]
    cg = sum(x['growth'] for x in cycle_data)
    ce = sum(x['erosion'] for x in cycle_data)
    if cg:
        assert Fraction(ce, cg) == ratio
    report = {
        'status': 'EXACT INTEGER EDGE CHECKS PASSED; Lean certificate pending',
        'scope': 'outer=1..18, near/far=0..18, independent binary actual carry ports',
        'state_count': n, 'edge_count': m,
        'ratio': str(ratio), 'w': w, 'A': budget,
        'potential_range': [min(potential), max(potential)],
        'potential_outer_near_far': [[[potential[encode(a,p,f)] for f in range(19)]
                                    for p in range(19)] for a in range(1,19)],
        'initial_left_potential': potential[encode(8,3,8)],
        'initial_right_potential': potential[encode(8,5,13)],
        'slack_histogram': dict(sorted(slack_histogram.items())),
        'critical_cycle': cycle_data,
        'critical_cycle_growth': cg, 'critical_cycle_erosion': ce,
        'exact_updates': updates, 'seconds': time.monotonic()-begin,
        'source_pins': {str(p): hashlib.sha256(p.read_bytes()).hexdigest()
                        for p in [ROOT/'front_pair_cycle_probe.py', Path(__file__)]},
        'limitations': ['Finite relaxed graph, not an ordinary orbit realization.',
                       'Finite potential and physical aggregate budget need separate Lean proofs.',
                       'No seed196 or P196 verdict.']
    }
    target = ROOT/'front_pair_potential_search.json'
    target.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k:report[k] for k in ['status','ratio','w','A','potential_range',
        'initial_left_potential','initial_right_potential','critical_cycle_growth',
        'critical_cycle_erosion','seconds']}), flush=True)


if __name__ == '__main__':
    main()
