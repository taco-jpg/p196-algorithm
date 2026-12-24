#!/usr/bin/env python3
"""Reproduce the finite target-outer potential discovery and edge checks.

This is finite exploratory arithmetic. The corresponding Lean certificate
and actual-column bridge are in X07AdaptiveZeros/TargetWidthCharge.lean.
No abstract path is asserted to lift to the decimal phase16 orbit.
"""
from pathlib import Path
import json

STATES = range(1, 19)


def edge(a, b):
    g = (a + b) // 10
    return (2 * a + b if g == 0 else a + 1 - 10 * (a // 10), g)


distance = {a: 10**9 for a in STATES}
distance[1] = 0
for iteration in range(30):
    previous = distance.copy()
    for a in STATES:
        for b in range(2):
            target, overflow = edge(a, b)
            distance[a] = min(distance[a], 4 * overflow - 1 + previous[target])
    if distance == previous:
        break
else:
    raise RuntimeError('The finite relaxation did not stabilize.')

potential = {a: max(distance.values()) - distance[a] for a in STATES}
transitions = []
for a in STATES:
    for b in range(2):
        target, overflow = edge(a, b)
        slack = potential[a] + 4 * overflow - potential[target] - 1
        assert slack >= 0
        transitions.append(dict(a=a, b=b, target=target, overflow=overflow,
                                potential_slack=slack))

endpoint_path = [8, 16, 7, 14, 5, 10, 1]
for a, target in zip(endpoint_path, endpoint_path[1:]):
    actual_target, overflow = edge(a, 0)
    assert actual_target == target
    assert potential[target] + 1 == potential[a] + 4 * overflow

result = {
    'status': 'finite candidate checked; see Lean module verification for proof status',
    'outer_potential': potential,
    'edge_certificate': transitions,
    'terminal_outer': 1,
    'initial_phase16_outer': 8,
    'endpoint_potential_difference': potential[1] - potential[8],
    'relaxed_endpoint_path': endpoint_path,
    'relaxed_endpoint_path_inputs': [0] * 6,
    'decimal_lift_claimed': False,
    'candidate_return_bound': '6*r+10 <= 5*s',
}
out = Path(__file__).with_suffix('.json')
out.write_text(json.dumps(result, indent=2) + '\n')
print(json.dumps({k: v for k, v in result.items() if k != 'edge_certificate'}, indent=2))
