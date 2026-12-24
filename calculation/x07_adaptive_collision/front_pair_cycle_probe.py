#!/usr/bin/env python3
"""Exact two-cell compatibility test of the retained 16-edge width cycle.

This checks only the proposed front-pair map. It is not an ordinary decimal
realization, a search over longer collars, or a maximum-cycle-rate computation.
The old near states, controls, and overflow clock are read from their Lean source.
"""
from pathlib import Path
import hashlib
import json
import re

ROOT = Path(__file__).resolve().parent
LEAN_ROOT = ROOT/'lean' if (ROOT/'lean').is_dir() else ROOT.parents[1]/'lean'
SOURCE = LEAN_ROOT / 'P196/X07AdaptiveZeros/JointWidthCycle.lean'


def front_pair_step(g, p, f, e):
    carry = (f + e) // 10
    entry = (p + carry) // 10
    near_sum = (p + carry) % 10 + p % 10
    if g == 0:
        if entry == 1:
            result = (1, near_sum)
        else:
            result = (near_sum, (f + e) % 10 + (f + p // 10) % 10)
    else:
        result = (p % 10 + entry, (p + carry) % 10 + (f + p // 10) % 10)
    return carry, result


def source_list(source, name):
    match = re.search(r'^def ' + re.escape(name) + r' : List [^\n]+ := (\[[^\n]+\])$',
                      source, re.MULTILINE)
    assert match, name
    return match.group(1)


def main():
    source = SOURCE.read_text()
    states = [tuple(map(int, fields)) for fields in
              re.findall(r'⟨(\d+),(\d+),(\d+)⟩', source_list(source, 'states'))]
    controls = [tuple(int(x == 'true') for x in fields) for fields in
                re.findall(r'⟨(true|false),(true|false),(true|false)⟩',
                           source_list(source, 'controls'))]
    growths = json.loads(source_list(source, 'growths'))
    assert len(states) == len(controls) == len(growths) == 16
    assert all(s[1] == s[2] for s in states)
    assert all(u[1] == u[2] for u in controls)
    assert growths == [0, 0, 0, 1] * 4

    # At each phase retain every far coefficient admitting the already fixed
    # near-control history. The unrepresented input is one binary carry only.
    frontier = set(range(19))
    frontiers = [sorted(frontier)]
    first_empty_edge = None
    for i, (state, control, g) in enumerate(zip(states, controls, growths)):
        new_frontier = set()
        for f in frontier:
            for e in (0, 1):
                carry, nxt = front_pair_step(g, state[1], f, e)
                if carry == control[1] and nxt[0] == states[(i + 1) % 16][1]:
                    assert 0 <= nxt[1] <= 18
                    new_frontier.add(nxt[1])
        frontier = new_frontier
        frontiers.append(sorted(frontier))
        if not frontier and first_empty_edge is None:
            first_empty_edge = i

    assert first_empty_edge == 6
    assert frontiers[5] == [9]
    assert frontiers[6] == [18]

    # Independent local obstruction: one erasure resets the far cell to 9;
    # the requested next zero carry forces e=0 and doubles that far cell to18.
    local = []
    for f in range(19):
        for e0 in (0, 1):
            c0, a = front_pair_step(0, 9, f, e0)
            if c0 != 1:
                continue
            assert a == (1, 9)
            for e1 in (0, 1):
                c1, b = front_pair_step(0, *a, e1)
                if c1 != 0:
                    continue
                assert e1 == 0 and b == (2, 18)
                c2_values = [front_pair_step(0, *b, e2)[0] for e2 in (0, 1)]
                assert c2_values == [1, 1]
                local.append({'far0': f, 'extra0': e0, 'extra1': e1,
                              'pair1': a, 'pair2': b, 'third_carries': c2_values})

    report = {
        'status': 'COMPUTED: no coherent prefix through edge6; Lean certificate separate',
        'source': str(SOURCE),
        'source_sha256': hashlib.sha256(SOURCE.read_bytes()).hexdigest(),
        'scope': 'The exact retained 16-edge cycle, proposed two-cell map, binary external carry',
        'states': states, 'old_controls': controls, 'growths': growths,
        'far_frontiers': frontiers, 'first_empty_edge_zero_based': first_empty_edge,
        'local_obstruction': local,
        'limitations': [
            'The physical front-pair normalization bridge is independently owned by root.',
            'No other cycles or global improved width rate were tested or inferred.',
            'No ordinary decimal realization, P196 claim, or seed196 connection is asserted.'
        ]
    }
    target = ROOT / 'front_pair_cycle_probe.json'
    target.write_text(json.dumps(report, indent=2) + '\n')
    print(json.dumps({'report': str(target), 'first_empty_edge': first_empty_edge,
                      'forced_far_at_phase5': frontiers[5],
                      'forced_far_at_phase6': frontiers[6],
                      'local_cases': len(local)}))


if __name__ == '__main__':
    main()
