#!/usr/bin/env python3
"""Bounded BFS of the existing two-front relaxation, then independent replay.

No ordinary decimal orbit is searched or asserted. Source-model hashes and
the exact path are retained. The target triples are parsed from the current
FrontPairOptimal literal, rather than copied from a separate cycle table.
"""
import ast
import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

ROOT = Path(__file__).resolve().parent
LEAN_ROOT = ROOT / 'lean' if (ROOT / 'lean').is_dir() else ROOT.parents[1] / 'lean'
MODULE = LEAN_ROOT / 'P196/X07AdaptiveZeros'
CPP = ROOT / 'front_pair_both_reachable.cpp'
OUT = ROOT / 'front_pair_both_reachable.json'


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def transition(state, control):
    a, pl, fl, pr, fr = state
    d, el, er = control
    assert 1 <= a <= 18 and all(0 <= x <= 18 for x in state[1:])
    assert all(x in (0, 1) for x in control)
    g = (a + d) // 10
    a1 = 2*a+d if g == 0 else a % 10+1
    outputs, erosions = [], []
    for p, f, e in ((pl, fl, el), (pr, fr, er)):
        c = (f+e)//10
        b = (p+c)//10
        z = (p+c)%10+p%10
        if g == 0 and b == 1:
            p1, f1 = 1, z
        elif g == 0:
            p1, f1 = z, (f+e)%10+(f+p//10)%10
        else:
            p1, f1 = p%10+b, (p+c)%10+(f+p//10)%10
        assert 0 <= p1 <= 18 and 0 <= f1 <= 18
        outputs += [p1, f1]
        erosions.append(2*(1-g)*b+g)
    return [a1]+outputs, g, erosions


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument('--actual-first', action='store_true',
                        help='Fix all three actual phase16 initial carries to one')
    args = parser.parse_args()
    optimal = MODULE / 'FrontPairOptimal.lean'
    raw_states = re.search(r'^def states :.*? := (\[.*\])$',
                           optimal.read_text(), re.MULTILINE).group(1)
    targets = ast.literal_eval(raw_states)
    assert len(targets) == 27
    binary = ROOT / 'verification/front_pair_both_reachable.bin'
    binary.parent.mkdir(parents=True, exist_ok=True)
    subprocess.run(['c++', '-O2', '-std=c++17', str(CPP), '-o', str(binary)], check=True)
    initial = [8, 3, 8, 5, 13]
    prefix_controls = [[1, 1, 1]] if args.actual_first else []
    search_initial = initial
    for u in prefix_controls:
        search_initial = transition(search_initial, u)[0]
    inp = (str(len(targets))+'\n'+'\n'.join(' '.join(map(str,s)) for s in targets)+
           '\n'+' '.join(map(str,search_initial))+'\n')
    result = subprocess.run([str(binary)], input=inp, text=True, capture_output=True,
                            check=True, timeout=120)
    report = json.loads(result.stdout)
    report['source_hashes'] = {
        p.name: sha(p) for p in (CPP, Path(__file__), MODULE/'FrontPairModel.lean',
                                MODULE/'FrontPairJoint.lean', optimal)
    }
    report['initial'] = initial
    report['search_initial'] = search_initial
    report['fixed_prefix_controls'] = prefix_controls
    report['scope'] = ('Finite two-front relaxation with shared outer d/g and independent '
                       'deeper front bits eL,eR. No ordinary decimal lift is asserted.')
    report['status'] = 'Computation and independent path replay; Lean certificate pending'
    if report['found']:
        if prefix_controls:
            assert report['states'][0] == search_initial
            report['states'] = [initial]+report['states']
            report['controls'] = prefix_controls+report['controls']
        states, controls = report['states'], report['controls']
        assert states[0] == report['initial'] and len(states) == len(controls)+1
        growths, costs = [], []
        for i, u in enumerate(controls):
            nxt, g, er = transition(states[i], u)
            assert nxt == states[i+1]
            growths.append(g)
            costs.append(er)
        a, p, f, pr, fr = states[-1]
        assert (p,f) == (pr,fr) and (a,p,f) in targets
        report['target_cycle_index'] = targets.index((a,p,f))
        report['path_length'] = len(controls)
        report['growths'] = growths
        report['front_costs'] = costs
        report['total_growth'] = sum(growths)
        report['total_gap_erosion'] = sum(sum(c) for c in costs)//2
        assert sum(sum(c) for c in costs)%2 == 0
    else:
        report['status'] = 'Computed exhaustive finite nonreachability; no Lean exhaustion proof'
    output = OUT.with_name('front_pair_both_reachable.actual_first.json') if args.actual_first else OUT
    output.write_text(json.dumps(report, indent=2)+'\n')
    print(json.dumps({k:v for k,v in report.items() if k not in ('states','controls','growths','front_costs')}))


if __name__ == '__main__':
    main()
