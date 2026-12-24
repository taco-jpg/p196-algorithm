#!/usr/bin/env python3
"""Exact bounded exterior synthesis for an already certified periodic interface.

This generalizes the existing exterior CNF to an arbitrary supplied clock and
two independent carry targets. A SAT model is only a candidate: the independent
extractor and the ordinary reverse-and-add Lean certificate remain the gate.
"""
import argparse
import json
import os
import sys
import threading
import time
from pathlib import Path

REPO = Path(os.environ.get('P196_REPO', str(next(p for p in Path(__file__).resolve().parents if (p / "AGENTS.md").is_file() and (p / "lean").is_dir()))))
sys.path.insert(0, str(REPO / 'calculation/bands/periodic-bulk-census'))
from bandsat import Enc, CT, CF


def root_domains(clock):
    """All possible positive outer coefficients on a cyclic first column.

    This is just a finite domain filter. It discards no first-column assignment:
    every retained transition uses its actual high incoming carry and exact
    leading-one overflow rule. The complete CNF still checks those equations.
    """
    T = len(clock)
    def edges(x, gamma):
        for carry in (0, 1):
            if (x + carry) // 10 == gamma:
                y = x % 10 + (1 if gamma else (x + carry) % 10)
                if 1 <= y <= 18:
                    yield y
    domains = [set() for _ in range(T)]
    for first in range(1, 19):
        forward = [{first}]
        for gamma in clock:
            forward.append({y for x in forward[-1] for y in edges(x, gamma)})
        if first not in forward[-1]:
            continue
        backward = [set() for _ in range(T + 1)]
        backward[-1] = {first}
        for t in reversed(range(T)):
            backward[t] = {x for x in forward[t]
                           if any(y in backward[t+1] for y in edges(x, clock[t]))}
            domains[t].update(backward[t])
    return domains


def build(target, width, solver='glucose4', domain_filter=True,
          endpoint=None, lag_constraint=None):
    E = Enc(solver=solver)
    T = target['period']
    clock = list(map(int, target['clock']))
    assert len(clock) == T and width > 0
    domains = root_domains(clock) if domain_filter else [set(range(1, 19)) for _ in clock]
    assert all(domains), 'No positive first-column cycle'
    X = []
    for t in range(T):
        row = []
        for i in range(width):
            if i == 0 and len(domains[t]) == 1:
                v = E.const(19, next(iter(domains[t])))
            else:
                v = E.varlits(19)
                E.amo(v)
                if t == 0:
                    E.add(v)
                if i == 0:
                    for j in range(19):
                        if j not in domains[t]:
                            E.add([-v[j]])
            row.append(v)
        X.append(row)
    def bit(v):
        assert v in (0, 1)
        return CT if v else CF
    L, H = [], []
    guard_phases = [r['phase'] for r in target['rows'] if not r['gamma'] and max(r['bulk']) <= 9]
    for t in range(T):
        end_low, end_high = endpoint(E, t) if endpoint is not None else (
            bit(target['low'][t]), bit(target['high'][t]))
        lower = [CF] + [E.new() for _ in range(width-1)] + [end_low]
        upper = [bit(clock[t])] + [E.new() for _ in range(width-1)] + [end_high]
        ds, rs = [], []
        for i in range(width):
            d, r = E.varlits(10), E.varlits(10)
            E.amo(d)
            E.amo(r)
            for v, x in enumerate(X[t][i]):
                if x == CF:
                    continue
                if v == 9:
                    E.add([-x, -lower[i], lower[i+1]])
                    E.add([-x, lower[i], -lower[i+1]])
                    E.add([-x, -upper[i+1], upper[i]])
                    E.add([-x, upper[i+1], -upper[i]])
                elif v < 9:
                    E.add([-x, -lower[i+1]])
                    E.add([-x, -upper[i]])
                else:
                    E.add([-x, lower[i+1]])
                    E.add([-x, upper[i]])
                for carry in (0, 1):
                    E.add([-x, -lower[i] if carry else lower[i], d[(v+carry) % 10]])
                    E.add([-x, -upper[i+1] if carry else upper[i+1], r[(v+carry) % 10]])
            ds.append(d)
            rs.append(r)
        for i in range(width):
            partner = (E.const(10, 1) if i == 0 else rs[i-1]) if clock[t] else rs[i]
            for a, la in enumerate(ds[i]):
                for b, lb in enumerate(partner):
                    if la != CF and lb != CF:
                        E.add([-la, -lb, X[(t+1) % T][i][a+b]])
        E.add([-X[t][0][0]])
        if clock[t]:
            if lag_constraint is None:
                E.add([rs[-1][target['lag'][t]]])
            else:
                lag_constraint(E, t, rs[-1])
        if t in guard_phases:
            E.add([x for cell in X[t] for x in cell[10:]])
        L.append(lower)
        H.append(upper)
    return E, X, L, H, guard_phases


def validate(model, target):
    from extract_u5 import validate_exterior
    rows, width = validate_exterior(model, target)
    for t in model['required_exterior_guards']:
        assert max(rows[t]) >= 10
    for t in range(target['period']):
        for i, x in enumerate(rows[t]):
            assert (x + model['low'][t][i]) // 10 == model['low'][t][i+1]
            assert (x + model['high'][t][i+1]) // 10 == model['high'][t][i]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--target', type=Path, default=Path(__file__).with_name('target.json'))
    parser.add_argument('--width', type=int, required=True)
    parser.add_argument('--seconds', type=int, default=300)
    parser.add_argument('--solver', default='glucose4')
    parser.add_argument('--no-domain-filter', action='store_true')
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    target = json.loads(args.target.read_text())
    start = time.monotonic()
    E, X, L, H, guards = build(target, args.width, args.solver, not args.no_domain_filter)
    built = time.monotonic()
    print(json.dumps(dict(event='built', variables=E.nv, clauses=E.nc, seconds=built-start)), flush=True)
    timer = threading.Timer(args.seconds, E.S.interrupt)
    timer.start()
    try:
        result = E.S.solve_limited(expect_interrupt=True)
    finally:
        timer.cancel()
    out = dict(status='sat' if result else 'unsat' if result is False else 'unknown',
               period=target['period'], width=args.width, clock=target['clock'],
               target_file=str(args.target.resolve()), required_exterior_guards=guards,
               variables=E.nv, clauses=E.nc, solver=args.solver,
               root_domain_filter=not args.no_domain_filter,
               build_seconds=built-start, solve_seconds=time.monotonic()-built,
               statistics=E.S.accum_stats(), validation='no mathematical conclusion')
    if result:
        model = set(E.S.get_model())
        model.add(CT)
        model.discard(CF)
        out['rows'] = [[next(v for v, literal in enumerate(cell) if literal in model)
                        for cell in row] for row in X]
        out['low'] = [[int(v in model) for v in row] for row in L]
        out['high'] = [[int(v in model) for v in row] for row in H]
        validate(out, target)
        out['validation'] = 'exact integer equations checked; Lean still required'
    args.out.write_text(json.dumps(out, indent=2) + '\n')
    print(json.dumps({k:v for k,v in out.items() if k not in ('rows', 'low', 'high')}), flush=True)
    E.S.delete()


if __name__ == '__main__':
    main()
