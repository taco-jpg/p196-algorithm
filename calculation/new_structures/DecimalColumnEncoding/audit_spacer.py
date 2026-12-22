#!/usr/bin/env python3
"""Independent checks of a complete original-Reach Spacer interpretation.

This script never runs a fixedpoint query.  It parses the exported interpretation,
reconstructs decimal columns with unsigned division/remainder (independently of
the division-free search implementation), and asks fresh SMT solvers for the
three invariant obligations.  These checks are evidence, not a Lean certificate.
"""
import argparse
import json
import time
from pathlib import Path

import z3


def interpretation(path):
    assertions = z3.parse_smt2_file(str(path))
    pending = list(assertions)
    while pending:
        q = pending.pop()
        if z3.is_and(q):
            pending.extend(q.children())
            continue
        if not z3.is_quantifier(q):
            continue
        values = [z3.Const('audit_arg_' + str(i), q.var_sort(i))
                  for i in range(q.num_vars())]
        body = z3.substitute_vars(q.body(), *reversed(values))
        if not z3.is_eq(body):
            continue
        for lhs, rhs in [(body.arg(0), body.arg(1)), (body.arg(1), body.arg(0))]:
            if (z3.is_app(lhs) and lhs.decl().name() == 'Reach'
                    and lhs.num_args() == 4):
                parameters = lhs.children()
                def inv(*args):
                    assert len(args) == 4
                    return z3.substitute(rhs, *zip(parameters, args))
                return inv, len(rhs.sexpr())
    raise ValueError('No four-argument original Reach interpretation was found.')


def physical_step(source, target, coefficients):
    c, d, r, started = source
    cn, dn, rn, next_started = target
    clauses = [next_started]
    for t, x in enumerate(coefficients):
        low_in = z3.ZeroExt(4, z3.Extract(t, t, c))
        low_out = z3.ZeroExt(4, z3.Extract(t, t, cn))
        high_in = z3.ZeroExt(4, z3.Extract(t, t, dn))
        high_out = z3.ZeroExt(4, z3.Extract(t, t, d))
        low_sum, high_sum = x + low_in, x + high_in
        clauses += [z3.ULE(x, 18),
                    low_out == z3.UDiv(low_sum, 10),
                    high_out == z3.UDiv(high_sum, 10)]
        if t % 4 == 0:
            lag = z3.ZeroExt(1, z3.Extract(t + 3, t, r))
            next_lag = z3.ZeroExt(1, z3.Extract(t + 3, t, rn))
            clauses += [z3.ULE(lag, 9), next_lag == z3.URem(high_sum, 10)]
            partner = lag
        else:
            partner = z3.URem(high_sum, 10)
        clauses.append(coefficients[(t + 1) % 72] == z3.URem(low_sum, 10) + partner)
    clauses.append(z3.Or(started, z3.And(*[x != 0 for x in coefficients])))
    return z3.And(*clauses)


def state(c, d, r, started):
    return (z3.BitVecVal(c, 72), z3.BitVecVal(d, 72),
            z3.BitVecVal(r, 72), z3.BoolVal(started))


def check(name, formula, timeout_ms):
    solver = z3.SolverFor('QF_BV')
    solver.set(timeout=timeout_ms)
    solver.add(formula)
    start = time.monotonic()
    status = solver.check()
    record = {'obligation': name, 'counterexample_query': str(status),
              'seconds': time.monotonic() - start}
    if status == z3.sat:
        record['model'] = str(solver.model())
    elif status == z3.unknown:
        record['reason'] = solver.reason_unknown()
    print(json.dumps(record), flush=True)
    return record


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('answer', type=Path)
    parser.add_argument('--port', default='01000101')
    parser.add_argument('--seconds', type=int, default=60)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    inv, size = interpretation(args.answer)
    G = sum(1 << t for t in range(0, 72, 4))
    if len(args.port) != 8 or any(bit not in '01' for bit in args.port):
        raise ValueError('The audit requires an explicit eight-bit target port.')
    e = [int(args.port[t % 8]) for t in range(72)]
    root = state(0, G, G, False)
    target = state(sum(e[t] << t for t in range(72)),
                   sum((1-e[t]) << t for t in range(72)),
                   sum((9*e[t]) << t for t in range(0, 72, 4)), True)
    known = state(G, 4*G, 0, True)
    xs = [z3.BitVecVal([10, 1, 2, 5][t % 4], 5) for t in range(72)]
    control = z3.simplify(physical_step(root, known, xs))
    if not z3.is_true(control):
        raise ValueError('Independent known first-column control failed.')
    records = []
    for name, formula in [('root', z3.Not(inv(*root))),
                          ('target_exclusion', inv(*target)),
                          ('known_first_column', z3.Not(inv(*known)))]:
        records.append(check(name, formula, 1000*args.seconds))
    if all(r['counterexample_query'] == 'unsat' for r in records):
        c, d, r, cn, dn, rn = z3.BitVecs('audit_c audit_d audit_r audit_cn audit_dn audit_rn', 72)
        started = z3.Bool('audit_started')
        source = c, d, r, started
        destination = cn, dn, rn, z3.BoolVal(True)
        coefficients = [z3.BitVec('audit_x_' + str(t), 5) for t in range(72)]
        bad_step = z3.And(inv(*source), physical_step(source, destination, coefficients),
                          z3.Not(inv(*destination)))
        records.append(check('inductive_step_independent_divmod', bad_step, 1000*args.seconds))
    output = {'scope': 'SMT audit only; no Lean or decimal nonexistence theorem',
              'answer': str(args.answer.resolve()), 'invariant_expression_chars': size,
              'target_port': args.port,
              'known_control_exact': True, 'checks': records,
              'all_obligations_passed': len(records) == 4 and all(
                  r['counterexample_query'] == 'unsat' for r in records)}
    args.out.write_text(json.dumps(output, indent=2) + '\n')


if __name__ == '__main__':
    main()
