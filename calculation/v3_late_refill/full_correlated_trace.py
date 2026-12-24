#!/usr/bin/env python3
"""Finite full-correlated diagnostic. Computational evidence, not a Lean proof.
Reads repository definitions; checks full mwNextJ and ordinary decimal steps.
No all-time, cycle, or source-renewal claim follows from finite acceptance.
"""
import argparse
import ast
import json
import os
from pathlib import Path
SCRIPT_ROOT = Path(__file__).resolve().parent
BASE = Path(os.environ.get('P196_SOURCE_ROOT', str(Path(__file__).resolve().parents[2] / 'lean' / 'P196')))
SOURCE_PIN = 'f0226331937874c910faa84d6bf48c4f426e94a3'

def literal_table(name):
    s = (BASE / 'N76AssemblyMod11/Data.lean').read_text()
    a = s.index('[', s.index(':=', s.index('def ' + name + ' ')))
    depth = 0
    for b in range(a, len(s)):
        depth += (s[b] == '[') - (s[b] == ']')
        if depth == 0: return ast.literal_eval(s[a:b + 1])
    raise ValueError(name)

ROOTS, OUTERS, INNERS = [literal_table(n) for n in ('rootHeads', 'outerBands', 'innerBands')]
RIGHT = [1, 0, 1, 0, 0, 0]
def B(t): return ROOTS[t % 8]
def U(t): return OUTERS[t % 8]
def V(t): return INNERS[t % 6]
def C(t): return [V(t)[j % 3] for j in range((2 + (t + 1) // 2) % 6)]
def growth(t): return 1 - t % 2
def pc(t): return 1 + (len(C(t)) + growth(t)) // 6
def dual(R): return [18 - x for x in R[::-1]]
def buffer(t): return dual(V(t))
def add(A, Z): return [a + z for a, z in zip(A, Z)]
def norm(A, c):
    d = []
    for x in A:
        d.append((x + c) % 10)
        c = (x + c) // 10
    return d, c
def cu(t): return norm(U(t), norm(B(t), 0)[1])[1]
def low(t, P): return norm(P, cu(t))[1]
def high(t, R): return norm(R[::-1], RIGHT[t % 6])[1]
def cap_in(t, R): return 1 - high(t, R)
def exit_low(t, R): return norm(R, cap_in(t, R))[1]
def left_odd(t, P, d): return add(norm(P, cu(t))[0], norm(P[::-1], d)[0][::-1])
def left_prefix(t, P, w):
    lo, lc = norm(P, cu(t))
    hi, hc = norm(P[::-1], w // 10)
    return add(lo + [(w + lc) % 10], [norm(U(t)[::-1], hc)[0][0]] + hi[::-1])
def middle(t, P): return left_prefix(t, P, buffer(t)[0])
def advance(t, P): return left_odd(t + 1, middle(t, P), 1)
def returned_prefix(t, P): return left_odd(t + 1, middle(t, P) + buffer(t + 1), 1)
def post_prefix(s, P): return advance(s + 2, returned_prefix(s, P + [14, 14]))
def odd_prefix(t, P, R): return left_odd(t, P, 1 - exit_low(t, R))
def even_prefix(t, P, R):
    lo, lc = norm(P, cu(t))
    hi, hc = norm(P[::-1], 1 - exit_low(t, R))
    return add(lo + [(18 - R[-1] + lc) % 10], [norm(U(t)[::-1], hc)[0][0]] + hi[::-1])
def left_port(t, d): return add(norm(U(t), cu(t))[0], norm(U(t)[::-1], d)[0][::-1])

def cap(t, R):
    h, d = norm(R[::-1], RIGHT[t % 6])
    e = 1 - d
    l, z = norm(R, e)
    nxt = add(l, h[::-1] if t % 2 else [9 * (1 - d)] + h[::-1])
    if t % 2:
        port = add(norm(V(t), z)[0], norm(V(t)[::-1], RIGHT[t % 6])[0][::-1])
    else:
        x, c = R[-1], norm(R[:-1], e)[1]
        port = add(norm(V(t), (x + c) // 10)[0], [(x + RIGHT[t % 6]) % 10] + norm(V(t)[::-1], RIGHT[t % 6])[0][1:][::-1])
    return {'next': nxt, 'port': port, 'high': d, 'exit': z, 'inlet': e}
def correlated(P, q, R): return P + dual(R) + [9] * q + R

def mw_next_j(t, J):
    db, eb = norm(B(t), 0)
    xu, cU = norm(U(t), eb)
    yu = norm(U(t), cU)[0]
    dj, ej = norm(J, cU)
    xv, cV = norm(V(t), ej)
    dc, ec = norm(C(t), cV)
    xvb, cVb = norm(V(t)[::-1], ec)
    yvb = norm(V(t)[::-1], cVb)[0]
    djb, ejb = norm(J[::-1], cVb)
    xub, cUb = norm(U(t)[::-1], ejb)
    yub = norm(U(t)[::-1], cUb)[0]
    dbb, gam = norm(B(t)[::-1], cUb)
    assert gam == growth(t)
    return add(yu + dj + xv, yub[:gam][::-1] + (djb + xub)[::-1] + yvb[gam:][::-1])
def mwtm(t, J, a, k):
    return B(t) + U(t) * a + J + V(t) * k + C(t) + V(t)[::-1] * k + J[::-1] + U(t)[::-1] * a + B(t)[::-1]
def digits(A):
    d, c = norm(A, 0)
    while c:
        d.append(c % 10)
        c //= 10
    while d and d[-1] == 0: d.pop()
    return d
def ordinary_check(t, J, Jnext, a, k, knext):
    d = digits(mwtm(t, J, a, k))
    return {'nonpal': d != d[::-1], 'ordinaryStep': digits(add(d, d[::-1])) == digits(mwtm(t + 1, Jnext, a, knext))}
def initial_cap():
    r = [8, 12, 9, 2, 9, 10]
    for t in (2, 3):
        data = cap(t, r)
        assert data['port'] == V(t + 1)
        r = data['next']
    return r

def trace(label, P0, limit=80, neutral=240, inner=120):
    P, R, q, k = post_prefix(0, P0) + buffer(4), initial_cap(), neutral + 3, inner
    rows = []
    for t in range(4, limit + 1):
        J = correlated(P, q, R)
        row = {'t': t, 'prefix': P, 'cap': R, 'neutral': q, 'inner': k,
               'outsideLow': low(t, P), 'requiredOutsideLow': 1 - RIGHT[t % 6],
               'reserve': 2 * len(R) + q + 6 * k + len(C(t))}
        rows.append(row)
        assert P and R and all(0 <= x <= 18 for x in P + R)
        data = cap(t, R)
        row.update({'capData': data, 'junctionLow': low(t, P + dual(R)),
                    'leftExit': norm(P[::-1], 1 - data['exit'])[1],
                    'requiredLeftExit': norm(U(t)[::-1], 0)[1]})
        if low(t, P) != 1 - RIGHT[t % 6]:
            row['failure'] = 'OUTSIDE_LOW_OPPOSITION'
            row['actualOppositionSum'] = low(t, P + dual(R)) + high(t, R)
            break
        if t % 2:
            lp = left_port(t, row['leftExit'])
            row['actualLeftPort'] = lp
            if lp != U(t + 1):
                row['failure'] = 'ODD_LEFT_PORT'
                row['requiredLeftPort'] = U(t + 1)
                break
            rawP, rawq = odd_prefix(t, P, R), q
        else:
            if q == 0:
                row['failure'] = 'NO_NEUTRAL_STOCK_FOR_EVEN_EDGE'
                break
            rawP, rawq = even_prefix(t, P, R), q - 1
        rawR, port = data['next'], data['port']
        rawExpected = U(t + 1) + correlated(rawP, rawq, rawR) + port
        row['fullRawEquation'] = mw_next_j(t, J) == rawExpected
        if not row['fullRawEquation']:
            row['failure'] = 'FULL_RAW_EQUATION'
            break
        body, j, p = rawR + port, 0, 0
        while body and body[0] == 9:
            body.pop(0)
            j += 1
        # Follow the existing FiveEdges source gauge exactly: the physical
        # phase6 edge absorbs its genuine port at trim0.  At phase9 this
        # gives the attained nine-symbol source and the proved trim2 refund.
        p_limit = ([1, 1, 0, 1, 1][t - 4] if 4 <= t <= 8 else len(body))
        while p < p_limit and len(body) > 3 and body[-3:] == V(t + 1):
            body, p = body[:-3], p + 1
        row.update({'rawPrefix': rawP, 'neutralRefund': j, 'rightTrim': p,
                    'candidateCap': body, 'actualPortDual': dual(port)})
        if p == 0:
            row['actualPrefixSuffix'] = rawP[-len(port):]
            row['dualPortPresent'] = rawP[-len(port):] == dual(port)
            if not row['dualPortPresent']:
                row['failure'] = 'NON_V_PORT_COMPLEMENT'
                break
            Pnext = rawP[:-len(port)]
        else:
            Pnext = rawP + dual(V(t + 1)) * (p - 1)
        qnext, knext = rawq + 2 * j, k + p + pc(t) - 2
        Jnext = correlated(Pnext, qnext, body)
        row['exactRecut'] = rawExpected == U(t + 1) + Jnext + V(t + 1) * p
        row['nextNeutral'], row['nextInner'] = qnext, knext
        if not row['exactRecut']:
            row['failure'] = 'EXACT_RECUT'
            break
        if min(k, knext) < 2:
            row['failure'] = 'INNER_BAND_STOCK'
            break
        row.update(ordinary_check(t, J, Jnext, 2, k, knext))
        if not row['ordinaryStep'] or not row['nonpal']:
            row['failure'] = 'ORDINARY_STEP_OR_NONPAL'
            break
        P, R, q, k = Pnext, body, qnext, knext
    phase9 = next(x for x in rows if x['t'] == 9)
    assert phase9['cap'] == [4, 5, 7, 15, 9, 2, 2, 5, 5]
    assert phase9['rightTrim'] == 2 and phase9['neutralRefund'] == 1
    return {'label': label, 'initialP': P0, 'status': rows[-1].get('failure', 'FINITE_LIMIT'), 'rows': rows}

if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--out', default=str(SCRIPT_ROOT / 'full_correlated_trace.json'))
    parser.add_argument('--limit', type=int, default=80)
    args = parser.parse_args()
    cases = [('U0_plus_7', U(0) + [7]), ('uniform_empty_A', U(0) + [16, 4, 7]),
             ('uniform_A_0', U(0) + [0, 16, 4, 7]), ('uniform_A_18', U(0) + [18, 16, 4, 7]),
             ('uniform_A_9_9', U(0) + [9, 9, 16, 4, 7])]
    results = [trace(label, P, args.limit) for label, P in cases]
    payload = {'status': 'COMPUTATIONAL_EVIDENCE_ONLY',
               'scope': 'Finite complete correlated diagnosis; no all-time claim',
               'sourcePin': SOURCE_PIN, 'definitionsRoot': str(BASE), 'results': results}
    Path(args.out).write_text(json.dumps(payload, indent=2) + '\n')
    for result in results:
        last = result['rows'][-1]
        print(json.dumps({'label': result['label'], 'status': result['status'], 't': last['t'],
                          'prefixSuffix': last['prefix'][-12:], 'cap': last['cap'],
                          'port': last.get('capData', {}).get('port'),
                          'rawPrefixSuffix': last.get('rawPrefix', [])[-12:],
                          'dualPort': last.get('actualPortDual'), 'outsideLow': last['outsideLow'],
                          'requiredOutsideLow': last['requiredOutsideLow']}))
