#!/usr/bin/env python3
"""Exact returned moving seam between a rooted absorbing band and a scalar.

The unknown junction has fixed width in a moving frame. A prescribed binary
mask translates the frame; the two spatially anchored bands and both carries
are retained at every phase. A model is a complete two-counter candidate,
not a finite survival trajectory. No claim is made from UNKNOWN/timeout.
"""
import argparse
import json
import time
from pathlib import Path

import z3

HERE = Path(__file__).resolve().parent


def band(base, word, clock, period):
    rows, low, high, dl, dh = [], [], [], [], []
    w = list(word)
    m = len(w)
    for t in range(period):
        assert any(v != base - 1 for v in w), 'Neutral wires need explicit port data.'
        c = 0
        for _ in range(2):
            for v in w:
                c = (v + c) // base
        cs, us = [], []
        for v in w:
            cs.append(c)
            us.append((v + c) % base)
            c = (v + c) // base
        assert c == cs[0]
        hs, vs = [None] * m, [None] * m
        h = 0
        for _ in range(2):
            for v in w[::-1]:
                h = (v + h) // base
        for j in range(m - 1, -1, -1):
            vs[j] = (w[j] + h) % base
            h = (w[j] + h) // base
            hs[j] = h  # carry at the cut immediately before j
        rows.append(w)
        low.append(cs)
        high.append(hs)
        dl.append(us)
        dh.append(vs)
        g = clock[t % len(clock)]
        w = [us[j] + vs[(j - g) % m] for j in range(m)]
    assert w == rows[0], 'Band does not close at the requested period.'
    return dict(rows=rows, low=low, high=high, dl=dl, dh=dh)


def balanced_mask():
    # Advance at five of thirteen overflow phases, avoiding an arbitrary
    # secular drift of the band-length offset within each 26-step block.
    return [((j + 1) * 5 // 13 - j * 5 // 13) if parity == 0 else 0
            for j in range(13) for parity in range(2)]


def charge_gate(base, left, right, clock, mask, period):
    """Moving-window specialization of the existing mod-(base-1) flux.

    For scalar right row s, normalized digit a, shift alpha and left cut q,
    sum(J_next) = 2 sum(J) + F (mod base-1), with
    F = C_left-H_left + g*(Y_left-a) + alpha*(2*a-W_next[q]).
    The weighted sum of F must vanish when the finite junction returns.
    This is a necessary gate, not a cycle construction.
    """
    assert len(right) == 1
    mod = base - 1
    assert pow(2, period, mod) == 1
    B, R = band(base, left, clock, period), band(base, right, clock, period)
    q, total, terms = 0, 0, []
    for t in range(period):
        alpha, g = mask[t % len(mask)], clock[t % len(clock)]
        a = R['dl'][t][0]
        f = (B['low'][t][q % len(left)] - B['high'][t][q % len(left)]
             + g * (B['dh'][t][(q-1) % len(left)] - a)
             + alpha * (2*a-B['rows'][(t+1) % period][q % len(left)]))
        weighted = pow(2, -(t+1), mod) * f % mod
        total = (total + weighted) % mod
        terms.append(weighted)
        q += alpha
    return dict(modulus=mod,weighted_residue=total,necessary_pass=(total==0))


def build(base, left, right, clock, mask, period, width, timeout):
    assert width > 0 and period % len(clock) == period % len(mask) == 0
    assert set(clock) <= {0, 1} and set(mask) <= {0, 1}
    LB = band(base, left, clock, period)
    RB = band(base, right, clock, period)
    q = [0]
    for t in range(period):
        q.append(q[-1] + mask[t % len(mask)])
    assert q[-1] % len(left) == q[-1] % len(right) == 0
    bits = (2 * base).bit_length()
    S = z3.SolverFor('QF_BV')
    S.set(timeout=int(timeout * 1000))
    X = [[z3.BitVec(f'x_{t}_{i}', bits) for i in range(width)] for t in range(period)]
    C = [[z3.Bool(f'c_{t}_{i}') for i in range(width + 1)] for t in range(period)]
    H = [[z3.Bool(f'h_{t}_{i}') for i in range(width + 1)] for t in range(period)]
    U = [[z3.BitVec(f'u_{t}_{i}', bits) for i in range(width)] for t in range(period)]
    V = [[z3.BitVec(f'v_{t}_{i}', bits) for i in range(width)] for t in range(period)]
    bv = lambda n: z3.BitVecVal(n, bits)
    bit = lambda v: z3.If(v, bv(1), bv(0))
    val = lambda B, key, t, i: B[key][t % period][i % len(B['rows'][0])]
    for t in range(period):
        nt, a, g, cut = (t + 1) % period, mask[t % len(mask)], clock[t % len(clock)], q[t]
        S.add(C[t][0] == bool(val(LB, 'low', t, cut)))
        S.add(H[t][0] == bool(val(LB, 'high', t, cut)))
        S.add(C[t][width] == bool(val(RB, 'low', t, cut + width)))
        S.add(H[t][width] == bool(val(RB, 'high', t, cut + width)))
        for i in range(width):
            S.add(z3.ULE(X[t][i], bv(2 * base - 2)))
            S.add(z3.ULE(U[t][i], bv(base - 1)), z3.ULE(V[t][i], bv(base - 1)))
            S.add(X[t][i] + bit(C[t][i]) == U[t][i] + bv(base) * bit(C[t][i + 1]))
            S.add(X[t][i] + bit(H[t][i + 1]) == V[t][i] + bv(base) * bit(H[t][i]))
            partner = V[t][i] if not g else (V[t][i - 1] if i else bv(val(LB, 'dh', t, cut - 1)))
            target = X[nt][i - a] if i >= a else bv(val(LB, 'rows', nt, cut + i))
            S.add(target == U[t][i] + partner)
        z = cut + width
        partner = V[t][-1] if g else bv(val(RB, 'dh', t, z))
        target = X[nt][-1] if a else bv(val(RB, 'rows', nt, z))
        S.add(target == bv(val(RB, 'dl', t, z)) + partner)
    return S, X, C, H, LB, RB, q


def check_local(data):
    """Check every returned edge over integers, independently of Z3 terms."""
    b, T, K = data['base'], data['period'], data['width']
    clock, mask = data['clock'], data['mask']
    B = band(b, data['left_word'], clock, T)
    R = band(b, data['right_word'], clock, T)
    X, C, H = data['junction'], data['low_carries'], data['high_carries']
    q = 0
    val = lambda B, key, t, i: B[key][t % T][i % len(B['rows'][0])]
    for t in range(T):
        a, g, nt = mask[t % len(mask)], clock[t % len(clock)], (t + 1) % T
        assert C[t][0] == val(B, 'low', t, q) and H[t][0] == val(B, 'high', t, q)
        assert C[t][-1] == val(R, 'low', t, q + K) and H[t][-1] == val(R, 'high', t, q + K)
        u, v = [], []
        for i, x in enumerate(X[t]):
            assert 0 <= x <= 2 * b - 2
            assert (x + C[t][i]) // b == C[t][i + 1]
            assert (x + H[t][i + 1]) // b == H[t][i]
            u.append((x + C[t][i]) % b)
            v.append((x + H[t][i + 1]) % b)
        for i in range(K):
            partner = v[i] if not g else (v[i - 1] if i else val(B, 'dh', t, q - 1))
            target = X[nt][i - a] if i >= a else val(B, 'rows', nt, q + i)
            assert u[i] + partner == target
        z = q + K
        partner = v[-1] if g else val(R, 'dh', t, z)
        target = X[nt][-1] if a else val(R, 'rows', nt, z)
        assert val(R, 'dl', t, z) + partner == target
        q += a
    return True


def check_rooted_model(data, fixture):
    """Literal normalization checks for the proposed whole two-counter family.

    The all-width implication additionally uses the checked endpoint carry
    tables. Samples here verify root alignment, centre and lag conventions.
    """
    assert len(data['right_word']) == 1
    b, T, K = data['base'], data['period'], data['width']
    G, A, X = data['clock'], data['mask'], data['junction']
    L = band(b, data['left_word'], G, T)
    R = band(b, data['right_word'], G, T)
    B = fixture['exterior']
    assert fixture['left_rows'] == L['rows'][:len(fixture['left_rows'])]
    checks = 0
    for copies in (1, 3):
        for initial_length in (data['minimum_scalar_length'], data['minimum_scalar_length'] + 3):
            q, scalar_length = 20 * copies, initial_length
            for t in range(T):
                nt, g, a = (t + 1) % T, G[t % len(G)], A[t % len(A)]
                left = B[t % len(B)] + [L['rows'][t][j % 20] for j in range(q)] + X[t]
                P = left + R['rows'][t] * scalar_length + left[::-1]
                ds, carry = [], 0
                for p in P:
                    v = p + carry
                    ds.append(v % b)
                    carry = v // b
                assert carry == g
                if carry:
                    ds.append(carry)
                Q = [u + v for u, v in zip(ds, ds[::-1])]
                q += a
                scalar_length += g - 2 * a
                left_next = B[nt % len(B)] + [L['rows'][nt][j % 20] for j in range(q)] + X[nt]
                target = left_next + R['rows'][nt] * scalar_length + left_next[::-1]
                assert Q == target, (copies, initial_length, t)
                assert ds != ds[::-1]
                checks += 1
    return checks


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--width', type=int, default=16)
    ap.add_argument('--timeout', type=float, default=55)
    ap.add_argument('--out', default='moving_seam_result.json')
    ap.add_argument('--control', action='store_true')
    ap.add_argument('--band-control', action='store_true')
    args = ap.parse_args()
    fixture = json.loads((HERE / 'w20_scalar_fixture.json').read_text())
    base, left, right, clock, mask, T = 10, fixture['left_rows'][0], [8], [1, 0], balanced_mask(), 312
    if args.control:
        # The same phase-varying scalar on both sides gives an exact positive
        # local seam control, not a rooted decimal witness.
        base, left, right, clock, mask, T = 4, [4], [4], [0, 1, 1, 0, 0, 1], [0, 1, 0, 0, 0, 0], 6
    if args.band_control:
        assert not args.control
        right, mask, T = left, [1,0], 40
    start = time.monotonic()
    S, X, C, H, LB, RB, q = build(base, left, right, clock, mask, T, args.width, args.timeout)
    if args.band_control:
        # Known nonconstant, spatially periodic field. This exercises both
        # carry tables, changing cut phases and the one-column overflow lag.
        for t in range(T):
            for i in range(args.width):
                S.add(X[t][i] == LB['rows'][t][(q[t]+i) % len(left)])
    built = time.monotonic()
    print(json.dumps(dict(stage='built',period=T,width=args.width,seconds=built-start)), flush=True)
    answer = S.check()
    elapsed = time.monotonic() - built
    G = sum(clock) * (T // len(clock))
    length_offset, lowest = 0, 0
    for t in range(T):
        length_offset += clock[t % len(clock)] - 2 * mask[t % len(mask)]
        lowest = min(lowest, length_offset)
    data = dict(baseline=fixture['baseline'],base=base,period=T,width=args.width,
                clock=clock,mask=mask,left_word=left,right_word=right,
                left_shift=q[-1],left_tile_gain=q[-1]//len(left),
                status=str(answer),seconds=elapsed,
                control=args.control or args.band_control,
                control_kind='identical-W20-field' if args.band_control else 'identical-scalar-field' if args.control else None,
                scope='Exact fixed-width returned moving junction; prescribed binary translation mask.')
    if len(right) == 1:
        data['scalar_gain'] = G-2*q[-1]
        data['minimum_scalar_length'] = 1-lowest
        data['charge_gate'] = charge_gate(base,left,right,clock,mask,T)
    else:
        data['formal_mirrored_length_balance'] = G-2*q[-1]
    if answer == z3.sat:
        M = S.model()
        data['junction'] = [[M.eval(v).as_long() for v in row] for row in X]
        data['low_carries'] = [[int(z3.is_true(M.eval(v))) for v in row] for row in C]
        data['high_carries'] = [[int(z3.is_true(M.eval(v))) for v in row] for row in H]
        data['local_verified'] = check_local(data)
        if not data['control']:
            data['rooted_arithmetic_checks'] = check_rooted_model(data, fixture)
    elif answer == z3.unknown:
        data['reason'] = S.reason_unknown()
    Path(args.out).write_text(json.dumps(data, indent=2) + '\n')
    print(json.dumps({k:v for k,v in data.items() if k not in ('junction','low_carries','high_carries')}), flush=True)


if __name__ == '__main__':
    main()
