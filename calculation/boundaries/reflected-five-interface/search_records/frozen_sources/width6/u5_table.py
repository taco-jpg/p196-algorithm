#!/usr/bin/env python3
"""Reconstruct the existing Run425 U5 cycle without enumerating its state graph.

The JSON is a conditional periodic bulk/centre interface, not a rooted orbit.
"""
from pathlib import Path
import json

CLOCK = '1010001000101010010100010001100010001000011100001010101010101010101010101010101011000010101001010101010101011000010101000100'
INITIAL_U = [17, 8, 17, 12, 12]


def require(x, message):
    if not x:
        raise ValueError(message)


def normalize(word, incoming):
    digits, carries = [], [incoming]
    for coefficient in word:
        v = coefficient + carries[-1]
        digits.append(v % 10)
        carries.append(v // 10)
    return digits, carries


def cyclic_normalize(U):
    choices = []
    for incoming in (0, 1):
        digits, carries = normalize(U, incoming)
        if carries[-1] == incoming:
            choices.append((digits, carries))
    require(len(choices) == 1, 'Bulk lacks a unique cyclic carry.')
    return choices[0]


def interior(U, r, parity, copies):
    half = U * copies + U[:r]
    return half + ([U[r]] if parity else []) + half[::-1]


def main():
    require(len(CLOCK) == 124 and CLOCK.count('1') == 50, 'Clock transcription mismatch.')
    U, axis, parity, cap, copies_added = INITIAL_U[:], 2, 1, 1, 0
    rows = []
    for t, bit in enumerate(CLOCK):
        gamma = int(bit)
        require(all(U[i] == U[(axis - i) % 5] for i in range(5)), 'Reflection-axis mismatch.')
        require(cap == (3 * (axis + 1 - parity)) % 5, 'Cap/axis phase mismatch.')
        require(not parity or U[cap] % 2 == 0, 'Illegal odd midpoint coefficient.')
        digits, carries = cyclic_normalize(U)
        lower, upper, lag = carries[0], carries[(axis + 1) % 5], digits[(axis + 1) % 5]
        next_U = [digits[i] + digits[(axis + gamma - i) % 5] for i in range(5)]
        next_axis = (axis + gamma) % 5
        next_parity = (parity + gamma) % 2
        half_growth = (parity + gamma) // 2
        next_cap = (cap + half_growth) % 5
        gain = (cap + half_growth) // 5
        bulk_safe = (max(U) >= 10) if gamma == 0 else any(x not in (0, 11) for x in U)
        require(bulk_safe or gamma == 0, 'Unexpected growth safety obligation.')
        require(next_cap == (3 * (next_axis + 1 - next_parity)) % 5,
                'Next cap congruence mismatch.')

        # Independent finite realization checks of the table convention:
        # normalize an entire centre interval and reflect its actual digits.
        # On growth, the single exterior lag digit is appended explicitly.
        for n in (1, 2):
            word = interior(U, cap, parity, n)
            require(word == [U[i % 5] for i in range(len(word))], 'Source interval is not periodic.')
            ds, cs = normalize(word, lower)
            require(cs[-1] == upper, 'Upper port orientation mismatch.')
            if gamma:
                ds.append(lag)
            daughter = [a + b for a, b in zip(ds, reversed(ds))]
            require(daughter == interior(next_U, next_cap, next_parity, n + gain),
                    f'Centre reconstruction mismatch at phase {t}, stock {n}.')

        rows.append(dict(phase=t, gamma=gamma, bulk=U, axis=axis, parity=parity,
            cap=U[:cap], cap_length=cap, midpoint=U[cap] if parity else None,
            normalized=digits, carries=carries, low=lower, high=upper,
            lag=lag if gamma else None, next_bulk=next_U, next_axis=next_axis,
            next_parity=next_parity, next_cap_length=next_cap, counter_gain=gain,
            needs_exterior_guard=not bulk_safe))
        U, axis, parity, cap = next_U, next_axis, next_parity, next_cap
        copies_added += gain
    require((U, axis, parity, cap) == (INITIAL_U, 2, 1, 1), 'Bulk/centre does not close.')
    require(copies_added == 5, 'Wrong returned stock gain.')
    out = dict(status='CONDITIONAL_INTERFACE_ONLY', provenance='Existing agent411 Run425, issue476 comment7123892921',
        period=124, overflows=50, clock=CLOCK, spatial_period=5, gain=5,
        initial_bulk=INITIAL_U, initial_halfcap=[17], initial_midpoint=8,
        low=[r['low'] for r in rows], high=[r['high'] for r in rows],
        lag=[r['lag'] for r in rows], rows=rows,
        exterior_guard_phases=[r['phase'] for r in rows if r['needs_exterior_guard']],
        claims_excluded=['rooted exterior', 'ordinary infinite orbit', 'decimal Lychrel witness'])
    path=Path(__file__).with_name('target.json')
    path.write_text(json.dumps(out, indent=2)+'\n')
    print(json.dumps({k:out[k] for k in ['status','period','overflows','spatial_period','gain']}))
    print('Target written:',path)


if __name__ == '__main__':
    main()
