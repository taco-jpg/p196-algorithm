#!/usr/bin/env python3
"""Search exact translating finite-interface cycles with variable widths.

The dynamics are deterministic between an absorbing periodic left band and a
nonneutral scalar right band. A repeated full profile includes temporal and
spatial phases; its signed displacement and both counter gains are retained.
An escape from a search cap is UNDECIDED, not a no-go result.
"""
import argparse
import itertools
import json
import time
from pathlib import Path

from moving_scalar_seam import band

HERE = Path(__file__).resolve().parent


class Dynamics:
    def __init__(self, base, left, right, clock, period):
        assert len(right) == 1
        self.b, self.T, self.clock = base, period, clock
        self.left = band(base, left, clock, period)
        self.right = band(base, right, clock, period)
        self.m = len(left)
        self.pad = 2 * self.m + 4
        assert all(row[0] != base - 1 for row in self.right['rows'])
        assert all(any(v != self.right['rows'][t][0] for v in row)
                   for t, row in enumerate(self.left['rows']))

    def step(self, t, q, core):
        """Return exact canonical output profile and signed shift.

        A periodic left row has a nonneutral cell in each tile. Padding by
        two complete tiles therefore absorbs either incoming carry before
        the kept region. The scalar right side absorbs in one cell.
        """
        b, m, T, pad = self.b, self.m, self.T, self.pad
        nt, g = (t + 1) % T, self.clock[t % len(self.clock)]
        left = self.left['rows'][t]
        right = self.right['rows'][t][0]
        lo, hi = q - pad - 1, q + len(core) + pad
        X = [left[z % m] if z < q else core[z - q] if z < q + len(core) else right
             for z in range(lo, hi)]
        c = self.left['low'][t][lo % m]
        U = []
        for x in X:
            U.append((x + c) % b)
            c = (x + c) // b
        h = self.right['high'][t][0]
        V = [0] * len(X)
        for j in range(len(X) - 1, -1, -1):
            V[j] = (X[j] + h) % b
            h = (X[j] + h) // b
        first_z = lo + 1
        Q = [U[i] + V[i - g] for i in range(1, len(X))]
        # Both guards are well beyond the only possible affected boundary
        # cells; a failed guard is an implementation failure, not a result.
        assert all(Q[i] == self.left['rows'][nt][(first_z + i) % m] for i in range(m))
        assert all(v == self.right['rows'][nt][0] for v in Q[-m:])
        l = next(i for i, x in enumerate(Q) if x != self.left['rows'][nt][(first_z + i) % m])
        r = len(Q)
        while r and Q[r - 1] == self.right['rows'][nt][0]:
            r -= 1
        r = max(r, l)
        new_q = first_z + l
        return nt, new_q, tuple(Q[l:r])


def hunt(D, max_seed, width_cap, state_cap):
    seen_global = set()
    explored, escaped, merged, cycles, positive = 0, 0, 0, [], []
    b, T, m = D.b, D.T, D.m
    for size in range(max_seed + 1):
        for seed in itertools.product(range(2 * b - 1), repeat=size):
            state = (0, 0, seed)
            path, local, q, overflow = [], {}, 0, 0
            while state not in seen_global and state not in local:
                t, phase, core = state
                if len(core) > width_cap or explored >= state_cap:
                    escaped += 1
                    break
                local[state] = len(path)
                path.append((state, q, overflow))
                explored += 1
                nt, new_q, new_core = D.step(t, q, core)
                overflow += D.clock[t % len(D.clock)]
                q = new_q
                state = (nt, q % m, new_core)
            else:
                if state in local:
                    start = local[state]
                    first, old_q, old_g = path[start]
                    cycle = path[start:]
                    gain, ones = q - old_q, overflow - old_g
                    item = dict(period=len(cycle),left_shift=gain,left_tile_gain=gain//m,
                                scalar_gain=ones-2*gain,overflow_count=ones,
                                maximum_width=max(len(v[0][2]) for v in cycle),
                                initial_phase=first[0],initial_cut_phase=first[1],
                                seed=list(seed),cycle=[dict(phase=s[0],cut=z,core=list(s[2])) for s,z,_ in cycle])
                    cycles.append(item)
                    if gain >= 0 and ones - 2 * gain >= 0 and ones > 0:
                        positive.append(item)
                        seen_global.update(local)
                        return dict(status='positive-profile',explored=explored,escaped=escaped,
                                    merged=merged,cycles=cycles,positive=positive)
                else:
                    merged += 1
            seen_global.update(local)
            if explored >= state_cap:
                return dict(status='state-cap',explored=explored,escaped=escaped,merged=merged,cycles=cycles,positive=positive)
    return dict(status='no-positive-profile-from-selected-seeds',explored=explored,escaped=escaped,
                merged=merged,cycles=cycles,positive=positive)


def main():
    p = argparse.ArgumentParser()
    p.add_argument('--max-seed', type=int, default=2)
    p.add_argument('--width-cap', type=int, default=80)
    p.add_argument('--state-cap', type=int, default=100000)
    p.add_argument('--base4-probe', action='store_true')
    p.add_argument('--out', default='profile_cycles_result.json')
    a = p.parse_args()
    fixture = json.loads((HERE/'w20_scalar_fixture.json').read_text())
    base, left, right, clock, T = 10, fixture['left_rows'][0], [8], [1,0], 24
    if a.base4_probe:
        base, left, right, clock, T = 4, [4], [2], [0,1,1,0,0,1], 6
    D = Dynamics(base,left,right,clock,T)
    start = time.monotonic()
    out = hunt(D,a.max_seed,a.width_cap,a.state_cap)
    out.update(base=base,left_word=left,right_word=right,clock=clock,phase_period=T,
               max_seed=a.max_seed,width_cap=a.width_cap,state_cap=a.state_cap,
               seconds=time.monotonic()-start,base4_probe=a.base4_probe,baseline=fixture['baseline'],
               scope='Exact profile-cycle search from selected finite seeds; cap escapes imply no exclusion.')
    Path(a.out).write_text(json.dumps(out,indent=2)+'\n')
    print(json.dumps({k:v for k,v in out.items() if k not in ('cycles','positive')}),flush=True)
    for c in out['cycles']:
        print(json.dumps({k:v for k,v in c.items() if k!='cycle'}),flush=True)


if __name__ == '__main__':
    main()
