#!/usr/bin/env python3
"""Source-pinned audit of a recovered rec0 certificate and attained V3 states.

Checks supplied states only; does not regenerate the full finite-state census.
COMPUTATIONAL EVIDENCE ONLY. Lean/physical capture is a separate obligation.
"""
import argparse
import gzip
import hashlib
import importlib.util
import json
from collections import deque
from pathlib import Path

import full_correlated_trace as d


def read_json(path):
    return json.loads(gzip.decompress(path.read_bytes()) if path.suffix == '.gz'
                      else path.read_text())


def scan(word, carry):
    out = []
    for value in word:
        carry, digit = divmod(value + carry, 10)
        out.append(digit)
    return out, carry


def ring_fields(word):
    initial = int(next(x for x in reversed(word) if x != 9) > 9)
    digits, incoming, carry = [], [], initial
    for value in word:
        incoming.append(carry)
        carry, digit = divmod(value + carry, 10)
        digits.append(digit)
    assert carry == initial
    return digits, incoming


def fixed_four(rows, clock, state, port):
    t, r, v, x = state
    bulk = rows[t]
    low_bulk, low_carries = ring_fields(bulk)
    word = [bulk[(r-2) % 20], bulk[(r-1) % 20], v, x]
    low = scan(word, low_carries[(r-2) % 20])[0]
    high_digits, high_exit = scan(word[::-1], port)
    high = [(bulk[(r-3) % 20] + high_exit) % 10] + high_digits[::-1]
    out = [low[i] + high[i+1-clock[t]] for i in range(4)]
    mismatch = next((i for i in range(4)
                     if out[i] != rows[(t+1) % 8][(r-2+i) % 20]), None)
    if mismatch is None or mismatch > 2:
        return None
    shift = mismatch - 2
    return ((t+1) % 8, (r+shift) % 20, out[mismatch], out[mismatch+1]), shift


def import_checker(path):
    spec = importlib.util.spec_from_file_location('recovered_ac36_verify', path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def first_boundary(word, phase, rows, origin):
    p = next(i for i in range(origin, len(word)//2)
             if word[i] != rows[phase][(i-origin) % 20])
    return p, (phase, (p-origin) % 20, word[p], word[p+1])


def audit(archive, trace, original):
    manifest = []
    for line in (archive/'MANIFEST.sha256').read_text().splitlines():
        expected, name = line.split('  ', 1)
        actual = hashlib.sha256((archive/name).read_bytes()).hexdigest()
        assert actual == expected, name
        manifest.append({'path': name, 'sha256': actual})
    v = import_checker(archive/'verify.py')
    recurrent = read_json(archive/'certificates/recurrent.json')
    model = v.Model(recurrent)
    full = v.expand_full(read_json(archive/'certificates/left_full.json'), model)
    bottom = v.expand_recurrent(recurrent['left'], model)
    rows, clock, origin = model.rows, model.clock, recurrent['bulk_origin']
    assert recurrent['B0'] == d.B(0)
    assert all(rows[t] == d.U(t) for t in range(8))
    assert all(clock[t] == d.growth(t) for t in range(8))
    assert all(ring_fields(rows[t])[1][0] == scan(d.B(t), 0)[1]
               for t in range(8))
    checked = 0
    for state, (rank, upper, lower) in full.items():
        for port in (0, 1):
            old = model.edge('left', state, port)
            new = fixed_four(rows, clock, state, port)
            assert new == old and new is not None, (state, port, new, old)
            target, shift = new
            tr, tu, tl = full[target]
            assert tl-lower <= 22*shift+5 <= tu-upper
            assert (tr == 0 if rank == 0 else tr < rank)
            if state in bottom:
                assert target in bottom
                assert 22*shift+5 == bottom[target]-bottom[state]
            checked += 1
    results, seeds = [], set()
    for source in read_json(trace)['results']:
        observations = []
        for row in source['rows']:
            t, a, k, J = row['t'], row['outer'], row['inner'], row['junction']
            word = d.mwtm(t, J, a, k)
            pos, state = first_boundary(word, t % 8, rows, origin)
            port = scan(word[pos+2:][::-1], 0)[1]
            normalized = d.digits(word)
            assert len(normalized)-len(word) == clock[t % 8]
            following = d.add(normalized, normalized[::-1])
            qpos, qstate = first_boundary(following, (t+1) % 8, rows, origin)
            local = fixed_four(rows, clock, state, port)
            assert local == (qstate, qpos-pos), (t, state, local, qstate, qpos-pos)
            assert state in full and qstate in full
            assert pos >= origin+3
            for j in (-3, -2, -1):
                assert word[pos+j] == rows[t % 8][(pos+j-origin) % 20]
            targetJ = row['rawJunction'][20*row['leftTrim']:]
            if row['rightTrim']:
                targetJ = targetJ[:-3*row['rightTrim']]
            target_word = d.mwtm(t+1, targetJ, row['nextOuter'], row['nextInner'])
            assert following == target_word
            observations.append({'t': t, 'position': pos, 'state': state,
                                 'port': port, 'shift': qpos-pos,
                                 'nextState': qstate, 'rank': full[state][0],
                                 'potential': bottom.get(state),
                                 'physicalPairwordEquality': True})
        seeds.add(tuple(observations[0]['state']))
        results.append({'label': source['label'], 'observations': observations})
    reached, todo = set(seeds), deque(seeds)
    while todo:
        state = todo.popleft()
        for port in (0, 1):
            target, shift = fixed_four(rows, clock, state, port)
            assert target in full
            if target not in reached:
                reached.add(target)
                todo.append(target)
    original_roots = []
    for source in read_json(original)['results']:
        if source['label'] not in ('U0_plus_7', 'uniform_empty_A'):
            continue
        row = source['rows'][0]
        assert row['t'] == 4
        J = d.correlated(row['prefix'], row['neutral'], row['cap'])
        word = d.mwtm(4, J, 8, row['inner'])
        pos, state = first_boundary(word, 4, rows, origin)
        assert state in full and pos == 39+20*8+19
        original_roots.append({'label': source['label'], 'state': state,
                               'sourcePrefix': word[39+20*8:pos+2]})
    root_set = {tuple(x['state']) for x in original_roots}
    assert root_set == {(4, 19, 0, 17), (4, 19, 0, 18)}
    closed, todo = set(root_set), deque(root_set)
    while todo:
        state = todo.popleft()
        for port in (0, 1):
            target, shift = fixed_four(rows, clock, state, port)
            assert target in full
            if target not in closed:
                closed.add(target)
                todo.append(target)
    phi = dict(bottom)
    for state in sorted(closed-set(bottom), key=lambda s: full[s][0]):
        values = []
        for port in (0, 1):
            target, shift = fixed_four(rows, clock, state, port)
            values.append(phi[target]-22*shift-5)
        assert values[0] == values[1]
        phi[state] = values[0]
    assert len(closed) == 943
    assert min(phi[s] for s in closed) == 0
    assert max(phi[s] for s in closed) == 51
    for state in closed:
        for port in (0, 1):
            target, shift = fixed_four(rows, clock, state, port)
            assert target in closed and 22*shift+5 == phi[target]-phi[state]
    return {'status': 'COMPUTATIONAL_EVIDENCE_ONLY', 'sourcePin': d.SOURCE_PIN,
            'archiveManifest': manifest, 'bulkRowsEqualFrozenU': True,
            'fixedFourSuppliedEdgesChecked': checked,
            'initialStates': sorted(seeds), 'reachableCount': len(reached),
            'reachableAllRecurrent': reached <= set(bottom),
            'reachableStates': [{'state': state, 'rank': full[state][0],
                                 'potential': bottom.get(state)}
                                for state in sorted(reached)],
            'originalRoots': original_roots,
            'originalClosedStates': [{'state': s, 'potential': phi[s]}
                                     for s in sorted(closed)],
            'results': results}


if __name__ == '__main__':
    parser = argparse.ArgumentParser()
    parser.add_argument('--archive', type=Path, required=True)
    parser.add_argument('--trace', type=Path, required=True)
    parser.add_argument('--original', type=Path, required=True)
    parser.add_argument('--out', type=Path, required=True)
    args = parser.parse_args()
    result = audit(args.archive, args.trace, args.original)
    args.out.write_text(json.dumps(result, indent=2)+'\n')
    print(json.dumps({k: result[k] for k in ('status', 'fixedFourSuppliedEdgesChecked',
                                            'initialStates', 'reachableCount',
                                            'reachableAllRecurrent')}))
    for r in result['results']:
        print(json.dumps({'label': r['label'], 'rows': len(r['observations']),
                          'first': r['observations'][0], 'last': r['observations'][-1]}))
