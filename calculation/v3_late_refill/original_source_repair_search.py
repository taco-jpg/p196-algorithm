#!/usr/bin/env python3
"""Finite exact-source diagnostic, not an all-width theorem.
Fixture/semantics baseline f0226331937874c910faa84d6bf48c4f426e94a3.
Reuses simulator blob f05546d25fdfb3bf308dd8ca25a57e1114ae7762.
All tested carries are normalizations of complete attained words.
"""
import argparse, itertools, json
from pathlib import Path
import full_correlated_trace as f
parser=argparse.ArgumentParser()
parser.add_argument('--out', default=str(Path(__file__).with_suffix('.json')))
args=parser.parse_args()
rows, hits = [], []
for n in range(4):
    counts = [0, 0, 0, 0]
    for suffix in itertools.product(range(19), repeat=n):
        P = f.U(0) + list(suffix)
        N = f.advance(4, f.post_prefix(0, P))
        c = N[-3] - 13
        if c != 1:
            continue
        K = f.middle(8, f.advance(6, N))[:-3]
        A = f.left_prefix(10, f.left_odd(9, K, 1), 6)
        D = f.left_odd(11, A, 1)
        E = f.left_prefix(12, D, 9)
        if [f.low(9, K), f.low(11, A), f.low(12, D), f.low(13, E)] != [1, 0, 1, 0]:
            continue
        counts[0] += 1
        G = f.left_prefix(14, f.left_odd(13, E, 1), 17)
        if G[-1] != 16:
            continue
        counts[1] += 1
        X = f.left_odd(15, G, 1)
        Y = f.left_prefix(16, X, 8)
        Z = f.left_odd(17, Y, 1)
        T = f.left_prefix(18, Z, 13)
        inward = [f.low(15, G[:-1]), f.low(17, Y[:-1])]
        if inward == [1, 1]:
            counts[2] += 1
        match = T[-3:] == [13, 16, 12]
        if match:
            counts[3] += 1
        if len(hits) < 12 or match:
            hits.append({'suffix': suffix, 'inward': inward,
                         'tails': [v[-6:] for v in (G, X, Y, Z, T)],
                         'match': match, 'K': K})
    rows.append({'width': n, 'counts_linked_terminal16_inward11_match': counts})
    print(json.dumps(rows[-1]), flush=True)
    if any(x['match'] for x in hits):
        break
report = {'status': 'COMPUTATIONAL_EVIDENCE_ONLY',
          'sourceFamily': 'P=U0++suffix, entries 0..18',
          'baseline': 'f0226331937874c910faa84d6bf48c4f426e94a3',
          'simulatorBlob': 'f05546d25fdfb3bf308dd8ca25a57e1114ae7762',
          'summary': rows, 'hits': hits}
Path(args.out).write_text(
    json.dumps(report, indent=2) + '\n')
