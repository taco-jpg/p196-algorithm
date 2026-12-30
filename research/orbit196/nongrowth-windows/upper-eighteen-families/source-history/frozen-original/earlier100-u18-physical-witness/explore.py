#!/usr/bin/env python3
"""Untrusted finite diagnostic for the same six-step U18 prefix obligation.

The evaluator is the ordinary low/high carry projection. Distinct inward bits
are an overapproximation: accepted paths are NOT asserted to have a common
physical completion. The diagnostic is not a Lean theorem or P196 verdict.
"""
from itertools import product
from pathlib import Path
import json


def forward(word, inward):
    low = []
    carry = 0
    for x in word:
        carry, digit = divmod(x + carry, 10)
        low.append(digit)
    high = [0] * len(word)
    carry = inward
    for i in range(len(word) - 1, -1, -1):
        carry, high[i] = divmod(word[i] + carry, 10)
    if carry:
        out = (1 + low[0],) + tuple(low[i] + high[i - 1] for i in range(1, len(word)))
    else:
        out = tuple(x + y for x, y in zip(low, high))
    return out, carry


def main():
    accepted = []
    for a, b in product(range(19), repeat=2):
        for bits in product(range(2), repeat=6):
            rows = [(11, 7, 18, a, b)]
            growth = []
            for bit in bits:
                row, g = forward(rows[-1], bit)
                rows.append(row)
                growth.append(g)
            if growth != [1, 0, 0, 1, 0, 0]:
                continue
            if rows[3][0:2] != (11, 9):
                continue
            if any(x > 9 for x in rows[6]):
                continue
            accepted.append({'source': rows[0], 'inward_bits': bits, 'rows': rows})
    unique = sorted({tuple(x['source']) for x in accepted})
    by_fourth = {str(a): sorted({w[4] for w in unique if w[3] == a})
                 for a in sorted({w[3] for w in unique})}
    old_rank_hits = {(11, 7, 18, 0, b) for b in list(range(4, 10)) + list(range(13, 19))}
    old_rank_hits |= {(11, 7, 18, 9, b) for b in range(13, 19)}
    data = {'status': 'UNTRUSTED_COMPUTATION_NOT_PHYSICAL_REALIZATION',
            'condition': 'U first3=[11,7,18], growth100100, G first2=[11,9], D first5<=9',
            'path_count': len(accepted), 'source_count': len(unique),
            'sources': unique, 'by_fourth': by_fourth,
            'existing_f5_rank_hits': sorted(set(unique) & old_rank_hits),
            'paths': accepted}
    target = Path(__file__).with_name('diagnostic.json')
    target.write_text(json.dumps(data, indent=2) + '\n')
    print(json.dumps({k: v for k, v in data.items() if k not in ['paths', 'sources']}, indent=2))


if __name__ == '__main__':
    main()
