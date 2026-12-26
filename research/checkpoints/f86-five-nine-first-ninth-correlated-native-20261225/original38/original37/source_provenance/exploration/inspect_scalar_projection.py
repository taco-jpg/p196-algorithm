"""Data-only projection of the accepted FiveNine carry equations.

This is a 96-assignment forward scalar check, not an orbit search, inverse
census, Lean proof, or existence witness for a complete decimal word.
"""
from pathlib import Path
import hashlib
import itertools
import json

ROOT = Path(__file__).resolve().parent

def label_class(x):
    if x in (2, 7):
        return 1
    if x == 9:
        return 2
    if x in (10, 11, 14, 15, 16):
        return 3
    if x in (12, 17):
        return 4
    return 0

def compatible(x, y):
    if not (0 <= x < 19 and 0 <= y < 19 and x % 5 != 3 and y % 5 != 3):
        return False
    cx, cy = label_class(x), label_class(y)
    return (cx == 0 or
            (cx == 1 and cy in (0, 1)) or
            (cx == 2 and cy != 1) or
            (cx == 3 and cy in (0, 2, 3)) or
            (cx == 4 and cy in (0, 2)))

rows = []
before_compatibility = []
for x in range(4, 10):
    for a, b, c, e in itertools.product(range(2), repeat=4):
        # U6=x.  a,b,c,e are the SAME reflected carries at L-7
        # for U,T,R,Q respectively.
        if (x + a) // 10 != 0:
            continue
        y = x % 10 + (x + a) % 10
        if (y + b) // 10 != 1:
            continue
        z = (y + 1) % 10 + (y + b) % 10
        w = (z + c) // 10
        if w not in (0, 1):
            continue
        # This range is already implied by the three displayed carry
        # equations; it is not an extra filter in the new scalar lemma.
        assert ((w == 0 and 4 <= x <= 7) or (w == 1 and 7 <= x <= 9))
        q6 = (z + 1) % 10 + (z + c) % 10
        q5 = 16 + w
        high_q6 = (q6 + e) // 10
        low_q7 = (q6 + 1) // 10
        b5 = 14 + w
        b6 = q6 + q5 + 1 + high_q6 - 10 * (low_q7 + 1)
        if not (0 <= b6 <= 18):
            raise AssertionError("The forward growth emission left 0..18")
        row = dict(U6=x, high_U7=a, high_T7=b, high_R7=c, high_Q7=e,
                   T6=y, R6=z, high_R6=w, Q5=q5, Q6=q6,
                   high_Q6=high_q6, low_Q7=low_q7, B5=b5, B6=b6)
        before_compatibility.append(row)
        if compatible(b5, b6):
            rows.append(row)

support = sorted({(r['Q5'], r['U6'], r['Q6']) for r in rows})
expected = sorted(
    [(16, 4, 2)] + [(16, 5, q) for q in [3, 4, 7, 8, 9]] +
    [(16, 6, q) for q in [11, 12, 13, 16, 17, 18]] + [(16, 7, 9)] +
    [(17, 7, q) for q in [1, 2, 3, 6]] +
    [(17, 8, q) for q in [7, 8, 10, 11, 12]] +
    [(17, 9, q) for q in [15, 16, 17]])
assert support == expected
record = {
    'schema': 1,
    'status': 'FINITE_FORWARD_SCALAR_INSPECTION_ONLY',
    'input_assignments': 6 * 2 ** 4,
    'before_compatibility': len(before_compatibility),
    'after_compatibility': len(rows),
    'distinct_correlated_triples': len(support),
    'triples_order': ['Q5', 'U6', 'Q6'],
    'triples': support,
    'retained_scalar_assignments': rows,
    'all_accepted_carry_assignments': before_compatibility,
    'accepted_source_sha256': '71b3948aa4f99f52d542328affd0017edc21c33ec778d95ba544258e8b701e50',
    'accepted_evidence_commit': 'fb8a11dd5cdbe527c61443521406fd5b93115bd2',
    'necessary_not_sufficient': True,
    'actual_word_or_orbit_witness_claimed': False,
    'native_proof_processes': 0,
    'script_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
}
destination = ROOT / 'SCALAR_PROJECTION_INSPECTION.json'
destination.write_text(json.dumps(record, indent=2) + '\n')
print(json.dumps({k: record[k] for k in ['status', 'input_assignments', 'before_compatibility',
                                      'after_compatibility', 'distinct_correlated_triples', 'triples']}))
