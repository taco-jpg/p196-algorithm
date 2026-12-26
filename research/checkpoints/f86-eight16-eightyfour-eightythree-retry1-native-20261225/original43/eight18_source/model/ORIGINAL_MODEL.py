"""New eleven-coordinate extension of the SAME Eight (4,9) branch.

This finite necessary-condition model neither constructs a word nor executes Lean.
The original nine-column third-growth diagnostic and Eight42 tables are not run.
Each boundary bit belongs to the actual row whose transform consumes it.
"""
from itertools import product
import json

def low(p):
    result = [0]
    for value in p[:-1]:
        result.append((value + result[-1]) // 10)
    return result

def high(p, boundary):
    result = [0] * (len(p) + 1)
    result[-1] = boundary
    for i in reversed(range(len(p))):
        result[i] = (p[i] + result[i + 1]) // 10
    return result

def ng(p, boundary):
    lo, hi = low(p), high(p, boundary)
    return [(value + lo[i]) % 10 + (value + hi[i + 1]) % 10
            for i, value in enumerate(p)]

def grow(p, boundary):
    lo, hi = low(p), high(p, boundary)
    return [(value + lo[i]) % 10 +
            (1 if i == 0 else (p[i - 1] + hi[i]) % 10)
            for i, value in enumerate(p)]

def future(z, w, bits):
    U = [1, 7, 15, 10, 9, 8, 3, 4, 9, z, w]
    T = ng(U, bits[0])
    R = ng(T, bits[1])
    Q = ng(R, bits[2])
    B = grow(Q, bits[3])
    C = ng(B, bits[4])
    D = ng(C, bits[5])
    return U, T, R, Q, B, C, D

def inspect():
    incoming = []
    future_rows = []
    for a8, a9, a10, acut, pcut in product((6, 15), (3, 12), range(19), range(2), range(2)):
        A = [9, 16, 11, 9, 7, 2, 9, 11, a8, a9, a10]
        P = grow(A, acut)
        U = grow(P, pcut)
        if P[:9] == [10, 6, 9, 1, 17, 9, 12, 1, 8] and U[:9] == [1, 7, 15, 10, 9, 8, 3, 4, 9] and U[9] in (17, 18):
            incoming.append({'A': A, 'P': P, 'U': U, 'cuts': [acut, pcut]})
    for z, w, bits in product((17, 18), range(19), product(range(2), repeat=6)):
        U, T, R, Q, B, C, D = future(z, w, bits)
        if all(x <= 9 for x in D):
            future_rows.append({'U9': z, 'U10': w, 'Q6': Q[6], 'Q9': Q[9], 'Q10': Q[10], 'cuts': list(bits), 'D': D})
    incoming_pairs = {(r['U'][9], r['U'][10]) for r in incoming}
    future_pairs = {(r['U9'], r['U10']) for r in future_rows}
    joined = [r for r in future_rows if (r['U9'], r['U10']) in incoming_pairs]
    return {
        'schema': 1,
        'status': 'FINITE_NECESSARY_CONDITION_DATA_ONLY',
        'incoming_assignment_bound': 304,
        'future_assignment_bound': 2432,
        'incoming_rows': incoming,
        'future_rows': future_rows,
        'incoming_pairs': sorted(incoming_pairs),
        'future_pairs': sorted(future_pairs),
        'intersection_pairs': sorted(incoming_pairs & future_pairs),
        'future_pairs_excluded_by_same_incoming_prefix': sorted(future_pairs - incoming_pairs),
        'joined_correlations': sorted({(r['U9'], r['U10'], r['Q6'], r['Q9'], r['Q10']) for r in joined}),
        'survivor_count_incoming': len(incoming),
        'survivor_count_future': len(future_rows),
        'survivor_count_joined': len(joined),
        'actual_word_witness_claimed': False,
        'actual_orbit_reachability_claimed': False,
        'native_or_provider_calls': 0,
    }

if __name__ == '__main__':
    print(json.dumps(inspect(), indent=2) + '\n', end='')
