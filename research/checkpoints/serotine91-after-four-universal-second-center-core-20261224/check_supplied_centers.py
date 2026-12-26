"""Substitute only the20 previously supplied rows into actual center identities.
No free carry assignments, words or trajectories are enumerated.
"""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
BASE = ROOT.parent
SOURCE = BASE / 'after_first_four_next/DERIVED_TABLES.json'
PROFILES = BASE / 'after_first_four_next/PROFILE_DEFINITIONS.lean.txt'


def pin(raw):
    b = raw.encode() if isinstance(raw, str) else raw
    return {'bytes': len(b), 'sha256': hashlib.sha256(b).hexdigest(),
            'git_blob': hashlib.sha1(b'blob ' + str(len(b)).encode() + b'\0' + b).hexdigest()}


def save(name, data):
    (ROOT / name).write_text(json.dumps(data, ensure_ascii=False, indent=2) + '\n')


raw = SOURCE.read_bytes()
data = json.loads(raw)
assert data['origin'] == 'manually derived conditional tables; no assignment enumeration'
assert data['variables'] == ['v', 't', 'r', 'q', 'eta', 'theta', 'phi', 'ul', 'tl', 'rl']
assert [len(data['tables'][n]) for n in ['Four', 'Seven', 'Eight']] == [8, 6, 6]
assert len({tuple(r) for rows in data['tables'].values() for r in rows}) == 20
results = []
for family, rows in data['tables'].items():
    for index, row in enumerate(rows, 1):
        uw, tw, rw, qw, ub, tb, rb, ul, tl, rl = row
        if family == 'Four':
            ew, el = {9: (9, 1), 14: (4, 0), 17: (7, 0), 18: (8, 0)}[uw]
        elif family == 'Seven':
            ew, el = uw - 2, 0
        else:
            ew, el = (6 if uw == 9 else 9), 0
        # A=2w, L=2w+2: back(w+1) and low(w+1) are one actual index.
        even_bad = [{'row': p, 'low': lo, 'back': ba}
                    for p, lo, ba in zip('UTR', [ul, tl, rl], [ub, tb, rb]) if lo != ba]
        if even_bad:
            even_end = 'ACTUAL_EQUAL_INDEX_CUT_CONTRADICTION'
        elif qw in [1, 4]:
            even_end = 'REUSE_ACCEPTED_ORDINARY_EXIT_CENTER'
        else:
            assert qw == 9
            even_end = 'Q_CENTRAL_PAIR_NINE_FORCES_BACK_ONE_AGAINST_PORT_ZERO'
        # A=2w+1, v=w+1, E=2v, L=2v+1. Exact actual growth/NG centers.
        uc = 2 * ((ew + el) % 10)
        tc = 2 * ((uc + ul) % 10)
        rc = 2 * ((tc + tl) % 10)
        qc = 2 * ((rc + rl) % 10)
        actual_bits = [(uc + ul) // 10, (tc + tl) // 10, (rc + rl) // 10]
        odd_bad = [{'row': p, 'forced': actual, 'retained': retained}
                   for p, actual, retained in zip('UTR', actual_bits, [ub, tb, rb])
                   if actual != retained]
        if odd_bad:
            odd_end = 'ACTUAL_ODD_CENTER_CARRY_CONTRADICTION'
        elif family == 'Eight' and index == 1:
            odd_end = 'REUSE_REVIEWED_C_CORE_SAME_PROFILE_BOTH_PHASES'
        else:
            assert (family, index) in [('Four', 6), ('Seven', 4)]
            assert qw == 2 and qc == 6
            odd_end = 'SHARED_Q_TWO_CENTER_SIX_NEXT_Z_BACK_CONTRADICTION'
        results.append({'id': family + str(index), 'family': family,
                        'source_index': index - 1, 'supplied_row': row,
                        'E_at_w': ew, 'E_low_at_w_plus_one': el,
                        'even_A': {'conflicts': even_bad, 'disposition': even_end},
                        'odd_A': {'central_U_T_R_Q': [uc, tc, rc, qc],
                                  'forced_back_U_T_R': actual_bits, 'retained_back_U_T_R': [ub, tb, rb],
                                  'conflicts': odd_bad, 'disposition': odd_end},
                        'phase_aliases': 'All original aliases retained; Eight2..6 are already phase4-only.'})

# One shared new downstream calculation on forced constants, without unknown-bit loops.
qw, qc, qlow_w, qback_w, qback_prev, qprev = 2, 6, 1, 0, 0, 9
qlow_v = (qw + qlow_w) // 10
qback_v = (qc + qlow_v) // 10
s_w = (qw + qlow_w) % 10 + qprev + qback_w - 10 * qback_prev
s_c = (qc + qlow_v) % 10 + qw + qback_v - 10 * qback_w
s_low_v = s_w // 10
s_mid_carry = (s_c + s_low_v) // 10
s_back_v = (s_c + s_mid_carry) // 10
z_c = (s_c + s_low_v) % 10 + (s_c + s_mid_carry) % 10
z_w = s_w % 10 + s_w + s_back_v - 10
z_low_v = (z_w + 1) // 10
z_mid_carry = (z_c + z_low_v) // 10
z_back_v = (z_c + z_mid_carry) // 10
w_c = (z_c + z_low_v) % 10 + (z_c + z_mid_carry) % 10
assert [qlow_v, qback_v, s_w, s_c, s_low_v, s_mid_carry, s_back_v,
        z_c, z_w, z_low_v, z_mid_carry, z_back_v, w_c] == [0, 0, 12, 8, 1, 0, 0, 17, 4, 0, 1, 1, 15]
q2 = {'at_w': {'Q': qw, 'Q_low': qlow_w, 'Q_back': qback_w, 'Q_previous_back': qback_prev,
                'Q_previous_value': qprev, 'S': s_w, 'Z': z_w},
      'at_v_w_plus_one': {'Q': qc, 'Q_low': qlow_v, 'Q_back': qback_v,
                          'S_central_pair': s_c, 'S_low': s_low_v, 'S_middle_carry': s_mid_carry,
                          'S_back': s_back_v, 'Z_central_pair': z_c, 'Z_low': z_low_v,
                          'Z_middle_carry': z_mid_carry, 'Z_back': z_back_v, 'W_central_pair': w_c},
      'first_contradiction': 'Ordinary Q2 profile requires Z_back(v)=0; actual center forces1.',
      'alternative_contradiction': 'Inherited W-small also contradicts W_v=15.',
      'applies_to': ['Four6', 'Seven4']}
even_survivors = [r['id'] for r in results if not r['even_A']['conflicts']]
odd_survivors = [r['id'] for r in results if not r['odd_A']['conflicts']]
assert even_survivors == ['Seven3', 'Seven6', 'Eight5']
assert odd_survivors == ['Four6', 'Seven4', 'Eight1']
save('SUPPLIED_CENTER_SUBSTITUTIONS.json', {
    'status': 'BOUNDED_SYMBOLIC_ASSESSMENT_NO_LEAN_OR_NATIVE_CLAIM',
    'source_table': pin(raw), 'source_profiles': pin(PROFILES.read_bytes()),
    'method': 'Exactly20 previously supplied rows; deterministic actual-center substitutions in both parities; no carry assignment enumeration.',
    'rows_checked': 20, 'remaining_rows_beyond_existing_C_core': 19,
    'even_cut_survivors': even_survivors, 'odd_cut_survivors': odd_survivors,
    'rows': results, 'shared_Q2_center': q2,
    'existing_case_reuse': {'id': 'Eight1', 'core_packet_blob': '2db2173092cdf4daa3d62fa75fc76fc832076607',
                            'core_review_blob': '6c4b80de80061de56b13c882e84b6478a9f23ac1'},
    'source_native_executions': 0, 'new_inverse_orbit_queries': 0, 'global_realization_claim': False,
})
(ROOT / 'ORIGINAL_SUPPLIED_TABLES.json').write_bytes(raw)
lines = ['| Row | Supplied U/T/R/Q | Even A rejection | Odd centers U/T/R/Q | Odd A rejection |',
         '|---|---|---|---|---|']
for r in results:
    even = r['even_A']; odd = r['odd_A']
    e = ','.join(c['row'] for c in even['conflicts']) or even['disposition']
    o = ','.join(c['row'] for c in odd['conflicts']) or odd['disposition']
    lines.append('| ' + r['id'] + ' | ' + str(r['supplied_row'][:4]) + ' | ' + e +
                 ' | ' + str(odd['central_U_T_R_Q']) + ' | ' + o + ' |')
(ROOT / 'PER_ROW_TABLE.md').write_text('\n'.join(lines) + '\n')
print(json.dumps({'rows': len(results), 'even_cut_survivors': even_survivors,
                  'odd_cut_survivors': odd_survivors,
                  'artifact': pin((ROOT / 'SUPPLIED_CENTER_SUBSTITUTIONS.json').read_bytes())}, indent=2))
