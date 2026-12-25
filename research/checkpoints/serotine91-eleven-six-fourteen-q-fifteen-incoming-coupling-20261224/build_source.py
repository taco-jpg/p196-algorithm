from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/ab208c869d0b')
OUT = ROOT / 'research_cache/q_fifteen_incoming_coupling'
MODULE = 'P196.Direct196Nongrowth.ElevenSixFourteenQFifteenIncomingCoupling'
NAME = 'actual196_q15_incoming_coupling'
SIXTH_PATH = ROOT / 'research_cache/six_fourteen_sixth_r1/ElevenSixFourteenSixthCoupling.r1.lean.txt'
INCOMING_PATH = ROOT / 'research_cache/incoming_seventh_r2_7ee86/ElevenSixFourteenIncomingSeventh.r2.lean.txt'
SIXTH_LEDGER = ROOT / 'research_cache/original_sixth_coupling_f5/original_intake_ledger.json'
INCOMING_LEDGER = ROOT / 'research_cache/original_incoming_seventh_r2_7510/original_intake_ledger.json'


def pin(s):
    if isinstance(s, str):
        s = s.encode()
    return {'bytes': len(s), 'sha256': hashlib.sha256(s).hexdigest()}


def js(obj):
    return json.dumps(obj, indent=2, ensure_ascii=False) + '\n'


def theorem_signature(src, name):
    start = src.index('theorem ' + name + '\n')
    end = src.index(' := by\n', start)
    header = src[start:end]
    cut = header.rfind(' :\n')
    assert cut > 0
    return header[len('theorem ' + name):cut], header[cut + 3:]


def private_decl(src, name):
    start = src.index('private theorem ' + name + ' ')
    match = re.search(r'\n\n(?:private )?theorem ', src[start + 1:])
    assert match
    return src[start:start + 1 + match.start()]


def expand(expr, current=False):
    u = '(columnSum d L)' if current else 'u'
    T = '(nextColumns ' + u + ' L)'
    R = '(nextColumns ' + T + ' L)'
    Q = '(nextColumns ' + R + ' L)'
    mapping = {'u': u, 'T': T, 'R': R, 'Q': Q}
    return re.sub(r'\b(?:u|T|R|Q)\b', lambda m: mapping[m.group()], expr)


sixth = SIXTH_PATH.read_text()
incoming = INCOMING_PATH.read_text()
sixth_ledger = json.loads(SIXTH_LEDGER.read_bytes())
incoming_ledger = json.loads(INCOMING_LEDGER.read_bytes())
assert pin(sixth) == {'bytes': 12329, 'sha256': '318faa1e504672c9b7bb291571d5b1ec4258f38b510c3259d4f9e8ddebc02d0e'}
assert pin(incoming) == {'bytes': 14739, 'sha256': 'a103dde3298c97cb8708f78f44b205a09044bde07be3a27df95c86dad74c0055'}
params, sixth_result = theorem_signature(sixth, 'actual196_six_fourteen_future_sixth')
_, incoming_result = theorem_signature(incoming, 'actual196_seventh_restriction')
back_helper = private_decl(sixth, 'back_equation')
ng_helper = private_decl(sixth, 'ng_emission')
profile = (OUT / 'PROFILE.txt').read_text().strip()
scalar_helpers = (OUT / 'SCALAR_LEMMAS.lean.txt').read_text().strip() + '\n'
physical_proof = (OUT / 'PHYSICAL_PROOF.lean.txt').read_text().rstrip() + '\n'
main_proof = (OUT / 'MAIN_PROOF.lean.txt').read_text().rstrip() + '\n'
physical_params = '''
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 < L)
    (hcU : carry u L = 0)
    (hcT : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hincoming : u 6 ≤ 3 ∨ u 6 = 9)
    (hULow6 : carry u 6 = 1) (hUBack6 : carry u (L-6) = 0)
    (hTLow6 : carry (nextColumns u L) 6 = 0)
    (hRLow6 : carry (nextColumns (nextColumns u L) L) 6 = 1)
    (hTBack6 : carry (nextColumns u L) (L-6) = 0)
    (hRBack6 : carry (nextColumns (nextColumns u L) L) (L-6) = 1)'''
conditional = 'Q 5 = 15 →\n    carry T (L-6) = 0 ∧ carry R (L-6) = 1 ∧\n    ' + profile
conclusion = '(' + sixth_result.strip() + ') ∧\n    (' + incoming_result.strip() + ') ∧\n    (' + expand(conditional, True) + ')'
header = '''import P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh
import P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling

/-!
Actual incoming coupling for the outgoing sixth value Q5=15.
Both accepted parent conclusions are retained in full. The three successor
rows are the same nextColumns rows throughout. All reflected bits are actual
carry values; no age, palindrome, later clock, replacement row or free-bit
premise is introduced. The four correlated cases follow from scalar interval
algebra and the accepted incoming restriction, without a new census.
Source-only until independent review and the original strict gate.
-/
namespace ''' + MODULE + '''
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

'''
main_header = 'theorem ' + NAME + params + ' :\n    ' + conclusion
source = header + back_helper + '\n\n' + ng_helper + '\n\n' + scalar_helpers + '\n'
source += 'private theorem physical_q15_cases' + physical_params + ' :\n    ' + expand(profile) + ' := by\n' + physical_proof + '\n'
source += main_header + ' := by\n' + main_proof + '\n#print axioms ' + NAME + '\n\nend ' + MODULE + '\n'
audit_header = ('import ' + MODULE + '\n'
                'open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory\n'
                'open DecimalPrefixObstruction\n'
                'set_option autoImplicit false\nset_option Elab.async false\n'
                'set_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n')
example = 'example' + params + ' :\n    ' + conclusion + ' := by\n  exact ' + MODULE + '.' + NAME + ' t d L hd hL hp hcU hcT hcR'
audit = audit_header + example + '\n#print axioms ' + MODULE + '.' + NAME + '\n'
metadata = {
    'schema': 'p196-r91-q15-incoming-coupling-endpoints-v1',
    'status': 'SOURCE_ONLY_AWAITING_INDEPENDENT_REVIEW', 'module': MODULE,
    'endpoints': [MODULE + '.' + NAME], 'type_examples': [example],
    'audit_header': audit_header, 'audit_layout': 'batched',
    'source': {'path': 'ElevenSixFourteenQFifteenIncomingCoupling.lean.txt', **pin(source)},
    'audit': {'path': 'ImportedAudit.lean.txt', **pin(audit)},
    'imports': ['P196.Direct196Nongrowth.ElevenSixFourteenIncomingSeventh',
                'P196.Direct196Nongrowth.ElevenSixFourteenSixthCoupling'],
    'public_endpoint_count': 1,
    'scope': 'Preserve the complete accepted SixthCoupling16 and IncomingSeventh current-only2. '
             'Under SAME Q5=15, derive actual Tback6=0/Rback6=1, Tlow7=0/Rlow7=1, all three '
             'actual reflected bit bounds, u6 in {1,2,3,9}, and four fully correlated sixth-coordinate '
             'cases. Exactly the original current canonical row, fixed six-prefix and three NG premises; '
             'no added age, future growth, palindrome, first-hit, free-bit or replacement-row premise.',
}
provenance = {
    'schema': 'p196-r91-q15-incoming-coupling-provenance-v1',
    'status': 'FROZEN_SOURCE_ONLY_NOT_NATIVE_ACCEPTANCE', 'author': 'direct196_frontier',
    'scope_owner': 'root assignment after bounded issue/code overlap checks',
    'accepted_parents': [
        {'module': p['accepted_import']['module'],
         'carrier': p['accepted_import']['carrier_commit'],
         'candidate': p['accepted_import']['source_commit'],
         'source_owner': p['accepted_import']['original_source_commit'],
         'workflow_run': p['accepted_import']['workflow_run'],
         'source': p['accepted_import']['source'],
         'audit': p['accepted_import']['module_files']['ImportedAudit.lean'],
         'ledger': {'path': str(path), **pin(path.read_bytes())}}
        for p, path in [(incoming_ledger, INCOMING_LEDGER), (sixth_ledger, SIXTH_LEDGER)]
    ],
    'copied_private_helpers': [{'name': name, 'source_parent': 'ElevenSixFourteenSixthCoupling R1',
                                **pin(body)} for name, body in [('back_equation', back_helper), ('ng_emission', ng_helper)]],
    'new_private_scalar_lemmas': ['scalar_zero_impossible', 'scalar_one_profile', 'scalar_two_profile',
                                 'scalar_three_profile', 'scalar_nine_profile'],
    'new_private_row_transport': 'physical_q15_cases',
    'retained_parent_conclusions': {'SixthCoupling': 16, 'IncomingSeventh_current_only': 2},
    'public_premises': 'byte-identical to actual196_six_fourteen_future_sixth',
    'new_query_count': 0, 'new_enumeration_count': 0, 'native_executions': 0, 'ref_mutations': 0,
}
checks = []


def check(name, value):
    assert value, name
    checks.append({'name': name, 'passed': True})


check('accepted incoming source exact', pin(incoming)['sha256'] == incoming_ledger['accepted_import']['source']['sha256'])
check('accepted sixth source exact', pin(sixth)['sha256'] == sixth_ledger['accepted_import']['source']['sha256'])
check('full original public premises unchanged', theorem_signature(source, NAME)[0] == params)
check('full sixteen-clause Sixth parent retained literally', '(' + sixth_result.strip() + ')' in conclusion)
check('full two-clause current Incoming parent retained literally', '(' + incoming_result.strip() + ')' in conclusion)
check('public endpoint count1', re.findall(r'^theorem (\w+)', source, re.M) == [NAME])
check('exact two accepted imports', re.findall(r'^import (\S+)', source, re.M) == metadata['imports'])
check('two copied helpers byte exact', private_decl(source, 'back_equation') == back_helper and private_decl(source, 'ng_emission') == ng_helper)
check('five small arithmetic declarations present', all(('private theorem ' + n + '\n') in source for n in provenance['new_private_scalar_lemmas']))
check('actual carry bounds supplied for all three bits', all(k in physical_proof for k in ['carry_bounded u L hu.2.2.1', 'carry_bounded T L hT.2.2.1', 'carry_bounded R L hR.2.2.1']))
check('all three actual NG emissions retained', all(k in physical_proof for k in ['ng_emission u L 6', 'ng_emission T L 6', 'ng_emission R L 6']))
check('all three actual reflected recurrences retained', all(k in physical_proof for k in ['back_equation u L 6', 'back_equation T L 6', 'back_equation R L 6']))
check('zero case uses actual R reflected equation', 'hEta hTheta hPhi hT6 hR6 hRBack' in physical_proof)
check('nine case preserves actual eta and theta zero', 'hEta hTheta hPhi hUBack hT6 hTBack hR6 hQ6' in physical_proof)
check('all four correlated implications retained', all(('(u 6 = ' + str(n) + ' →') in profile for n in [1, 2, 3, 9]))
check('Q15 fixes two actual reflected six-cuts', all(k in main_proof for k in ['have hTBack6 : carry T (L-6) = 0', 'have hRBack6 : carry R (L-6) = 1']))
check('main proof reuses both public accepted endpoints', all(k in main_proof for k in ['ElevenSixFourteenSixthCoupling.actual196_six_fourteen_future_sixth', 'ElevenSixFourteenIncomingSeventh.actual196_seventh_restriction']))
check('no extra public palindrome or age premise', all(k not in params for k in ['Palindrome', '(ht', 'age', 'first_hit']))
check('no target proof escapes', not re.search(r'\b(?:sorry|admit|axiom|native_decide|implemented_by|unsafe)\b', source))
check('no unsupported by_contra tactic', 'by_contra' not in source)
check('batched full1 audit regeneration', audit == metadata['audit_header'] + '\n'.join(metadata['type_examples']) + '\n' + ''.join('#print axioms ' + e + '\n' for e in metadata['endpoints']))
check('main proof preserves the whole parents first', 'refine ⟨hSixth,hIncoming,?_⟩' in main_proof)
check('room derived from accepted width, not an extra actual premise', 'obtain ⟨hWidth,hIncomingCases⟩ := hIncoming' in main_proof)
check('all local aliases normalized at carry rewrite sites', all(k in physical_proof for k in ['have htNG : carry T L = 0', 'have hTL6 : carry T 6 = 0', 'have hRL6 : carry R 6 = 1', 'have hTB6 : carry T (L-6) = 0', 'have hRB6 : carry R (L-6) = 1']))
files = {
    'ElevenSixFourteenQFifteenIncomingCoupling.lean.txt': source,
    'ImportedAudit.lean.txt': audit, 'ENDPOINTS.json': js(metadata),
    'PROVENANCE.json': js(provenance), 'ARGUMENT.md': (OUT / 'ARGUMENT.md').read_text(),
    'STATIC_CHECKS.json': js({'schema': 'p196-r91-q15-incoming-static-v1',
                              'status': 'PASS_AUTHOR_STATIC_CHECKS_NOT_NATIVE_ACCEPTANCE',
                              'check_count': len(checks), 'checks': checks,
                              'source': pin(source), 'audit': pin(audit),
                              'native_executions': 0, 'query_count': 0, 'enumeration_count': 0}),
}
OUT.mkdir(parents=True, exist_ok=True)
for name, data in files.items():
    (OUT / name).write_text(data)
    assert (OUT / name).read_bytes() == data.encode()
freeze = {'schema': 'p196-r91-q15-incoming-source-freeze-v1',
          'status': 'FROZEN_SOURCE_ONLY_AWAITING_INDEPENDENT_REVIEW',
          'module': MODULE, 'public_endpoint_count': 1, 'check_count': len(checks),
          'files': {k: pin(v) for k, v in files.items()},
          'native_executions': 0, 'query_count': 0, 'ref_mutations': 0}
(OUT / 'FREEZE.json').write_text(js(freeze))
print(js(freeze))
