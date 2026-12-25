from pathlib import Path
import hashlib
import json
import re

ROOT = Path('/workspace/scratch/ab208c869d0b')
HERE = ROOT / 'research_cache/q15_seventh'
SOURCE = HERE / 'Q1127161715SeventhRestriction.lean.txt'
AUDIT = HERE / 'ImportedAudit.lean.txt'
META = HERE / 'ENDPOINTS.json'
PARENT = ROOT / 'research_cache/q16_nine_tail/Q1127161716NineTailCut.lean.txt'
FOUNDATION = ROOT / 'research_cache/r5_review_dependencies/LychrelDigitSums.lean.txt'
MODULE = 'P196.Direct196Nongrowth.Q1127161715SeventhRestriction'

def pin(raw):
    if isinstance(raw, str):
        raw = raw.encode()
    return {'bytes': len(raw), 'sha256': hashlib.sha256(raw).hexdigest(),
            'gitblob': hashlib.sha1(b'blob ' + str(len(raw)).encode() + b'\0' + raw).hexdigest()}

def read(path):
    return path.read_text()

source, audit, meta_raw, parent, foundation = map(read, [SOURCE, AUDIT, META, PARENT, FOUNDATION])
meta = json.loads(meta_raw)
checks = []

def check(name, passed, evidence=None):
    assert passed, name
    checks.append({'name': name, 'passed': True, **({'evidence': evidence} if evidence is not None else {})})

check('exact_frozen_source', pin(source)['bytes'] == 18032 and pin(source)['sha256'] == 'ae33094b1b960e8171bcdd047ec28642c6e885332915e3fab5794ebbd539e73a')
check('exact_frozen_full2_audit', pin(audit)['bytes'] == 2356 and pin(audit)['sha256'] == '614563dde6a9cc847d8a78fa9b4c34ea8b711b2c39679e252b739774e6110e7a')
check('exact_metadata', pin(meta_raw)['bytes'] == 2569 and pin(meta_raw)['sha256'] == 'b6567702201974648f1a4f75327d4ce064bbd3269c269b09136a5db6986419f6')
check('exact_reviewed_Q16_template', pin(parent)['sha256'] == '7904ce087fd24f26a3675f2e9cfafe49a2458a8ae83a23797e4d437e10a06912')
check('exact_genuine_Foundation_source', pin(foundation)['bytes'] == 218799 and pin(foundation)['sha256'] == 'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57')
check('sole_Foundation_import', re.findall(r'^import (\S+)', source, re.M) == ['P196.Foundations.LychrelDigitSums'])
names = ['growth_two_nongrowths_seventh_restriction', 'numeric_fourth_palindrome_seventh_restriction']
check('only_two_public_theorems', re.findall(r'^theorem (\w+)', source, re.M) == names)
check('exact_endpoint_list', meta['module'] == MODULE and meta['endpoints'] == [MODULE + '.' + n for n in names])
check('full2_audit_regeneration', len(meta['type_examples']) == 2 and audit == meta['audit_header'] + '\n'.join(meta['type_examples']) + '\n' + ''.join('#print axioms ' + n + '\n' for n in meta['endpoints']))
check('batched_enum', meta['audit_layout'] == 'batched')
for name, example, args in zip(names, meta['type_examples'], ['q L hq hL hg hs0 ht0 hp', 'n d L hd hL hg hs0 ht0 hp hpal']):
    start = source.index('theorem ' + name + '\n') + len('theorem ' + name + '\n')
    header = source[start:source.index(' := by\n', start)]
    check('full_header_' + name, example.startswith('example\n' + header + ' :=\n'))
    check('exact_application_' + name, example.endswith('  ' + MODULE + '.' + name + ' ' + args + '\n'))
check('exact_axiom_prints', re.findall(r'^#print axioms (\S+)', source, re.M) == names
      and re.findall(r'^#print axioms (\S+)', audit, re.M) == meta['endpoints'])
check('no_proof_holes_or_extra_axioms', re.search(r'\b(?:sorry|admit|axiom|unsafe|native_decide)\b', source) is None)
check('no_discovery_or_orbit_enumerator', not any(x in source for x in ['prefixPredecessors', '#eval', 'List.range', 'native_decide', 'allWords']))
check('retained_source_options', all(x in source for x in ['set_option autoImplicit false', 'set_option Elab.async false', 'set_option maxRecDepth 100000', 'set_option maxHeartbeats 4000000']))

helper_names = ['back_equation', 'small_back_zero', 'large_back_one', 'nine_back_one', 'growth_equation', 'nongrowth_equation']
helpers = source[source.index('private theorem back_equation'):source.index('private theorem seventh_scalar')]
parent_helpers = parent[parent.index('private theorem back_equation'):parent.index('private theorem nine_back_same')]
check('all_six_private_helpers_byte_exact', helpers == parent_helpers and re.findall(r'^private theorem (\w+)', helpers, re.M) == helper_names, pin(helpers))
for name in helper_names:
    check('helper_name_' + name, ('private theorem ' + name) in helpers)

def numeric_body(body, name, next_marker):
    start = body.index(' := by\n', body.index('theorem ' + name)) + len(' := by\n')
    return body[start:body.index(next_marker, start)].rstrip() + '\n'

numeric = numeric_body(source, names[1], '\n#print axioms growth_two_nongrowths_seventh_restriction')
parent_numeric = numeric_body(parent, 'numeric_fourth_palindrome_tail_cut', '\n#print axioms growth_two_nongrowths_nine_tail_cut')
check('numeric_adapter_single_name_replacement', numeric.count(names[0]) == 1
      and numeric.replace(names[0], 'growth_two_nongrowths_nine_tail_cut') == parent_numeric, pin(numeric))
check('numeric_same_canonical_three_step_transport', 'iterPairs_representation n d q L 3 hd (fun _ _ => rfl)' in numeric
      and 'Canonical (orbit n 3) e (L+1)' in numeric
      and '(∀ i, i < L+1 → columnSum e (L+1) i = r i)' in numeric)
check('numeric_fourth_palindrome_existing_criterion', 'change Palindrome (step (orbit n 3)) at hpal' in numeric
      and '(step_palindrome_iff e (L+1) he.1 he.2.1 he.2.2.1).mp hpalValue' in numeric)
check('numeric_exceptional_branch_uses_same_outer_nine', 'rw [hr 0 (by omega),hphysical.1] at houter' in numeric)
check('no_final_terminal_or_age_premise', '(hpal : Palindrome (orbit n 4))' in source
      and 'carry r (L+1) =' not in source and not re.search(r'\(h(?:age|time|firsthit|first_hit)', source))

scalar_start = source.index('private theorem seventh_scalar')
scalar_end = source.index('\ntheorem growth_two_nongrowths_seventh_restriction', scalar_start)
scalar = source[scalar_start:scalar_end]
check('exact_thirteen_scalar_variables', '(v eta beta gamma delta c a kappa d b rho e r : Nat)' in scalar)
scalar_equations = [
    '(hqB : delta = (v+eta)/10)', '(hqL : c = (v+1)/10)', '(hg : a+10*c = v+6+delta)',
    '(hsB : kappa = (a+beta)/10)', '(hsL : d = (a+1)/10)', '(hng : b+10*(d+kappa) = 2*a+1+beta)',
    '(htB : rho = (b+gamma)/10)', '(htL : e = (b+1)/10)', '(hw : r+10*(e+rho) = 2*b+1+gamma)']
check('six_actual_quotients_three_balances_retained', all(x in scalar for x in scalar_equations))
check('scalar_all_original_bounds_retained', all(x in scalar for x in ['eta ≤ 1', 'beta ≤ 1', 'gamma ≤ 1', 'v ≤ 18', 'a ≤ 18', 'b ≤ 18', 'r ≤ 9']))
check('scalar_uses_symbolic_range_splits_only', scalar.count('by_cases') == 8 and all(x in scalar for x in ['have bCases', 'have aRange', 'have aCases', 'have vCases']))
check('exact_actual_scalar_arguments', '''have cut := seventh_scalar (q 6) (carry q (L-7)) (carry s (M-7))
    (carry t (M-7)) (carry q (L-6)) (carry q 7) (s 6)
    (carry s (M-6)) (carry s 7) (t 6) (carry t (M-6)) (carry t 7) (r 6)''' in source)
check('exact_actual_scalar_equation_arguments', '''etaBound betaBound gammaBound qBound sBound tBound qBack qLow
    sBalance sBack sLow te6 tBack tLow re6 (hsmall 6 (by omega))''' in source)
check('q15_prefix_both_public_types', all('[11,2,7,16,17,15]' in x for x in meta['type_examples']))
check('derived_first_successor_prefix', all('have sv%d : s %d = %d' % (i, i, v) in source for i, v in enumerate([2,4,9,14,15,14])))
check('derived_second_successor_prefix_and_exact_fifth', all('have tv%d : t %d = %d' % (i, i, v) in source for i, v in enumerate([4,9,9,9,12]))
      and 'have tv5Eq : t 5 = 9+carry s (M-6)' in source)
check('actual_low_carry_six_retained', all('have '+label+' : carry '+row+' 6 = 1' in source for label,row in [('ql6','q'),('sl6','s'),('tl6','t')]))
check('zero_subtraction_normalized_at_exact_three_sites', re.findall(r'simp only \[Nat.sub_zero\] at (\w+)', source) == ['se1','te0','re0'])
check('width7_to10_four_exact_reflections', all('have hi : L-1-%d = 5' % i in source for i in [1,2,3,4]))
check('width11_center_evenness_at_index5', 'have hr := hq.2.2.2.2 5 (by omega) (by omega)' in source and 'rw [qv5] at hr' in source)
check('width12_reflection_and_cover_exclusion', 'have h12 : L = 12' in source and 'have hi : L-1-6 = 5' in source and 'have hc := cut.1' in source)
check('width13_and_entire_scalar_profile_returned', 'exact ⟨hL13,cut⟩' in source and 'exact ⟨hphysical.1,hsmall,hphysical.2 hsmall⟩' in numeric)
check('Foundation_admissibility_parity_contract', '(∀ i, i < L → i = L - 1 - i → q i % 2 = 0)' in foundation)
check('Foundation_criterion_exceptional_outer11', '(columnSum d L 0 = 11 ∧' in foundation)
check('Foundation_positive_canonical_transport_API', 'theorem iterPairs_representation (n : Nat) (d q : Nat → Nat) (L k : Nat)' in foundation
      and 'theorem admissible_next (q : Nat → Nat) (L : Nat) (ha : Admissible L q)' in foundation)

findings = [
    {'topic': 'Physical scope', 'finding': 'The physical endpoint uses exactly one supplied admissible q, its actual growth, two actual nongrowths and the literal six-coordinate Q15 prefix. The all-small condition is an implication premise inside the conclusion; no fourth terminal carry or age is assumed.'},
    {'topic': 'First successor', 'finding': 'The exact growth balances give s first-six [2,4,9,14,15,14], with actual low carry at6 equal to1. The q reflected cuts at1/2 are0 and at3/4/5 are1.'},
    {'topic': 'Second successor', 'finding': 'The exact first nongrowth gives t first-five [4,9,9,9,12] and t5=9+carry(s,M-6). Its actual low carry at6 is1. Reflected ones propagate through the t1..3 nines from t4=12.'},
    {'topic': 'Outer third successor', 'finding': 'The actual second nongrowth gives r0=9. This is proved before assuming all-small and uses the actual t terminal0 and reflected carry at M-1 equal to1.'},
    {'topic': 'Scalar linkage', 'finding': 'All13 scalar variables are actual q6/s6/t6/r6 or their six low/reflected carries and three next reflected bits. Six quotient equations and three balance equations are preserved; no independent replacement bit or relaxed carry state enters the application.'},
    {'topic': 'Third-stage coefficient cover', 'finding': 'The final balance with r<=9 gives b<=4, b=9, or10<=b<=14. The proof separates b<=8, b=9 and b>=10 using the retained quotient equations.'},
    {'topic': 'Middle coefficient cover', 'finding': 'The growth balance first bounds a between5 and15. Combining the preceding nongrowth balance with the b cover yields a in{5,6,9,10,11,14,15}; the actual beta bit remains bounded throughout.'},
    {'topic': 'Q15 seventh-coordinate cover', 'finding': 'The growth balance then gives v in{0,3,4,5,8,9,12,13,14,17,18}. The low, nine and high v branches retain delta=(v+eta)/10 and c=(v+1)/10; no finite assignment enumeration was performed.'},
    {'topic': 'Widths7..10', 'finding': 'Admissibility reflection identifies q5=15 with q1=2, q2=7, q3=16 or q4=17 at widths7,8,9,10 respectively. Each is a direct contradiction.'},
    {'topic': 'Width11', 'finding': 'Index5 is the center at width11. The exact Admissible parity field requires q5 even, contradicting q5=15.'},
    {'topic': 'Width12', 'finding': 'At width12, reflection gives q6=q5=15. The proved eleven-value q6 cover excludes15, yielding width at least13 only after the all-small scalar restriction.'},
    {'topic': 'Numeric SAME-row transport', 'finding': 'The numeric body is exactly the already-reviewed Q16 body except the invoked physical theorem name. Its iterPairs representation is tied to the supplied canonical n,d,L and the actual width sequence L,L+1,L+1,L+1.'},
    {'topic': 'Fourth-palindrome criterion', 'finding': 'The accepted Foundation criterion at the actual third successor supplies either all-small or exceptional outer11. The actual r0=9 excludes the latter, with no assumption about the fourth terminal carry.'},
    {'topic': 'Public type and minimal closure', 'finding': 'Both complete public headers match the audit examples and exact applications. The sole project import is genuine Foundation; Q16 is only a documented text-copy source, not an added dependency.'},
]

report = {
    'schema': 'serotine91-independent-source-review-v1',
    'status': 'PASS_STATIC_SOURCE_API_FULL2_Q15_SEVENTH_NO_NATIVE',
    'reviewer': 'support_witness_lean', 'source_author': 'root',
    'module': MODULE, 'source_owner': 'LOCAL_FROZEN_AWAITING_ROOT_PUBLICATION',
    'source': pin(source), 'audit': pin(audit), 'metadata': pin(meta_raw),
    'provenance': pin((HERE / 'PROVENANCE.json').read_bytes()),
    'checked_parent_source': {'owner': '8c50089ea05ff8c94f4b2544ea6299cec48bb545',
                              'path': 'research/checkpoints/serotine91-q1127161716-nine-tail-cut-20261224/Q1127161716NineTailCut.lean.txt',
                              **pin(parent), 'native_status': 'NOT_USED_AS_COMPILED_DEPENDENCY'},
    'sole_import_source': {'module': 'P196.Foundations.LychrelDigitSums', **pin(foundation)},
    'copied_helpers': {'names': helper_names, 'exact_byte_equality': True, **pin(helpers)},
    'copied_numeric_adapter': {'only_replacement': {'old': 'growth_two_nongrowths_nine_tail_cut', 'new': names[0], 'count': 1}, **pin(numeric)},
    'checks': checks, 'check_count': len(checks),
    'independent_mathematical_findings': findings, 'finding_count': len(findings),
    'review_method': 'Exact local byte/hash/API/audit checks plus independent symbolic inspection of the displayed scalar balances, carry indices, reflection/parity and canonical transport. The Python script checks source structure and identity only; it does not enumerate scalar assignments or execute Lean.',
    'source_changes_requested': [], 'source_bytes_modified': False,
    'native_status': 'SOURCE_ONLY_UNCOMPILED', 'native_executions': 0,
    'new_inverse_queries': 0, 'new_orbit_evaluations': 0, 'new_finite_censuses': 0,
    'ref_mutations': 0, 'remote_calls': 0,
    'limitations': 'This is an independent static source/API review, not a compilation or kernel acceptance receipt. Original strict compile, same-object replay and imported full-type/axiom audit remain required.',
}
REPORT = HERE / 'support_source_review.json'
REPORT.write_text(json.dumps(report, ensure_ascii=False, indent=2) + '\n')
assert pin(SOURCE.read_bytes()) == report['source'] and pin(AUDIT.read_bytes()) == report['audit']
print(json.dumps({'status': report['status'], 'checks': len(checks), 'mathematical_findings': len(findings),
                  'report': str(REPORT), **pin(REPORT.read_bytes())}, indent=2))
