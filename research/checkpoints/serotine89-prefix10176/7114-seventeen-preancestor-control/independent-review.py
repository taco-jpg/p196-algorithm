#!/usr/bin/env python3
"""Read-only source/witness review. No Lean, checker, search, or external write."""
from pathlib import Path
import ast
import hashlib
import json
import re

BASE = Path(__file__).resolve().parent
ROOT = BASE.parent
source_path = BASE / 'SeventeenPreAncestorControl.lean.txt'
audit_path = BASE / 'SeventeenPreAncestorControl.expected-audit.lean.txt'
dependency_path = ROOT / '7114-seventeen-control/SeventeenBranchControl.lean.txt'
witness_path = ROOT / '7114-seventeen-control-prea/witness.json'
old_witness_path = ROOT / '7114-seventeen-control-ancestry/witness.json'
foundation_path = Path('/tmp/serotine68-publication54-fixture/repo/lean/P196/Foundations/LychrelDigitSums.lean')

checks = []
def check(name, ok):
    checks.append({'check': name, 'passed': bool(ok)})

def sha(data):
    return hashlib.sha256(data).hexdigest()

inputs = {}
pins = {
    'source': (source_path, '0ebd178fe71143742e64a24a4b9ddf6779dd4e7420b1d68c56ca4a85c04d5ac6'),
    'audit': (audit_path, '24ae4e3486f91685a98252e718f7af1bb32f11a693bf80cbe19ac790344f6ab7'),
    'pending_dependency': (dependency_path, 'c0b45dee402f574ecb7f6c62d2dd3a8ce1305a92a15773a4a8feddd3f4add90a'),
    'witness': (witness_path, '9685df5410d746e5ad46749426a430caef44efafc71c429b1903940f6e3f526d'),
    'old_witness': (old_witness_path, '9295c4c80b7a14c92f52cc3cc7fb352285e34f42c7cf1e2b3588fc42ba003af6'),
    'accepted_foundation': (foundation_path, 'ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57'),
}
for name, (path, expected) in pins.items():
    data = path.read_bytes()
    inputs[name] = {'path': str(path), 'bytes': len(data), 'sha256': sha(data)}
    check(name + '_exact_pin', sha(data) == expected)

source = source_path.read_text()
audit = audit_path.read_text()
dependency = dependency_path.read_text()
foundation = foundation_path.read_text()
witness = json.loads(witness_path.read_text())
old_witness = json.loads(old_witness_path.read_text())
rows = witness['rows']
old_rows = old_witness['rows']

public_name = 'complete_preancestor_seventeen_control'
full_name = 'P196.Prefix10176.SeventeenPreAncestorControl.' + public_name
public_type = source.split('theorem ' + public_name + ' :\n', 1)[1].split(' := by\n', 1)[0]
audit_type = audit.split('example :\n', 1)[1].split(' := by\n', 1)[0]
check('complete_public_type_exactly_repeated_in_audit', public_type == audit_type)
check('exactly_one_public_theorem', re.findall(r'^theorem\s+(\w+)', source, re.M) == [public_name])
check('sole_direct_import_is_pending_control_module', re.findall(r'^import (.+)', source, re.M) == ['P196.Prefix10176.SeventeenBranchControl'])
check('audit_imports_sole_target', re.findall(r'^import (.+)', audit, re.M) == ['P196.Prefix10176.SeventeenPreAncestorControl'])
check('full_audit_applies_exact_public_endpoint', '  exact ' + full_name + '\n' in audit)
check('source_axiom_query', re.findall(r'^#print axioms (.+)', source, re.M) == [public_name])
check('audit_axiom_query', re.findall(r'^#print axioms (.+)', audit, re.M) == [full_name])
check('dependency_explicitly_pending', 'SOURCE_ONLY_PENDING_NATIVE' in source)
check('no_forbidden_proof_escape', not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|run_tac)\b', source))
check('strict_source_options', 'set_option autoImplicit false' in source and 'set_option Elab.async false' in source)
check('original_Canonical_contract', '0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n' in foundation)
check('original_orbit_add_direction', 'theorem orbit_add (n a b : Nat) :\n    orbit n (a + b) = orbit (orbit n a) b' in foundation)
check('twelve_rows', len(rows) == 12)
check('seed_pin', str(witness['seed']) == '3449977025000')
check('finite_index_tail_shift', '⟨t.val - 1, by have ht := t.isLt; omega⟩' in source)
check('digit_lookup_has_zero_default', '(preDigitList t).getD i 0' in source)

tables = {}
def register(text, name):
    m = re.search(r'^def ' + re.escape(name) + r' \(t : Fin (\d+)\) : (?:Nat|List Nat) :=\n(.*?)(?=\n\n)', text, re.M | re.S)
    if not m:
        raise ValueError('Expected explicit finite table: ' + name)
    width = int(m.group(1)); body = m.group(2)
    check(name + '_literal_match_table', body.startswith('  match t.val with\n'))
    cases = []
    for key, value in re.findall(r'^  \| (\d+|_) => (.+)$', body, re.M):
        cases.append((None if key == '_' else int(key), value))
    check(name + '_has_exhaustive_default', bool(cases) and cases[-1][0] is None)
    tables[name] = (width, cases)

for name in ['rowValue','rowWidth','digitList','pairList','carryList',
             'earlierValue','earlierWidth','earlierDigitList','earlierPairList','earlierCarryList']:
    register(dependency, name)
for name in ['preValue','preWidth','preDigitList','prePairList','preCarryList']:
    register(source, name)

def table_value(name, t):
    width, cases = tables[name]
    if not 0 <= t < width:
        raise ValueError('Out-of-range finite input')
    for key, rhs in cases:
        if key is None or key == t:
            if re.fullmatch(r'\d+', rhs):
                return int(rhs)
            if rhs.startswith('[') and rhs.endswith(']'):
                return ast.literal_eval(rhs)
            m = re.fullmatch(r'(\w+) \((commonIndex|tailIndex) t\)', rhs)
            if m:
                shift = 2 if m.group(2) == 'commonIndex' else 1
                return table_value(m.group(1), max(0, t - shift))
            raise ValueError('Unexpected source expression: ' + rhs)
    raise ValueError('Incomplete table')

literal_steps = [(int(a), int(b)) for a,b in re.findall(r'\bstep (\d+) = (\d+)', public_type)]
check('all_eleven_literal_step_statements', literal_steps == [(int(rows[i]['value']), int(rows[i+1]['value'])) for i in range(11)])
clock = [(int(t),int(w),int(cut),int(v)) for t,w,cut,v in re.findall(
    r'carry \(columnSum \(preDigits ⟨(\d+), by decide⟩\) (\d+)\) (\d+) = (\d+)', public_type)]
check('all_eleven_clock_cuts_at_actual_width', clock == [(i,rows[i]['width'],rows[i]['width'],rows[i]['carries'][-1]) for i in range(11)])
check('clock_00100101000', witness['clock'] == [0,0,1,0,0,1,0,1,0,0,0])
check('full_pair_scope', '(List.range (preWidth t)).map' in public_type)
check('full_carry_scope_includes_last_cut', '(List.range (preWidth t + 1)).map' in public_type)
check('all_original_canonical_orbit_rows', 'Canonical (orbit 3449977025000 t.val) (preDigits t) (preWidth t)' in public_type)
check('all_row_residue_contract', 'orbit 3449977025000 t.val % 11 = 0 ∧\n          orbit 3449977025000 t.val % 3 ≠ 0' in public_type)
check('first_hit_is_all_naturals_below_eleven', 'Palindrome (orbit 3449977025000 11) ∧\n        ∀ t : Nat, t < 11 → ¬ Palindrome (orbit 3449977025000 t)' in public_type)

for t, row in enumerate(rows):
    n = table_value('preValue', t)
    w = table_value('preWidth', t)
    ds = table_value('preDigitList', t)
    ps = table_value('prePairList', t)
    cs = table_value('preCarryList', t)
    prefix = f'row_{t}_'
    check(prefix+'value_matches_original_witness', n == int(row['value']))
    check(prefix+'width_matches_original_witness', w == row['width'])
    check(prefix+'digits_match_original_witness', ds == row['digits_lsf'])
    check(prefix+'pairs_match_original_witness', ps == row['pairword'])
    check(prefix+'carries_match_original_witness', cs == row['carries'])
    check(prefix+'complete_canonical_digits', w > 0 and len(ds) == w and all(0 <= d <= 9 for d in ds) and ds[-1] > 0)
    check(prefix+'digits_represent_actual_integer', sum(d * 10**i for i,d in enumerate(ds)) == n)
    check(prefix+'actual_reflected_pair_sums', len(ps) == w and ps == [ds[i]+ds[w-1-i] for i in range(w)])
    check(prefix+'complete_recursive_carries', len(cs) == w+1 and cs[0] == 0 and all(cs[i+1] == (ps[i]+cs[i])//10 for i in range(w)))
    check(prefix+'all_rows_zero_mod11', n % 11 == 0 and row['mod11'] == 0)
    check(prefix+'all_rows_nonzero_mod3', n % 3 != 0 and row['mod3'] == n % 3)
    check(prefix+'exact_palindrome_flag', (str(n) == str(n)[::-1]) == row['palindrome'])
    check(prefix+'first_hit_position', row['palindrome'] == (t == 11))
    if t < 11:
        check(prefix+'literal_integer_reverse_add', n + int(str(n)[::-1]) == int(rows[t+1]['value']))
    if t >= 2:
        check(prefix+'numeric_suffix_alignment', n == int(old_rows[t-1]['value']))
        check(prefix+'complete_suffix_alignment', all(row[k] == old_rows[t-1][k] for k in ['width','digits_lsf','pairword','carries','mod11','mod3','palindrome']))

check('new_second_row_is_distinct_realization', int(rows[1]['value']) != int(old_rows[0]['value']))
check('new_second_row_retains_old_A_pair_carry', rows[1]['pairword'] == old_rows[0]['pairword'] and rows[1]['carries'] == old_rows[0]['carries'])

# Exact paths in the frozen nine-part dependency contract.
uses = {
    'new_steps_then_old_literal_tail': 'exact ⟨new_steps.1, new_steps.2, complete_two_ancestor_seventeen_control.1.2⟩',
    'old_first_step_at_shared_B': 'exact complete_two_ancestor_seventeen_control.1.1',
    'old_orbit_rows': 'complete_two_ancestor_seventeen_control.2.1 j',
    'old_canonical_rows': 'complete_two_ancestor_seventeen_control.2.2.1 j',
    'old_complete_pairs': 'complete_two_ancestor_seventeen_control.2.2.2.1 j',
    'old_complete_carries': 'complete_two_ancestor_seventeen_control.2.2.2.2.1 j',
    'old_clock_without_first_edge': 'complete_two_ancestor_seventeen_control.2.2.2.2.2.2.1.2',
    'old_residues': 'complete_two_ancestor_seventeen_control.2.2.2.2.2.2.2.1',
    'old_first_hit': 'complete_two_ancestor_seventeen_control.2.2.2.2.2.2.2.2',
    'all_k_same_orbit_shift': 'orbit 3449977025000 (k + 2) = orbit 6899394700000 (k + 1)',
    'forward_orbit_add_at_two': 'LychrelCertificates.orbit_add 3449977025000 2 k',
    'reverse_orbit_add_at_one': '(LychrelCertificates.orbit_add 6899394700000 1 k).symm',
    'first_hit_final_index': 'rw [shared_orbit 9]',
    'first_hit_strict_bound_transfer': 'exact hprev.2 (k + 1) (by omega)',
    'full_canonical_digit_guard': 'intro i hi\n  exact hd ⟨i, hi⟩',
}
for name, expected in uses.items():
    check(name, expected in source)

failures = [c for c in checks if not c['passed']]
result = {
    'status': 'PASS_STATIC_CONTRACT' if not failures else 'FAIL_STATIC_CONTRACT',
    'review_scope': 'Exact first11 source, full audit, literal rows, original definitions and frozen first8/first10 suffix bindings only.',
    'dependency_status': 'SOURCE_ONLY_PENDING_NATIVE',
    'native_invocations': 0,
    'external_mutations': 0,
    'source_or_dependency_edits': 0,
    'inputs': inputs,
    'checks_total': len(checks),
    'checks_passed': len(checks)-len(failures),
    'findings': failures,
    'checks': checks,
    'manual_contract_review': {
        'tailIndex_at_succ_succ_k': 'Definitional natural subtraction gives k+1; finite proof witnesses are proof-irrelevant.',
        'same_actual_orbit': 'Both histories meet at B; orbit_add transports every subsequent original numeric row.',
        'all_canonical_rows': 'Only rows0/1 are new finite canonical certificates; rows2..11 use exact imported canonical statements.',
        'first_hit': 'New times0/1 are checked directly; times2..10 map to old times1..9, and new time11 maps to old10.',
        'acceptance_limit': 'Static review does not establish Lean elaboration, native resource success, official replay or an axiom inventory.',
    },
}
(BASE/'independent-review.json').write_text(json.dumps(result,indent=2)+'\n')
print(json.dumps({k:result[k] for k in ['status','checks_total','checks_passed','findings','dependency_status','native_invocations']},indent=2))
