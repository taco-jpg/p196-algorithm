#!/usr/bin/env python3
"""Prepare a proof-body-only source candidate; never invokes Lean."""
from pathlib import Path
import difflib
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent
BASE = HERE.parent.parent
original = (HERE / 'EightEighteenFifthOutput.original.lean.txt').read_text()
assert hashlib.sha256(original.encode()).hexdigest() == 'ff34be5b2c1cdfc1bd5cf7b9507b2b6e97fc635f110b0782f2b4ab866d098726'
source = original

def replace_once(old, new):
    global source
    assert source.count(old) == 1, old[:100]
    source = source.replace(old, new, 1)

start = source.index('private theorem nongrowth_output_bounds')
end = source.index('\nprivate theorem eight_fifth_scalar', start)
header_end = source.index(' := by\n', start)
bounds_header = source[start:header_end]
finite_bounds = '''private theorem nongrowth_output_finite :
    ∀ u : Fin 19, ∀ d : Fin 2,
      1 = (u.val + d.val) / 10 →
      9 ≤ u.val ∧ u.val % 10 + (u.val + d.val) % 10 ≤ 17 := by
  decide +kernel

'''
bounds_body = ''' := by
  have h := nongrowth_output_finite
    ⟨U, Nat.lt_succ_of_le _hUle⟩ ⟨d, Nat.lt_succ_of_le _hd⟩ _hUQuot
  refine ⟨h.1, ?_⟩
  simpa only [_hV] using h.2
'''
source = source[:start] + finite_bounds + bounds_header + bounds_body + source[end:]

start = source.index('private theorem eight_fifth_scalar')
end = source.index('\ntheorem physical_eight_eighteen_fifth_output', start)
header_end = source.index(' := by\n', start)
scalar_header = source[start:header_end]
conclusion = scalar_header[scalar_header.index('    U ≤ 13'):]
finite_eight = '''private theorem eight_fifth_finite :
    ∀ x : Fin 4, ∀ aa bb cc dd : Fin 2,
      let X := 10 + x.val
      let a := aa.val
      let b := bb.val
      let c := cc.val
      let d := dd.val
      let Y := (X + 1) % 10 + (X + a) % 10
      let Z := (Y + 1) % 10 + (Y + b) % 10
      let e := (Z + c) / 10
      let U := (Z + 1) % 10 + (13 + e) % 10
      let V := U % 10 + (U + d) % 10
      0 = (Y + b) / 10 → 1 = (U + d) / 10 →
''' + '\n'.join('  ' + line for line in conclusion.splitlines()) + ''' := by
  decide +kernel

'''
scalar_body = ''' := by
  have hOffset : X - 10 < 4 ∧ 10 + (X - 10) = X := by
    clear _ha _hb _hc _hd _he _hXQuot _hY _hYQuot _hZ _hEQuot _hU _hUQuot _hV
    omega
  have h := eight_fifth_finite
    ⟨X - 10, hOffset.1⟩
    ⟨a, Nat.lt_succ_of_le _ha⟩ ⟨b, Nat.lt_succ_of_le _hb⟩
    ⟨c, Nat.lt_succ_of_le _hc⟩ ⟨d, Nat.lt_succ_of_le _hd⟩
  dsimp only at h
  rw [hOffset.2, ← _hY, ← _hZ, ← _hEQuot, ← _hU, ← _hV] at h
  exact h _hYQuot _hUQuot

private theorem output_family_bounds
    (X V d k : Nat) (_hd : d ≤ 1) (_hk : k ≤ 1)
    (hf : (X = 10 ∧ V = 1) ∨ (X = 11 ∧ V = 2 + d) ∨
      (X = 13 ∧ V = 1) ∨ (X = 13 ∧ V = 2 + d) ∨
      (X = 13 ∧ V = 6 + d)) :
    X ≠ 12 ∧ (V = 1 ∨ V = 2 ∨ V = 3 ∨ V = 6 ∨ V = 7) ∧
      V + k < 10 := by
  rcases hf with h1 | h2 | h3 | h4 | h5 <;> omega
'''
source = source[:start] + finite_eight + scalar_header + scalar_body + source[end:]

width_lines = '''  have hiC3 : W - 1 - 3 = W - 4 := by omega
  have hiC4 : W - 1 - 4 = W - 5 := by omega
  have hiFout : W + 1 - 4 = W - 3 := by omega
  have hiFin : W + 1 - 1 - 4 = W - 4 := by omega
'''
replace_once(width_lines, '')
prelude = '''  have hWfour : 4 ≤ W := by omega
  have h4W : 4 < W := by omega
  have h4Wp : 4 < W + 1 := by omega
  have hInG : W - 4 ≤ W + 1 := by omega
''' + width_lines + '''  have hQne9 : Q 3 ≠ 9 := by
    intro h9
    rcases hQ3 with h8 | h18
    · exact (by decide : (8 : Nat) ≠ 9) (h8.symm.trans h9)
    · exact (by decide : (18 : Nat) ≠ 9) (h18.symm.trans h9)
  have hQne17 : Q 3 ≠ 17 := by
    intro h17
    rcases hQ3 with h8 | h18
    · exact (by decide : (8 : Nat) ≠ 17) (h8.symm.trans h17)
    · exact (by decide : (18 : Nat) ≠ 17) (h18.symm.trans h17)
'''
replace_once('  have hQset :', prelude + '  have hQset :')
replace_once('    C D E F Q W (by omega) haC hCD hDE hEF hFQ',
             '    C D E F Q W hWfour haC hCD hDE hEF hFQ')
replace_once('''    rcases hcases with h16 | h17eight | h17nine | h18
    · omega
''', '''    rcases hcases with h16 | h17eight | h17nine | h18
    · exact False.elim (hQne9 h16.2.2.2.2.1)
''')
replace_once('''      exact Or.inl ⟨hq, hc, hd, he, hf, hdo, hfo⟩
    · omega
''', '''      exact Or.inl ⟨hq, hc, hd, he, hf, hdo, hfo⟩
    · exact False.elim (hQne9 h17nine.2.2.2.2.1)
''')
replace_once('''      rcases hqcases with ⟨hq17, _⟩ | ⟨hq18, hfo⟩
      · omega
''', '''      rcases hqcases with ⟨hq17, _⟩ | ⟨hq18, hfo⟩
      · exact False.elim (hQne17 hq17)
''')
replace_once('''  have hFout : carry F (W - 3) = 1 := by
    rcases hBranches with h8 | h18 <;> omega
''', '''  have hFout : carry F (W - 3) = 1 :=
    hBranches.elim (fun h => h.2.2.2.2.2.2) (fun h => h.2.2.2.2.2.2)
''')
for low, field in [('C','2.1'),('D','2.2.1'),('E','2.2.2.1'),('F','2.2.2.2.1')]:
    replace_once(f'''    rw [h{low}low3]
    rcases hBranches with h8 | h18 <;> omega
''', f'''    rw [h{low}low3]
    rcases hBranches with h8 | h18
    · rw [h8.{field}]
    · rw [h18.{field}]
''' if low != 'F' else f'''    rw [hFlow3]
    rcases hBranches with h8 | h18
    · rw [h8.{field}]
    · rw [h18.{field}]
''')

replace_once('''    have hRange : 10 ≤ C 4 ∧ C 4 ≤ 13 := by
      rcases hFifth.2 with h1 | h2 | h3 | h4 | h5 <;> omega
    have hHead : carry D (W - 4) = 0 ∧ E 3 = 13 := by
      rcases hBranches with hb8 | hb18 <;> omega
''', '''    have hRange : 10 ≤ C 4 ∧ C 4 ≤ 13 := by
      rcases hFifth.2 with h1 | h2 | h3 | h4 | h5
      · exact False.elim ((by decide : (9 : Nat) ≠ 8) (h1.2.1.symm.trans h8))
      · exact h2.2.2
      · exact False.elim ((by decide : (9 : Nat) ≠ 8) (h3.2.1.symm.trans h8))
      · exact False.elim ((by decide : (17 : Nat) ≠ 8) (h4.2.1.symm.trans h8))
      · exact False.elim ((by decide : (18 : Nat) ≠ 8) (h5.2.1.symm.trans h8))
    have hHead : carry D (W - 4) = 0 ∧ E 3 = 13 := by
      rcases hBranches with hb8 | hb18
      · exact ⟨hb8.2.2.2.2.2.1, hb8.2.2.2.1⟩
      · exact False.elim ((by decide : (18 : Nat) ≠ 8) (hb18.1.symm.trans h8))
''')
replace_once('''    have hRange : 14 ≤ C 4 ∧ C 4 ≤ 18 := by
      rcases hFifth.2 with h1 | h2 | h3 | h4 | h5 <;> omega
    have hHead : carry D (W - 4) = 1 ∧ E 3 = 18 := by
      rcases hBranches with hb8 | hb18 <;> omega
''', '''    have hRange : 14 ≤ C 4 ∧ C 4 ≤ 18 := by
      rcases hFifth.2 with h1 | h2 | h3 | h4 | h5
      · exact False.elim ((by decide : (9 : Nat) ≠ 18) (h1.2.1.symm.trans h18))
      · exact False.elim ((by decide : (8 : Nat) ≠ 18) (h2.2.1.symm.trans h18))
      · exact False.elim ((by decide : (9 : Nat) ≠ 18) (h3.2.1.symm.trans h18))
      · exact False.elim ((by decide : (17 : Nat) ≠ 18) (h4.2.1.symm.trans h18))
      · exact h5.2.2
    have hHead : carry D (W - 4) = 1 ∧ E 3 = 18 := by
      rcases hBranches with hb8 | hb18
      · exact False.elim ((by decide : (8 : Nat) ≠ 18) (hb8.1.symm.trans h18))
      · exact ⟨hb18.2.2.2.2.2.1, hb18.2.2.2.1⟩
''')
replace_once('haF.2.2.1 4 (by omega)', 'haF.2.2.1 4 h4Wp')
for row, arg in [('C','haC'),('D','haD'),('E','haE')]:
    replace_once(f'carry_bounded {row} W {arg}.2.2.1 (W - 5) (by omega)',
                 f'carry_bounded {row} W {arg}.2.2.1 (W - 5) (Nat.sub_le W 5)')
for row, arg in [('F','haF'),('Q','haQ')]:
    replace_once(f'carry_bounded {row} (W + 1) {arg}.2.2.1 (W - 4) (by omega)',
                 f'carry_bounded {row} (W + 1) {arg}.2.2.1 (W - 4) hInG')
for row, arg in [('C','haC'),('D','haD'),('E','haE')]:
    replace_once(f'local_facts {row} W 4 {arg} (by omega)',
                 f'local_facts {row} W 4 {arg} h4W')
for row, arg in [('F','haF'),('Q','haQ')]:
    replace_once(f'local_facts {row} (W + 1) 4 {arg} (by omega)',
                 f'local_facts {row} (W + 1) 4 {arg} h4Wp')
replace_once('physical_nongrowth C D W W 4 hCD haC hzC (by omega)',
             'physical_nongrowth C D W W 4 hCD haC hzC h4W')
replace_once('physical_nongrowth D E W W 4 hDE haD hzD (by omega)',
             'physical_nongrowth D E W W 4 hDE haD hzD h4W')
replace_once('physical_growth_shifted E F W (W + 1) 3 hEF haE hgE (by omega)',
             'physical_growth_shifted E F W (W + 1) 3 hEF haE hgE h4W')
replace_once('physical_nongrowth F Q (W + 1) (W + 1) 4 hFQ haF hzF (by omega)',
             'physical_nongrowth F Q (W + 1) (W + 1) 4 hFQ haF hzF h4Wp')
replace_once('''    have hNotTwelve : C 4 ≠ 12 := by
      rcases hFamilies with h1 | h2 | h3 | h4 | h5 <;> omega
    have hQchoices : Q 4 = 1 ∨ Q 4 = 2 ∨ Q 4 = 3 ∨ Q 4 = 6 ∨ Q 4 = 7 := by
      rcases hFamilies with h1 | h2 | h3 | h4 | h5 <;> omega
    have hQsmall : Q 4 + carry Q (W - 4) < 10 := by
      rcases hQchoices with h1 | h2 | h3 | h6 | h7 <;> omega
''', '''    have hReduced :
        (C 4 = 10 ∧ Q 4 = 1) ∨
        (C 4 = 11 ∧ Q 4 = 2 + carry F (W - 4)) ∨
        (C 4 = 13 ∧ Q 4 = 1) ∨
        (C 4 = 13 ∧ Q 4 = 2 + carry F (W - 4)) ∨
        (C 4 = 13 ∧ Q 4 = 6 + carry F (W - 4)) := by
      rcases hFamilies with h1 | h2 | h3 | h4 | h5
      · exact Or.inl ⟨h1.1, h1.2.2.2.2.1⟩
      · exact Or.inr (Or.inl ⟨h2.1, h2.2.2.2.2.1⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨h3.1, h3.2.2.2.2.1⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h4.1, h4.2.2.2.2.1⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h5.1, h5.2.2.2.2.1⟩)))
    obtain ⟨hNotTwelve, hQchoices, hQsmall⟩ := output_family_bounds
      (C 4) (Q 4) (carry F (W - 4)) (carry Q (W - 4)) hFd hQin hReduced
''')

def public_header(text):
    start = text.index('theorem physical_eight_eighteen_fifth_output\n')
    return text[start:text.index(' := by\n', start)]

assert public_header(source) == public_header(original)
assert re.findall(r'^set_option .+$', source, re.M) == re.findall(r'^set_option .+$', original, re.M)
assert re.findall(r'^import .+$', source, re.M) == re.findall(r'^import .+$', original, re.M)
assert re.findall(r'^theorem\s+(\w+)', source, re.M) == ['physical_eight_eighteen_fifth_output']
assert not re.search(r'\b(sorry|admit|axiom|native_decide|unsafe|run_tac)\b', source)
audit = (BASE / 'EightEighteenFifthOutput.expected-audit.lean.txt').read_bytes()
assert hashlib.sha256(audit).hexdigest() == '0020cdfb97f8da21946ee7a48cf9a4e92a491ecda12a0940c6fb5fb536f3508b'
candidate = HERE / 'EightEighteenFifthOutput.candidate.lean.txt'
candidate.write_text(source)
diff = ''.join(difflib.unified_diff(original.splitlines(keepends=True), source.splitlines(keepends=True),
    fromfile='EightEighteenFifthOutput.original.lean.txt', tofile='EightEighteenFifthOutput.candidate.lean.txt'))
(HERE / 'proof-body-repair.patch').write_text(diff)
status = {
    'status': 'SOURCE_ONLY_REPAIR_UNCOMPILED',
    'original_source_sha256': hashlib.sha256(original.encode()).hexdigest(),
    'candidate_source_sha256': hashlib.sha256(source.encode()).hexdigest(),
    'candidate_source_bytes': len(source.encode()),
    'full_audit_sha256': hashlib.sha256(audit).hexdigest(),
    'public_header_sha256': hashlib.sha256(public_header(source).encode()).hexdigest(),
    'public_header_unchanged': True,
    'imports_unchanged': True,
    'source_options_unchanged': True,
    'limits_changed': False,
    'new_private_finite_domain_sizes': [38, 64],
    'broad_physical_context_arithmetic_removed': True,
    'repair_native_invocations': 0,
    'observed_failure': 'Out of memory without a source location; no specific cause is asserted.',
}
(HERE / 'candidate-binding.json').write_text(json.dumps(status,indent=2)+'\n')
print(json.dumps(status,indent=2))
