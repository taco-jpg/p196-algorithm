#!/usr/bin/env python3
"""Emit ordinary Lean certificates for the saved symbolic zero ancestors.

This is a literal construction check, not an ancestor enumeration.  Every
integer, canonical digit list, paired row, and claimed ordinary step is bound
to a corresponding Lean theorem.  No trust-bypassing tactic is generated.
"""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent
INPUT = ROOT / 'third_ancestor_nonpal_witnesses.json'


def lean_case(name, case):
    s, width = case['s'], case['L']
    value, first, second, target = case['orbit']
    digits = ','.join(map(str, case['digits']))
    paired = ','.join(map(str, case['q']))
    return f'''def {name} : Nat := {value}
def {name}Digits (i : Nat) : Nat := ([{digits}] : List Nat).getD i 0

theorem {name}_canonical : Canonical {name} {name}Digits {width} := by
  refine ⟨by decide,?_,by decide,by decide⟩
  have hf : ∀ i : Fin {width}, {name}Digits i.val≤9 := by decide
  intro i hi
  exact hf ⟨i,hi⟩

theorem {name}_paired_row :
    (List.range {width}).map (columnSum {name}Digits {width})=[{paired}] := by decide

theorem {name}_step_chain :
    step {name}={first} ∧
    step {first}={second} ∧
    step {second}=11*10^{s}*(10^{s+2}-1) := by decide

theorem {name}_three_steps : orbit {name} 3=11*10^{s}*(10^{s+2}-1) := by
  change step (step (step {name}))=_
  rw [{name}_step_chain.1,{name}_step_chain.2.1,{name}_step_chain.2.2]

theorem {name}_nonpalindromic_antecedents :
    ∀ t, t<3 → ¬Palindrome (orbit {name} t) := by
  have hf : ∀ t : Fin 3, ¬Palindrome (orbit {name} t.val) := by decide
  intro t ht
  exact hf ⟨t,ht⟩

theorem {name}_zero_paired_column : columnSum {name}Digits {width} 1=0 := by decide

'''


def main():
    payload = json.loads(INPUT.read_text())
    cases = {
        'small': next(c for c in payload['witnesses'] if c['s'] == 5),
        'large': next(c for c in payload['witnesses']
                      if c.get('variant') == 'target27_divisible99')
    }
    assert list(c['s'] for c in cases.values()) == [5, 27]
    for case in cases.values():
        digits, width = case['digits'], case['L']
        chain, s = case['orbit'], case['s']
        assert len(digits) == width and digits[-1] > 0
        assert all(0 <= d <= 9 for d in digits)
        assert sum(d * 10**i for i, d in enumerate(digits)) == chain[0]
        assert [d + digits[-i-1] for i, d in enumerate(digits)] == case['q']
        assert case['q'][1] == 0
        for a, b in zip(chain, chain[1:]):
            assert a + int(str(a)[::-1]) == b
            assert a != int(str(a)[::-1])
        assert chain[-1] == 11 * 10**s * (10**(s+2)-1)
    assert all(n % 99 == 0 for n in cases['large']['orbit'][:3])
    source = '''import P196.Foundations.LychrelDigitSums

/-!
Exact actual counterexamples to ancestral paired-column positivity, including
the version that assumes every antecedent is nonpalindromic.  These witnesses
land at regular targets in three ordinary additions.  They are not claimed to
lie on the orbit of 196 and do not settle its Lychrel conjecture.
-/
namespace X07AdaptiveZeros.BackwardZeroWitness
open DecimalDigits Lychrel196

'''
    for name, case in cases.items():
        source += lean_case(name, case)
    source += '''/-- The strengthened large witness also respects the divisibility
invariant already satisfied by ordinary regular-family orbits. -/
theorem large_divisible99_antecedents :
    ∀ t, t<3 → orbit large t%99=0 := by
  have hf : ∀ t : Fin 3, orbit large t.val%99=0 := by decide
  intro t ht
  exact hf ⟨t,ht⟩

'''
    source += '''/-- Even requiring a large regular target and nonpalindromic antecedents
does not make positivity backward-closed.  The zero belongs to actual
canonical decimal digits, not to an independently controlled relaxation. -/
theorem not_nonpal_backward_positive :
    ¬(∀ (n L s m : Nat) (d : Nat → Nat),
      Canonical n d L → 20≤s → 1≤m →
      (∀ t, t<m → ¬Palindrome (orbit n t)) →
      orbit n m=11*10^s*(10^(s+2)-1) →
      ∀ i, i<L → 0<columnSum d L i) := by
  intro h
  have hz := h large 55 27 3 largeDigits large_canonical (by decide) (by decide)
    large_nonpalindromic_antecedents large_three_steps 1 (by decide)
  rw [large_zero_paired_column] at hz
  omega

/-- Requiring divisibility by ninety-nine throughout the nonpalindromic
antecedent segment still does not restore the failed positivity invariant. -/
theorem not_nonpal_multiple99_backward_positive :
    ¬(∀ (n L s m : Nat) (d : Nat → Nat),
      Canonical n d L → 20≤s → 1≤m →
      (∀ t, t<m → ¬Palindrome (orbit n t)) →
      (∀ t, t<m → orbit n t%99=0) →
      orbit n m=11*10^s*(10^(s+2)-1) →
      ∀ i, i<L → 0<columnSum d L i) := by
  intro h
  have hz := h large 55 27 3 largeDigits large_canonical (by decide) (by decide)
    large_nonpalindromic_antecedents large_divisible99_antecedents
    large_three_steps 1 (by decide)
  rw [large_zero_paired_column] at hz
  omega

'''
    endpoints = []
    for name in cases:
        for suffix in ('canonical', 'paired_row', 'step_chain', 'three_steps',
                       'nonpalindromic_antecedents', 'zero_paired_column'):
            endpoint = f'{name}_{suffix}'
            endpoints.append('X07AdaptiveZeros.BackwardZeroWitness.' + endpoint)
            source += f'#print axioms {endpoint}\n'
    for endpoint in ('large_divisible99_antecedents', 'not_nonpal_backward_positive',
                     'not_nonpal_multiple99_backward_positive'):
        source += f'#print axioms {endpoint}\n'
        endpoints.append('X07AdaptiveZeros.BackwardZeroWitness.' + endpoint)
    source += 'end X07AdaptiveZeros.BackwardZeroWitness\n'
    target = ROOT / 'lean/P196/X07AdaptiveZeros/BackwardZeroWitness.lean'
    target.write_text(source)
    metadata = {
        'status': 'EXACT_INTEGER_CHECK_PASSED_LEAN_VERIFICATION_PENDING',
        'method': 'Literal construction and complete ordinary reverse-and-add; no enumeration',
        'source_path': str(target),
        'source_sha256': hashlib.sha256(target.read_bytes()).hexdigest(),
        'input_path': str(INPUT),
        'input_sha256': hashlib.sha256(INPUT.read_bytes()).hexdigest(),
        'generator_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'module': 'P196.X07AdaptiveZeros.BackwardZeroWitness',
        'endpoints': endpoints,
        'cases': cases,
        'scope': 'Refutes backward positivity, even for nonpalindromic, divisible-by-99 three-step ancestry of N_27; no orbit-of-196 membership claim.'
    }
    receipt = ROOT / 'backward_zero_witness.json'
    receipt.write_text(json.dumps(metadata, indent=2) + '\n')
    print(json.dumps({k:v for k,v in metadata.items() if k != 'cases'}, indent=2))


if __name__ == '__main__':
    main()
