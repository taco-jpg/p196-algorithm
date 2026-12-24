#!/usr/bin/env python3
"""An explicit ordinary image with zero paired columns and a regular return.

This evaluates one symbolic construction; it does not enumerate ancestors.
Every mathematical claim in the payload has a corresponding Lean endpoint.
"""
from pathlib import Path
import hashlib
import json

ROOT = Path(__file__).resolve().parent


def reverse(n):
    return int(str(n)[::-1])


def digits(n):
    return [int(c) for c in reversed(str(n))]


def pairs(n):
    d = digits(n)
    return [a+b for a, b in zip(d, reversed(d))]


def canonical(name, value, ds):
    literal = ','.join(map(str, ds))
    width = len(ds)
    return f'''def {name} : Nat := {value}
def {name}Digits (i : Nat) : Nat := ([{literal}] : List Nat).getD i 0

theorem {name}_canonical : Canonical {name} {name}Digits {width} := by
  refine ⟨by decide,?_,by decide,by decide⟩
  have hf : ∀ i : Fin {width}, {name}Digits i.val≤9 := by decide
  intro i hi
  exact hf ⟨i,hi⟩

'''


def main():
    half = [9, 0, 4, 10, 8, 14, 18] + [9, 18] * 14
    q = half + [18] + half[::-1]
    width, s = len(q), len(half)
    ds = [max(a-9, 0) if 2*i < width-1 else
          min(a, 9) if 2*i > width-1 else a//2
          for i, a in enumerate(q)]
    value = sum(a * 10**i for i, a in enumerate(ds))
    chain = [value]
    for _ in range(4):
        chain.append(chain[-1] + reverse(chain[-1]))
    assert width == 71 and s == 35
    assert pairs(chain[0]) == q
    assert chain[4] == 11 * 10**s * (10**(s+2)-1)
    assert all(n % 99 == 0 and n != reverse(n) for n in chain[:4])
    assert len(digits(chain[1])) == width
    assert pairs(chain[0])[1] == pairs(chain[1])[1] == 0
    before, image, second, third, target = chain
    source = '''import P196.Foundations.LychrelDigitSums

/-!
An ordinary image with an actual zero paired column reaches N_35 in three
further additions.  Its genuine predecessor and all three antecedents are
nonpalindromic multiples of ninety-nine.  Thus requiring a zero ancestor to
have a preceding ordinary step does not repair blanket backward positivity.

The earlier BackwardZeroWitness counterexample is reused as prior work,
not reproved.  This is a new explicit image witness.  No membership in the
orbit of 196, regular-family source, or P196 verdict is asserted.
-/
namespace X07AdaptiveZeros.BackwardImageZeroWitness
open DecimalDigits Lychrel196

set_option maxRecDepth 10000

'''
    source += canonical('before', before, digits(before))
    source += canonical('image', image, digits(image))
    pq = ','.join(map(str, pairs(before)))
    iq = ','.join(map(str, pairs(image)))
    source += f'''theorem paired_rows :
    (List.range 71).map (columnSum beforeDigits 71)=[{pq}] ∧
    (List.range 71).map (columnSum imageDigits 71)=[{iq}] := by decide

theorem step_chain :
    step before=image ∧
    step image={second} ∧
    step {second}={third} ∧
    step {third}=11*10^35*(10^37-1) := by decide

theorem four_steps : orbit before 4=11*10^35*(10^37-1) := by
  change step (step (step (step before)))=_
  rw [step_chain.1,step_chain.2.1,step_chain.2.2.1,step_chain.2.2.2]

theorem image_three_steps : orbit image 3=11*10^35*(10^37-1) := by
  rw [←step_chain.1,orbit_from_step]
  exact four_steps

theorem zeros_before_and_after :
    columnSum beforeDigits 71 1=0 ∧ columnSum imageDigits 71 1=0 := by decide

theorem all_four_antecedents :
    ∀ t, t<4 → ¬Palindrome (orbit before t) ∧ orbit before t%99=0 := by
  have hf : ∀ t : Fin 4,
      ¬Palindrome (orbit before t.val) ∧ orbit before t.val%99=0 := by decide
  intro t ht
  exact hf ⟨t,ht⟩

theorem image_antecedents :
    ∀ t, t<3 → ¬Palindrome (orbit image t) ∧ orbit image t%99=0 := by
  intro t ht
  simpa only [←step_chain.1,orbit_from_step] using
    all_four_antecedents (t+1) (by omega)

/-- Positivity is not backward-closed even inside the ordinary image,
with a nonpalindromic divisible-by-99 predecessor and antecedent segment. -/
theorem not_image_backward_positive :
    ¬(∀ (x n L s m : Nat) (d : Nat → Nat),
      0<x → ¬Palindrome x → x%99=0 → n=step x →
      Canonical n d L → 27≤s → 1≤m →
      (∀ t, t<m → ¬Palindrome (orbit n t) ∧ orbit n t%99=0) →
      orbit n m=11*10^s*(10^(s+2)-1) →
      ∀ i, i<L → 0<columnSum d L i) := by
  intro h
  have hbefore := all_four_antecedents 0 (by decide)
  have hz := h before image 71 35 3 imageDigits (by decide)
    hbefore.1 hbefore.2 step_chain.1.symm image_canonical
    (by decide) (by decide) image_antecedents image_three_steps 1 (by decide)
  rw [zeros_before_and_after.2] at hz
  omega

'''
    names = ['before_canonical', 'image_canonical', 'paired_rows',
             'step_chain', 'four_steps', 'image_three_steps',
             'zeros_before_and_after', 'all_four_antecedents',
             'image_antecedents', 'not_image_backward_positive']
    for name in names:
        source += f'#print axioms {name}\n'
    source += 'end X07AdaptiveZeros.BackwardImageZeroWitness\n'
    path = ROOT / 'lean/P196/X07AdaptiveZeros/BackwardImageZeroWitness.lean'
    path.write_text(source)
    payload = {
        'status': 'EXACT_INTEGER_CHECK_PASSED_LEAN_VERIFICATION_PENDING',
        'method': 'One literal symbolic construction; no ancestor enumeration',
        's': s, 'width': width, 'half': half,
        'orbit': [str(n) for n in chain],
        'digits': [digits(n) for n in chain],
        'paired_rows': [pairs(n) for n in chain],
        'source_path': str(path),
        'source_sha256': hashlib.sha256(path.read_bytes()).hexdigest(),
        'generator_sha256': hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        'module': 'P196.X07AdaptiveZeros.BackwardImageZeroWitness',
        'endpoints': ['X07AdaptiveZeros.BackwardImageZeroWitness.'+n for n in names],
        'scope': 'Counterexample to backward positivity restricted to ordinary images with nonpalindromic multiple99 predecessor and antecedents, landing at N35; no orbit196 claim.'
    }
    out = ROOT / 'backward_image_zero_witness.json'
    out.write_text(json.dumps(payload, indent=2)+'\n')
    print(json.dumps({k:v for k,v in payload.items()
                      if k not in ['digits', 'paired_rows', 'half']}, indent=2))


if __name__ == '__main__':
    main()
