import P196.Direct196Nongrowth.NongrowthOddBlockModFour
import P196.Direct196Nongrowth.Original1110ImageOddBlock
import P196.Direct196Nongrowth.Original1110OddBlockWitness

/-! Complete imported intended-type audit for the three-module oddblock cohort.
Four endpoints; source-only until this cohort completes native verification. -/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

open DecimalDigits FoldedDecimal

example (p : Nat → Nat) (L i : Nat) (hp : Admissible L p)
    (hng : carry p L = 0) (hi : i < L)
    (heven : ∀ j, j < i → nextColumns p L j % 2 = 0)
    (hodd : nextColumns p L i % 2 = 1) :
    (∀ j, j < i →
      carry p j = 0 ∧ carry p (L - 1 - j) = 0 ∧
        nextColumns p L j = 2 * p j ∧ p j ≤ 9) ∧
    carry p i = 0 ∧ carry p (L - 1 - i) = 1 ∧
      p i ≤ 8 ∧ nextColumns p L i = 2 * p i + 1 :=
  Direct196Nongrowth.first_odd_nongrowth_ports
    p L i hp hng hi heven hodd

example (p : Nat → Nat) (L a : Nat)
    (hp : Admissible L p) (hng : carry p L = 0)
    (ha : 2 * a < L)
    (heven : ∀ j, j < a → nextColumns p L j % 2 = 0)
    (hodd : ∀ j, a ≤ j → j < L - a →
      nextColumns p L j % 2 = 1 ∧ nextColumns p L j ≠ 9) :
    (L - 2 * a) % 4 = 0 :=
  Direct196Nongrowth.nongrowth_central_odd_block_mod_four
    p L a hp hng ha heven hodd

#print axioms Direct196Nongrowth.first_odd_nongrowth_ports
#print axioms Direct196Nongrowth.nongrowth_central_odd_block_mod_four

/-! Source-only complete intended-type audit; native verification pending. -/

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

example (t a L : Nat) (d r : Nat → Nat)
    (ht : 0 < t)
    (hcan : Canonical (orbit 196 t) d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i)
    (hgrammar : Direct196Nongrowth.Original1110Grammar r L)
    (ha : 2 * a < L)
    (heven : ∀ j, j < a → r j % 2 = 0)
    (hodd : ∀ j, a ≤ j → j < L - a → r j % 2 = 1 ∧ r j ≠ 9) :
    (L - 2 * a) % 4 = 0 :=
  Direct196Nongrowth.actual196_original1110_central_odd_block_mod_four
    t a L d r ht hcan hrep hgrammar ha heven hodd

#print axioms Direct196Nongrowth.actual196_original1110_central_odd_block_mod_four

open DecimalDigits FoldedDecimal Lychrel196

example :
    Canonical 910101010101010101010109
      (fun i => 910101010101010101010109 / 10 ^ i % 10) 24 ∧
    (∀ i, i < 24 →
      columnSum (fun j => 910101010101010101010109 / 10 ^ j % 10) 24 i =
        (if i = 0 ∨ i = 23 then 18 else 1)) ∧
    910101010101010101010109 % 11 = 0 ∧
    910101010101010101010109 % 9 = 2 ∧
    910101010101010101010109 % 3 ≠ 0 ∧
    Direct196Nongrowth.Original1110Grammar
      (fun i => if i = 0 ∨ i = 23 then 18 else 1) 24 ∧
    (∀ t : Fin 4, ¬ Palindrome (orbit 910101010101010101010109 t.val)) ∧
    Palindrome (orbit 910101010101010101010109 4) ∧
    ¬ (∃ (p : Nat → Nat) (U : Nat),
      Admissible U p ∧ nextWidth p U = 24 ∧
        ∀ i, i < 24 →
          nextColumns p U i = (if i = 0 ∨ i = 23 then 18 else 1)) :=
  Direct196Nongrowth.original1110_central22_nonimage_witness

#print axioms Direct196Nongrowth.original1110_central22_nonimage_witness
