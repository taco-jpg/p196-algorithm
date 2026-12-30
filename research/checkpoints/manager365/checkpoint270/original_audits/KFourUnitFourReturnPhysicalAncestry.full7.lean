import P196.Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourReturnPhysicalControl
open Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (L i : Nat)
    (hq : ∀ k, k < L → q k ≤ 18)
    (hsym : ∀ k, k < L → q k = q (L - 1 - k))
    (hi : i < L)
    (h4 : output q i = 4)
    (h8 : output q (L - 1 - i) = 8)  : False := by
  exact @Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.four_eight_reflection_impossible q L i hq hsym hi h4 h8

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.four_eight_reflection_impossible
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.four_eight_reflection_impossible

example
    (N W i : Nat) (e : Nat → Nat)
    (ht : Canonical N e W)
    (hlead : 1 < e (W - 1))
    (hi : i < W)
    (h4 : e i = 4)
    (h8 : e (W - 1 - i) = 8)
    (n : Nat)  : step n ≠ N := by
  exact @Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.canonical_four_eight_not_image N W i e ht hlead hi h4 h8 n

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.canonical_four_eight_not_image
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.canonical_four_eight_not_image

example  :
    fixedWidth 0 = 50 ∧
    fixedDigits 0 0 = 1 ∧
    fixedDigits 0 (fixedWidth 0 - 1) = 2 ∧
    fixedDigits 0 1 = 4 ∧
    fixedDigits 0 (fixedWidth 0 - 1 - 1) = 8 := by
  exact @Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.fixed_oldest_digits

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.fixed_oldest_digits
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.fixed_oldest_digits

example (n : Nat)  :
    step n ≠ fixedValue 0 := by
  exact @Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.fixed_oldest_not_in_step_image n

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.fixed_oldest_not_in_step_image
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.fixed_oldest_not_in_step_image

example (k : Nat) (hk : 0 < k)  :
    orbit 196 k ≠ fixedValue 0 := by
  exact @Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.fixed_oldest_not_at_positive_clock k hk

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.fixed_oldest_not_at_positive_clock
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.fixed_oldest_not_at_positive_clock

example (t : Nat) (ht : 110 ≤ t)  :
    orbit 196 (t - 8) ≠ fixedValue 0 := by
  exact @Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.fixed_oldest_not_at_original_clock t ht

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.fixed_oldest_not_at_original_clock
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.fixed_oldest_not_at_original_clock

example (t : Nat)  :
    ¬ OriginalRowOccurrence t := by
  exact @Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.original_row_occurrence_false t

#check @Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.original_row_occurrence_false
#print axioms Direct196Nongrowth.KFourUnitFourReturnPhysicalAncestry.original_row_occurrence_false
