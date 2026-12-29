import P196.Direct196Nongrowth.Earlier000S12FifthMatchedScalar

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000S12FifthMatchedScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

example
    (b r c x y : Nat) (hx : x ≤ 1) (hy : y ≤ 1)
    (hrBack : 0 = (r + x) / 10)
    (hcBack : 0 = (c + y) / 10)
    (hrEmit : b + 10 * ((r + 1) / 10) = 2 * r + 1 + x)
    (hcEmit : r + 10 * ((c + 1) / 10) = 2 * c + 1 + y)
    (hB : b = 12 ∨ b = 14 ∨ b = 15 ∨ b = 16) :
    (fun (b r c x y : Nat) => (b = 12 ∧ r = 5 ∧ c = 2 ∧ x = 1 ∧ y = 0) ∨
  (b = 14 ∧ r = 6 ∧ c = 2 ∧ x = 1 ∧ y = 1) ∨
  (b = 15 ∧ r = 7 ∧ c = 3 ∧ x = 0 ∧ y = 0) ∨
  (b = 16 ∧ r = 7 ∧ c = 3 ∧ x = 1 ∧ y = 0)) b r c x y ∧
    (r + 1) / 10 = 0 ∧ (c + 1) / 10 = 0 := by
  exact flat_four_value_predecessor_profiles b r c x y hx hy hrBack hcBack hrEmit hcEmit hB

example
    (c a eps back inner : Nat) (ha : a ≤ 18)
    (he : eps ≤ 1) (hf : back ≤ 1) (hz : inner ≤ 1)
    (hBack : back = (a + inner) / 10)
    (hEmit : c = (a + eps) % 10 + (3 + 9 * eps + back) % 10)
    (hSmall : c = 2 ∨ c = 3) :
    (fun (c a eps back inner : Nat) => (c = 3 ∧ a = 0 ∧ back = 0 ∧ (a + eps) / 10 = 0) ∨
  (a = 9 ∧ eps = 1 ∧ inner = back ∧
    c = 2 + back ∧ (a + eps) / 10 = 1)) c a eps back inner ∧ (a = 0 ∨ a = 9) := by
  exact small_growing_fifth_profiles c a eps back inner ha he hf hz hBack hEmit hSmall

#print axioms flat_four_value_predecessor_profiles
#print axioms small_growing_fifth_profiles
