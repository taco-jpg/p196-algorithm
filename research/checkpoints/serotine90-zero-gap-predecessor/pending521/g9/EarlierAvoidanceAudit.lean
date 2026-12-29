import P196.Direct196Nongrowth.Earlier000NineTenFirstHit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineTenFirstHit
set_option autoImplicit false
set_option Elab.async false

example (T W : Nat) (g : Nat → Nat) (hT : 3 ≤ T)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hHead : columnSum g W 0 = 10)
    (hBefore : ∀ s, s < T + 1 → ¬ Palindrome (orbit 196 s)) :
    ¬ (∀ i, i < W → columnSum g W i = 9 ∨ columnSum g W i = 10) := by
  exact actual_nine_ten_forbidden_before_hit T W g hT hg hHead hBefore

#print axioms actual_nine_ten_forbidden_before_hit
