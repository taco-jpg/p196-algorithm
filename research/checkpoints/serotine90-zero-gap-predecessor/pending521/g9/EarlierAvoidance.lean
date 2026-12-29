import P196.Direct196Nongrowth.Earlier000NineTenLowImage

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
This separate adapter requires actual earlier nonpalindromicity explicitly.
A next-palindrome hypothesis alone does not imply that requirement. -/
namespace P196.Direct196Nongrowth.Earlier000NineTenFirstHit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineTenLowImage
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

theorem actual_nine_ten_forbidden_before_hit
    (T W : Nat) (g : Nat → Nat) (hT : 3 ≤ T)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hHead : columnSum g W 0 = 10)
    (hBefore : ∀ s, s < T + 1 → ¬ Palindrome (orbit 196 s)) :
    ¬ (∀ i, i < W → columnSum g W i = 9 ∨ columnSum g W i = 10) := by
  intro hBand
  exact hBefore (T - 1) (by omega)
    (actual_nine_ten_earlier_palindrome T W g hT hg hHead hBand)

#print axioms actual_nine_ten_forbidden_before_hit
end P196.Direct196Nongrowth.Earlier000NineTenFirstHit
