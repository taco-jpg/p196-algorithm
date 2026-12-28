import P196.Foundations.LychrelDigitSums

namespace P196.Research.SeventeenSurvivingRows
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

theorem future_three_values_impossible
    (q e f g b c : Nat) (he : e ≤ 1) (hf : f ≤ 1) (hg : g ≤ 1)
    (hq : q = 5 ∨ q = 9 ∨ q = 14)
    (hb : b = (q + 1) % 10 + (17 + (q + e) / 10) % 10)
    (hc : c = b % 10 + (b + f) % 10)
    (hLower : 9 ≤ b) (hSmall : (c + 1) % 10 + (c + g) % 10 ≤ 9) :
    False := by
  have hE : e = 0 ∨ e = 1 := by omega
  have hF : f = 0 ∨ f = 1 := by omega
  have hG : g = 0 ∨ g = 1 := by omega
  rcases hq with hq | hq | hq <;>
    rcases hE with hE | hE <;> rcases hF with hF | hF <;> rcases hG with hG | hG <;>
    subst q e f g <;> subst b c <;> omega

#print axioms future_three_values_impossible
end P196.Research.SeventeenSurvivingRows
