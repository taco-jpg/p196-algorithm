import P196.Foundations.LychrelDigitSums

namespace P196.Research.SeventeenTargetRows
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

theorem targeted23_rows
    (p u t r q a b c : Nat)
    (hpLo : 2 ≤ p) (hpHi : p ≤ 9)
    (hu : u = (p + 1) % 10 + 9)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (_hU : 1 = (u + a) / 10)
    (hT : 1 = (t + b) / 10)
    (hR : 0 = (r + c) / 10)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10) (hNotZero : q ≠ 0) :
    (u = 14 → p = 4 ∧ t = 9 ∧ r = 0 ∧ q = 1 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∧
    (q = 3 → p = 5 ∧ u = 15 ∧ t = 10 ∧ r = 1 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∧
    (q = 4 → p = 5 ∧ u = 15 ∧ t = 10 ∧ r = 2 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∧
    (q = 13 → p = 6 ∧ u = 16 ∧ t = 12 ∧ r = 6 ∧ a = 0 ∧ b = 1 ∧ c = 1) ∧
    (q = 18 → p = 7 ∧ u = 17 ∧ t = 14 ∧ r = 9 ∧ a = 0 ∧ b = 0 ∧ c = 0) := by
  have hP : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by omega
  have hA : a = 0 ∨ a = 1 := by omega
  have hB : b = 0 ∨ b = 1 := by omega
  have hC : c = 0 ∨ c = 1 := by omega
  rcases hP with hP | hP | hP | hP | hP | hP | hP | hP <;>
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;>
    subst p a b c <;> subst u t r q <;> omega

theorem future_four_b24_lower
    (q d b : Nat) (hd : d ≤ 1)
    (hq : q = 0 ∨ q = 1 ∨ (14 ≤ q ∧ q ≤ 18))
    (hb : b = q % 10 + (4 + (q + d) / 10) % 10) :
    3 ≤ b := by
  rcases hq with hq | hq | hq
  · subst q
    omega
  · subst q
    omega
  · omega

theorem future_thirteen_b24_lower
    (q d b : Nat) (hd : d ≤ 1)
    (hqLo : 2 ≤ q) (hqHi : q ≤ 17)
    (hb : b = (q + 1) % 10 + (13 + (q + d) / 10) % 10) :
    3 ≤ b := by
  have hCut : (q + d) / 10 ≤ 1 := by omega
  have hMod : (13 + (q + d) / 10) % 10 = 3 + (q + d) / 10 := by omega
  rw [hMod] at hb
  omega

#print axioms targeted23_rows
#print axioms future_four_b24_lower
#print axioms future_thirteen_b24_lower
end P196.Research.SeventeenTargetRows
