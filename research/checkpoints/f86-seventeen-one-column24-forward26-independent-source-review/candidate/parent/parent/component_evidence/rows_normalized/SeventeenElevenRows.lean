import P196.Foundations.LychrelDigitSums

namespace P196.Research.SeventeenSurvivingRows
open DecimalDigits FoldedDecimal Lychrel196
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 1024
set_option maxHeartbeats 8000000

theorem surviving_eleven_rows
    (p u t r q a b c : Nat)
    (hpLo : 2 ≤ p) (hpHi : p ≤ 9)
    (hu : u = (p + 1) % 10 + 9)
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1)
    (_hU : 1 = (u + a) / 10)
    (hT : 1 = (t + b) / 10)
    (hR : 0 = (r + c) / 10)
    (ht : t = u % 10 + (u + a) % 10)
    (hr : r = (t + 1) % 10 + (t + b) % 10)
    (hq : q = r % 10 + (r + c) % 10) (hNotZero : q ≠ 0)
    (hNotU14 : u ≠ 14) (hNot3 : q ≠ 3) (hNot4 : q ≠ 4)
    (hNot13 : q ≠ 13) (hNot18 : q ≠ 18)
    (hNot5 : q ≠ 5) (hNot9 : q ≠ 9) (hNot14 : q ≠ 14) :
    (p = 9 ∧ u = 9 ∧ t = 9 ∧ r = 0 ∧ q = 1 ∧ a = 1 ∧ b = 1 ∧ c = 1) ∨
    (p = 5 ∧ u = 15 ∧ t = 10 ∧ r = 1 ∧ q = 2 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
    (p = 5 ∧ u = 15 ∧ t = 11 ∧ r = 3 ∧ q = 6 ∧ a = 1 ∧ b = 0 ∧ c = 0) ∨
    (p = 5 ∧ u = 15 ∧ t = 11 ∧ r = 3 ∧ q = 7 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (p = 5 ∧ u = 15 ∧ t = 11 ∧ r = 4 ∧ q = 8 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
    (p = 6 ∧ u = 16 ∧ t = 12 ∧ r = 5 ∧ q = 10 ∧ a = 0 ∧ b = 0 ∧ c = 0) ∨
    (p = 6 ∧ u = 16 ∧ t = 12 ∧ r = 5 ∧ q = 11 ∧ a = 0 ∧ b = 0 ∧ c = 1) ∨
    (p = 6 ∧ u = 16 ∧ t = 12 ∧ r = 6 ∧ q = 12 ∧ a = 0 ∧ b = 1 ∧ c = 0) ∨
    (p = 6 ∧ u = 16 ∧ t = 13 ∧ r = 7 ∧ q = 15 ∧ a = 1 ∧ b = 0 ∧ c = 1) ∨
    (p = 6 ∧ u = 16 ∧ t = 13 ∧ r = 8 ∧ q = 16 ∧ a = 1 ∧ b = 1 ∧ c = 0) ∨
    (p = 6 ∧ u = 16 ∧ t = 13 ∧ r = 8 ∧ q = 17 ∧ a = 1 ∧ b = 1 ∧ c = 1) := by
  have hP : p = 2 ∨ p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨ p = 9 := by
    clear hu ha hb hc _hU hT hR ht hr hq hNotZero hNotU14 hNot3 hNot4 hNot13 hNot18 hNot5 hNot9 hNot14
    omega
  have hA : a = 0 ∨ a = 1 := by
    clear hpLo hpHi hu hb hc _hU hT hR ht hr hq hNotZero hNotU14 hNot3 hNot4 hNot13 hNot18 hNot5 hNot9 hNot14 hP
    omega
  have hB : b = 0 ∨ b = 1 := by
    clear hpLo hpHi hu ha hc _hU hT hR ht hr hq hNotZero hNotU14 hNot3 hNot4 hNot13 hNot18 hNot5 hNot9 hNot14 hP hA
    omega
  have hC : c = 0 ∨ c = 1 := by
    clear hpLo hpHi hu ha hb _hU hT hR ht hr hq hNotZero hNotU14 hNot3 hNot4 hNot13 hNot18 hNot5 hNot9 hNot14 hP hA hB
    omega
  rcases hP with hP | hP | hP | hP | hP | hP | hP | hP <;>
    rcases hA with hA | hA <;> rcases hB with hB | hB <;> rcases hC with hC | hC <;>
    subst p a b c <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hu <;> subst u <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at ht <;> subst t <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hr <;> subst r <;>
    simp only [Nat.reduceAdd, Nat.reduceMod] at hq <;> subst q <;>
    simp only [Nat.reduceAdd, Nat.reduceDiv, Nat.reduceMod, Nat.reduceEqDiff,
      not_true_eq_false, not_false_eq_true, true_and, and_true,
      false_and, and_false, true_or, or_true, false_or, or_false] at *
  all_goals decide

#print axioms surviving_eleven_rows
end P196.Research.SeventeenSurvivingRows
