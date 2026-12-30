import P196.Foundations.LychrelDigitSums

/-!
A local terminal restriction for a genuine growing G=[11,9,...] followed
by two nongrowing rows. The third column of the final row is low. All words
and reflected carries belong to the same complete physical trajectory.
No selected earlier clock, first departure, or first-hit premise is used.
-/
namespace P196.Direct196Nongrowth.TerminalElevenNineThirdScalar

open DecimalDigits FoldedDecimal NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 20000

theorem nine_bit (b : Nat) (hb : b ≤ 1) : (9 + b) / 10 = b := by omega

theorem bit_cases (b : Nat) (hb : b ≤ 1) : b = 0 ∨ b = 1 := by omega

theorem solve_sum (x y z : Nat) (he : x + y = z) : x = z - y := by omega

#check nine_bit

theorem growing_bad_values
    (x y a b : Nat) (hb : b ≤ 1)
    (ha : a = (x + b) / 10)
    (he : y + 10 * ((x + 1) / 10 + a) = x + 10 + a)
    (hx : x = 3 ∨ x = 8 ∨ x = 12 ∨ x = 17) :
    y = 3 ∨ y = 8 ∨ y = 13 ∨ y = 18 := by
  rcases hx with rfl | rfl | rfl | rfl
  · have ha0 : a = 0 := by omega
    rw [ha0] at he
    exact Or.inr (Or.inr (Or.inl (by omega)))
  · have ha0 : a = 0 := by omega
    rw [ha0] at he
    exact Or.inr (Or.inr (Or.inr (by omega)))
  · have ha1 : a = 1 := by omega
    rw [ha1] at he
    exact Or.inl (by omega)
  · have ha1 : a = 1 := by omega
    rw [ha1] at he
    exact Or.inr (Or.inl (by omega))

#check growing_bad_values

theorem two_flat_bad_values
    (x y z b c : Nat) (hb : b ≤ 1) (hc : c ≤ 1)
    (hx : x = 3 ∨ x = 8 ∨ x = 13 ∨ x = 18)
    (hy : y + 10 * (x / 10 + (x + b) / 10) = 2 * x + b)
    (hz : z + 10 * (y / 10 + (y + c) / 10) = 2 * y + c) :
    12 ≤ z := by
  have hyValue := solve_sum y (10 * (x / 10 + (x + b) / 10)) (2 * x + b) hy
  subst y
  have hbCases := bit_cases b hb
  have hcCases := bit_cases c hc
  rcases hx with rfl | rfl | rfl | rfl <;>
    rcases hbCases with rfl | rfl <;>
    rcases hcCases with rfl | rfl <;>
    simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceSub, Nat.reduceDiv] at hz <;>
    omega

#check two_flat_bad_values


#print axioms growing_bad_values
#print axioms two_flat_bad_values
end P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
