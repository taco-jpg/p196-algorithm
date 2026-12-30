import P196.Foundations.LychrelDigitSums

/-!
A local terminal restriction for a genuine growing G=[11,9,...] followed
by two nongrowing rows. The third column of the final row is low. All words
and reflected carries belong to the same complete physical trajectory.
No selected earlier clock, first departure, or first-hit premise is used.
-/
namespace P196.Direct196Nongrowth.TerminalElevenNineThird

open DecimalDigits FoldedDecimal NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

private theorem nine_bit (b : Nat) (hb : b ≤ 1) : (9 + b) / 10 = b := by omega

private theorem bit_cases (b : Nat) (hb : b ≤ 1) : b = 0 ∨ b = 1 := by omega

private theorem solve_sum (x y z : Nat) (he : x + y = z) : x = z - y := by omega

#check nine_bit

private theorem growing_bad_values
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

private theorem two_flat_bad_values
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

/-- Four third coefficients are incompatible with a low third coefficient
three actual steps later under the specified terminal100 clock. -/
theorem physical_terminal100_eleven_nine_third_exclusions
    (g : Nat → Nat) (N : Nat)
    (hg : Admissible N g) (hN : 3 ≤ N)
    (hg0 : g 0 = 11) (hg1 : g 1 = 9)
    (hcG : carry g N = 1)
    (hcE : carry (nextColumns g N) (N + 1) = 0)
    (hcQ : carry (nextColumns (nextColumns g N) (N + 1)) (N + 1) = 0)
    (hD : nextColumns (nextColumns (nextColumns g N) (N + 1)) (N + 1) 2 ≤ 9) :
    g 2 ≠ 3 ∧ g 2 ≠ 8 ∧ g 2 ≠ 12 ∧ g 2 ≠ 17 := by
  let e := nextColumns g N
  let q := nextColumns e (N + 1)
  let d := nextColumns q (N + 1)
  change carry e (N + 1) = 0 at hcE
  change carry q (N + 1) = 0 at hcQ
  change d 2 ≤ 9 at hD
  have he : Admissible (N + 1) e := by
    simpa only [nextWidth, hcG, Nat.one_ne_zero, if_false] using admissible_next g N hg
  have hq : Admissible (N + 1) q := by
    simpa only [nextWidth, hcE, if_true] using admissible_next e (N + 1) he
  have hGLow1 : carry g 1 = 1 := by simp only [carry, hg0]
  have hGLow2 : carry g 2 = 1 := by simp only [carry, hg0, hg1]
  have hGLow3 : carry g 3 = (g 2 + 1) / 10 := by rw [carry, hGLow2]
  have ha := carry_bounded g N hg.2.2.1 (N - 2) (Nat.sub_le N 2)
  have hb := carry_bounded g N hg.2.2.1 (N - 3) (Nat.sub_le N 3)
  have hGBack1 := (folded_carry_transition g N 1 (by omega) hg.2.2.2.1).2
  have hGBack1' : carry g (N - 1) = carry g (N - 2) := by
    simpa only [hg1, show N - 1 - 1 = N - 2 by omega, nine_bit _ ha] using hGBack1
  have hGBack2 := (folded_carry_transition g N 2 (by omega) hg.2.2.2.1).2
  have hGBack2' : carry g (N - 2) = (g 2 + carry g (N - 3)) / 10 := by
    simpa only [show N - 1 - 2 = N - 3 by omega] using hGBack2
  have he0eq := next_column_overflow_outer g N hg.1 hcG
  have he0 : e 0 = 2 := by
    change e 0 + 10 * carry g 1 = g 0 + 1 at he0eq
    omega
  have he1eq := next_column_overflow_interior g N 1 (by decide) (by omega)
    hg.2.2.2.1 hcG
  have he1 : e 1 = 1 + carry g (N - 2) := by
    change e 1 + 10 * (carry g 2 + carry g (N - 1 + 1)) =
      g 1 + g 0 + carry g 1 + carry g (N - 1) at he1eq
    rw [show N - 1 + 1 = N by omega, hcG, hGLow2, hGLow1,
      hg0, hg1, hGBack1'] at he1eq
    omega
  have hELow1 : carry e 1 = 0 := by simp only [carry, he0]
  have hELow2 : carry e 2 = 0 := by
    rw [carry, hELow1]
    have hSmall : e 1 + 0 < 10 := by omega
    exact Nat.div_eq_of_lt hSmall
  have hELow3 : carry e 3 = e 2 / 10 := by rw [carry, hELow2, Nat.add_zero]
  have hEBack0 := carry_bounded e (N + 1) he.2.2.1 N (by omega)
  have hEBack1 := carry_bounded e (N + 1) he.2.2.1 (N - 1) (by omega)
  have hEBack2 := carry_bounded e (N + 1) he.2.2.1 (N - 2) (by omega)
  have hq0eq := next_column_no_overflow e (N + 1) 0 he.1 he.2.2.2.1 hcE
  have hq0 : q 0 ≤ 5 := by
    change q 0 + 10 * (carry e 1 + carry e (N + 1 - 0)) =
      2 * e 0 + carry e 0 + carry e (N + 1 - 1 - 0) at hq0eq
    simp only [Nat.sub_zero, Nat.add_sub_cancel, hELow1, hcE, he0,
      show carry e 0 = 0 from rfl] at hq0eq
    omega
  have hQLow1 : carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    exact Nat.div_eq_of_lt (by omega)
  have hq1eq := next_column_no_overflow e (N + 1) 1 (by omega) he.2.2.2.1 hcE
  have hq1 : q 1 ≤ 5 := by
    change q 1 + 10 * (carry e 2 + carry e (N + 1 - 1)) =
      2 * e 1 + carry e 1 + carry e (N + 1 - 1 - 1) at hq1eq
    simp only [Nat.add_sub_cancel, hELow1, hELow2] at hq1eq
    omega
  have hQLow2 : carry q 2 = 0 := by
    rw [carry, hQLow1]
    exact Nat.div_eq_of_lt (by omega)
  have hQLow3 : carry q 3 = q 2 / 10 := by rw [carry, hQLow2, Nat.add_zero]
  have hQBack2 := carry_bounded q (N + 1) hq.2.2.1 (N - 2) (by omega)
  have he2eq := next_column_overflow_interior g N 2 (by decide) (by omega)
    hg.2.2.2.1 hcG
  have he2eq' : e 2 + 10 * ((g 2 + 1) / 10 + carry g (N - 2)) =
      g 2 + 10 + carry g (N - 2) := by
    change e 2 + 10 * (carry g 3 + carry g (N - 2 + 1)) =
      g 2 + g 1 + carry g 2 + carry g (N - 2) at he2eq
    rw [show N - 2 + 1 = N - 1 by omega, hGBack1', hGLow3, hg1, hGLow2] at he2eq
    omega
  have hERef := (folded_carry_transition e (N + 1) 2 (by omega) he.2.2.2.1).2
  have hERef' : carry e (N - 1) = (e 2 + carry e (N - 2)) / 10 := by
    simpa only [show N + 1 - 2 = N - 1 by omega, Nat.add_sub_cancel] using hERef
  have hQRef := (folded_carry_transition q (N + 1) 2 (by omega) hq.2.2.2.1).2
  have hQRef' : carry q (N - 1) = (q 2 + carry q (N - 2)) / 10 := by
    simpa only [show N + 1 - 2 = N - 1 by omega, Nat.add_sub_cancel] using hQRef
  have hq2eq := next_column_no_overflow e (N + 1) 2 (by omega) he.2.2.2.1 hcE
  have hq2eq' : q 2 + 10 * (e 2 / 10 + (e 2 + carry e (N - 2)) / 10) =
      2 * e 2 + carry e (N - 2) := by
    change q 2 + 10 * (carry e 3 + carry e (N + 1 - 2)) =
      2 * e 2 + carry e 2 + carry e (N + 1 - 1 - 2) at hq2eq
    simpa only [show N + 1 - 2 = N - 1 by omega, Nat.add_sub_cancel,
      hELow3, hELow2, hERef', Nat.add_zero] using hq2eq
  have hd2eq := next_column_no_overflow q (N + 1) 2 (by omega) hq.2.2.2.1 hcQ
  have hd2eq' : d 2 + 10 * (q 2 / 10 + (q 2 + carry q (N - 2)) / 10) =
      2 * q 2 + carry q (N - 2) := by
    change d 2 + 10 * (carry q 3 + carry q (N + 1 - 2)) =
      2 * q 2 + carry q 2 + carry q (N + 1 - 1 - 2) at hd2eq
    simpa only [show N + 1 - 2 = N - 1 by omega, Nat.add_sub_cancel,
      hQLow3, hQLow2, hQRef', Nat.add_zero] using hd2eq
  have hNot : ¬ (g 2 = 3 ∨ g 2 = 8 ∨ g 2 = 12 ∨ g 2 = 17) := by
    intro hBad
    have hMiddle := growing_bad_values (g 2) (e 2)
      (carry g (N - 2)) (carry g (N - 3)) hb hGBack2' he2eq' hBad
    have hHigh := two_flat_bad_values (e 2) (q 2) (d 2)
      (carry e (N - 2)) (carry q (N - 2)) hEBack2 hQBack2 hMiddle hq2eq' hd2eq'
    omega
  exact ⟨fun h => hNot (Or.inl h),
    fun h => hNot (Or.inr (Or.inl h)),
    fun h => hNot (Or.inr (Or.inr (Or.inl h))),
    fun h => hNot (Or.inr (Or.inr (Or.inr h)))⟩

#print axioms physical_terminal100_eleven_nine_third_exclusions

end P196.Direct196Nongrowth.TerminalElevenNineThird
