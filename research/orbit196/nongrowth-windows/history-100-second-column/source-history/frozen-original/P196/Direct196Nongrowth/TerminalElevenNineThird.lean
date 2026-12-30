import P196.Direct196Nongrowth.TerminalElevenNineThirdScalar

namespace P196.Direct196Nongrowth.TerminalElevenNineThird
open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.TerminalElevenNineThirdScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 60000

private theorem outer_eq_two (x : Nat) (h : x + 10 = 12) : x = 2 := by omega
private theorem one_add_le_two (a : Nat) (h : a ≤ 1) : 1 + a ≤ 2 := by omega
private theorem shifted_eq (x a : Nat) (h : x + 20 = 21 + a) : x = 1 + a := by omega
private theorem next_second_bound (x y z w : Nat)
    (hy : y ≤ 2) (hz : z ≤ 1) (h : x + 10 * w = 2 * y + z) : x ≤ 5 := by omega
private theorem index_rules (N : Nat) (hN : 3 ≤ N) :
    N - 1 - 1 = N - 2 ∧ N - 1 - 2 = N - 3 ∧
    N - 1 + 1 = N ∧ N - 2 + 1 = N - 1 ∧ N + 1 - 2 = N - 1 := by omega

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
  have h1N : 1 < N := Nat.lt_of_lt_of_le (by decide : 1 < 3) hN
  have h2N : 2 < N := Nat.lt_of_lt_of_le (by decide : 2 < 3) hN
  have h1Next : 1 < N + 1 := Nat.lt_of_lt_of_le h1N (Nat.le_succ N)
  have h2Next : 2 < N + 1 := Nat.lt_of_lt_of_le h2N (Nat.le_succ N)
  obtain ⟨hSub11, hSub12, hSub1Add, hSub2Add, hAddSub2⟩ := index_rules N hN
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
  have hGBack1 := (folded_carry_transition g N 1 h1N hg.2.2.2.1).2
  have hGBack1' : carry g (N - 1) = carry g (N - 2) := by
    simpa only [hg1, hSub11, nine_bit _ ha] using hGBack1
  have hGBack2 := (folded_carry_transition g N 2 h2N hg.2.2.2.1).2
  have hGBack2' : carry g (N - 2) = (g 2 + carry g (N - 3)) / 10 := by
    simpa only [hSub12] using hGBack2
  have he0eq := next_column_overflow_outer g N hg.1 hcG
  have he0 : e 0 = 2 := by
    change e 0 + 10 * carry g 1 = g 0 + 1 at he0eq
    rw [hGLow1, hg0] at he0eq
    exact outer_eq_two _ he0eq
  have he1eq := next_column_overflow_interior g N 1 (by decide) h1N
    hg.2.2.2.1 hcG
  have he1 : e 1 = 1 + carry g (N - 2) := by
    change e 1 + 10 * (carry g 2 + carry g (N - 1 + 1)) =
      g 1 + g 0 + carry g 1 + carry g (N - 1) at he1eq
    rw [hSub1Add, hcG, hGLow2, hGLow1,
      hg0, hg1, hGBack1'] at he1eq
    exact shifted_eq _ _ he1eq
  have hEOneBound : e 1 ≤ 2 := by
    rw [he1]
    exact one_add_le_two _ ha
  have hELow1 : carry e 1 = 0 := by simp only [carry, he0]
  have hELow2 : carry e 2 = 0 := by
    rw [carry, hELow1]
    have hSmall : e 1 + 0 < 10 := by
      simpa only [Nat.add_zero] using Nat.lt_of_le_of_lt hEOneBound (by decide : 2 < 10)
    exact Nat.div_eq_of_lt hSmall
  have hELow3 : carry e 3 = e 2 / 10 := by rw [carry, hELow2, Nat.add_zero]
  have hEBack0 := carry_bounded e (N + 1) he.2.2.1 N (Nat.le_succ N)
  have hEBack1 := carry_bounded e (N + 1) he.2.2.1 (N - 1) (Nat.le_trans (Nat.sub_le N 1) (Nat.le_succ N))
  have hEBack2 := carry_bounded e (N + 1) he.2.2.1 (N - 2) (Nat.le_trans (Nat.sub_le N 2) (Nat.le_succ N))
  have hq0eq := next_column_no_overflow e (N + 1) 0 he.1 he.2.2.2.1 hcE
  have hq0 : q 0 ≤ 5 := by
    change q 0 + 10 * (carry e 1 + carry e (N + 1 - 0)) =
      2 * e 0 + carry e 0 + carry e (N + 1 - 1 - 0) at hq0eq
    simp only [Nat.sub_zero, Nat.add_sub_cancel, hELow1, hcE, he0,
      show carry e 0 = 0 from rfl] at hq0eq
    have hEq : q 0 = 4 + carry e N := by
      simpa only [Nat.add_zero, Nat.zero_add, Nat.mul_zero] using hq0eq
    rw [hEq]
    exact Nat.add_le_add_left hEBack0 4
  have hQLow1 : carry q 1 = 0 := by
    change (q 0 + 0) / 10 = 0
    exact Nat.div_eq_of_lt (by
      simpa only [Nat.add_zero] using Nat.lt_of_le_of_lt hq0 (by decide : 5 < 10))
  have hq1eq := next_column_no_overflow e (N + 1) 1 h1Next he.2.2.2.1 hcE
  have hq1 : q 1 ≤ 5 := by
    change q 1 + 10 * (carry e 2 + carry e (N + 1 - 1)) =
      2 * e 1 + carry e 1 + carry e (N + 1 - 1 - 1) at hq1eq
    simp only [Nat.add_sub_cancel, hELow1, hELow2] at hq1eq
    apply next_second_bound (q 1) (e 1) (carry e (N - 1)) (carry e N) hEOneBound hEBack1
    simpa only [Nat.add_zero, Nat.zero_add, hSub11] using hq1eq
  have hQLow2 : carry q 2 = 0 := by
    rw [carry, hQLow1]
    exact Nat.div_eq_of_lt (by
      simpa only [Nat.add_zero] using Nat.lt_of_le_of_lt hq1 (by decide : 5 < 10))
  have hQLow3 : carry q 3 = q 2 / 10 := by rw [carry, hQLow2, Nat.add_zero]
  have hQBack2 := carry_bounded q (N + 1) hq.2.2.1 (N - 2) (Nat.le_trans (Nat.sub_le N 2) (Nat.le_succ N))
  have he2eq := next_column_overflow_interior g N 2 (by decide) h2N
    hg.2.2.2.1 hcG
  have he2eq' : e 2 + 10 * ((g 2 + 1) / 10 + carry g (N - 2)) =
      g 2 + 10 + carry g (N - 2) := by
    change e 2 + 10 * (carry g 3 + carry g (N - 2 + 1)) =
      g 2 + g 1 + carry g 2 + carry g (N - 2) at he2eq
    rw [hSub2Add, hGBack1', hGLow3, hg1, hGLow2] at he2eq
    simpa only [Nat.add_assoc, Nat.reduceAdd] using he2eq
  have hERef := (folded_carry_transition e (N + 1) 2 h2Next he.2.2.2.1).2
  have hERef' : carry e (N - 1) = (e 2 + carry e (N - 2)) / 10 := by
    simpa only [hAddSub2, Nat.add_sub_cancel] using hERef
  have hQRef := (folded_carry_transition q (N + 1) 2 h2Next hq.2.2.2.1).2
  have hQRef' : carry q (N - 1) = (q 2 + carry q (N - 2)) / 10 := by
    simpa only [hAddSub2, Nat.add_sub_cancel] using hQRef
  have hq2eq := next_column_no_overflow e (N + 1) 2 h2Next he.2.2.2.1 hcE
  have hq2eq' : q 2 + 10 * (e 2 / 10 + (e 2 + carry e (N - 2)) / 10) =
      2 * e 2 + carry e (N - 2) := by
    change q 2 + 10 * (carry e 3 + carry e (N + 1 - 2)) =
      2 * e 2 + carry e 2 + carry e (N + 1 - 1 - 2) at hq2eq
    simpa only [hAddSub2, Nat.add_sub_cancel,
      hELow3, hELow2, hERef', Nat.add_zero] using hq2eq
  have hd2eq := next_column_no_overflow q (N + 1) 2 h2Next hq.2.2.2.1 hcQ
  have hd2eq' : d 2 + 10 * (q 2 / 10 + (q 2 + carry q (N - 2)) / 10) =
      2 * q 2 + carry q (N - 2) := by
    change d 2 + 10 * (carry q 3 + carry q (N + 1 - 2)) =
      2 * q 2 + carry q 2 + carry q (N + 1 - 1 - 2) at hd2eq
    simpa only [hAddSub2, Nat.add_sub_cancel,
      hQLow3, hQLow2, hQRef', Nat.add_zero] using hd2eq
  have hNot : ¬ (g 2 = 3 ∨ g 2 = 8 ∨ g 2 = 12 ∨ g 2 = 17) := by
    intro hBad
    have hMiddle := growing_bad_values (g 2) (e 2)
      (carry g (N - 2)) (carry g (N - 3)) hb hGBack2' he2eq' hBad
    have hHigh := two_flat_bad_values (e 2) (q 2) (d 2)
      (carry e (N - 2)) (carry q (N - 2)) hEBack2 hQBack2 hMiddle hq2eq' hd2eq'
    exact (by decide : ¬ (12 ≤ 9)) (Nat.le_trans hHigh hD)
  exact ⟨fun h => hNot (Or.inl h),
    fun h => hNot (Or.inr (Or.inl h)),
    fun h => hNot (Or.inr (Or.inr (Or.inl h))),
    fun h => hNot (Or.inr (Or.inr (Or.inr h)))⟩

#print axioms physical_terminal100_eleven_nine_third_exclusions

end P196.Direct196Nongrowth.TerminalElevenNineThird
