import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnTwoSixArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
A new symbolic fifth/sixth-column correlation for the SAME two/six-to-nine
fourth-column history. The physical adapter supplies the exact row1..5
emissions and actual shared high cuts. The row1 low fourth carry a is 0 or1.
No initial fifth value, table membership, or extra width is assumed here.
All arithmetic tactics are confined to small explicit private contexts.
This is a source checkpoint; native verification remains pending.
-/

private theorem first_lower (a y1 y2 c1 : Nat)
    (ha : a ≤ 1)
    (h : y2 = (y1 + a) % 10 + (4 - a) + (y1 + c1) / 10) :
    3 ≤ y2 := by
  omega

private theorem previous_lower (y2 y3 c2 : Nat)
    (hlo : 3 ≤ y2) (hhi : y2 ≤ 18) (hc : c2 ≤ 1)
    (hcut : (y2 + c2) / 10 = 0)
    (h : y3 = (y2 + 1) % 10 + (y2 + c2) % 10) :
    7 ≤ y3 := by
  omega

private theorem middle_cases (y3 y4 c3 c4 : Nat)
    (hlo : 7 ≤ y3) (hhi : y3 ≤ 18)
    (hc3 : c3 ≤ 1) (hc4 : c4 ≤ 1)
    (hcut : (y4 + c4) / 10 = 0)
    (h : y4 = y3 % 10 + 7 + (y3 + c3) / 10) :
    (y3 = 10 ∧ y4 = 8) ∨ (y3 = 11 ∧ y4 = 9) := by
  have hy4bound : y4 ≤ 9 := by omega
  have hquot : (y3 + c3) / 10 = 0 ∨ (y3 + c3) / 10 = 1 := by omega
  rcases hquot with hquot | hquot
  · have hsmall : y3 < 10 := by omega
    have hmod := Nat.mod_eq_of_lt hsmall
    rw [hquot, hmod] at h
    omega
  · rw [hquot] at h
    have hy3lower : 9 ≤ y3 := by omega
    by_cases hnine : y3 = 9
    · rw [hnine] at h
      omega
    · have hdiv : y3 / 10 = 1 := by omega
      have hmod := Nat.mod_add_div y3 10
      rw [hdiv] at hmod
      omega

private theorem predecessor_of_ten (y2 c2 : Nat)
    (hb : y2 ≤ 18) (hc : c2 ≤ 1)
    (hcut : (y2 + c2) / 10 = 0)
    (h : 10 = (y2 + 1) % 10 + (y2 + c2) % 10) :
    y2 = 4 ∧ c2 = 1 := by
  omega

private theorem first_residue (a y1 c1 : Nat)
    (ha : a ≤ 1) (hy : y1 ≤ 18) (hc : c1 ≤ 1)
    (h : 4 = (y1 + a) % 10 + (4 - a) + (y1 + c1) / 10) :
    (y1 + c1) % 10 ≤ 1 := by
  by_cases hsmall : y1 < 9
  · have hsum : y1 + c1 < 10 := by omega
    have hshift : y1 + a < 10 := by omega
    have hmod := Nat.mod_eq_of_lt hshift
    have hdiv := Nat.div_eq_of_lt hsum
    rw [hmod, hdiv] at h
    have hyzero : y1 = 0 := by omega
    rw [hyzero, Nat.zero_add, Nat.mod_eq_of_lt (by omega : c1 < 10)]
    exact hc
  · by_cases hnine : y1 = 9
    · subst y1
      have hac : a = 0 ∨ a = 1 := by omega
      have hcc : c1 = 0 ∨ c1 = 1 := by omega
      rcases hac with rfl | rfl <;> rcases hcc with rfl | rfl <;> omega
    · have hylo : 10 ≤ y1 := by omega
      have hdiv : (y1 + c1) / 10 = 1 := by omega
      have hshift : (y1 + a) / 10 = 1 := by omega
      have hmod := Nat.mod_add_div (y1 + a) 10
      rw [hshift] at hmod
      rw [hdiv] at h
      omega

private theorem second_sixth_small (z1 z2 y1 a c1 : Nat)
    (hr : (y1 + c1) % 10 ≤ 1)
    (h : z2 = (z1 + (y1 + a) / 10) % 10 + (y1 + c1) % 10) :
    z2 ≤ 10 := by
  have hm := Nat.mod_lt (z1 + (y1 + a) / 10) (by decide : 0 < 10)
  omega

private theorem third_sixth_cases (z2 z3 e2 : Nat)
    (hz : z2 ≤ 10) (he : e2 ≤ 1)
    (hcut : (z2 + e2) / 10 = 1)
    (h : z3 = z2 % 10 + (z2 + e2) % 10) :
    z3 = 0 ∨ z3 = 1 ∨ z3 = 9 := by
  omega

private theorem ten_mod_bit (c : Nat) (hc : c ≤ 1) :
    (10 + c) % 10 = c := by
  omega

private theorem fourth_sixth_small (z3 z4 c3 e3 : Nat)
    (hz : z3 = 0 ∨ z3 = 1 ∨ z3 = 9) (he : e3 ≤ 1)
    (hcut : (z3 + e3) / 10 = c3)
    (h : z4 = (z3 + 1) % 10 + c3) :
    z4 ≤ 2 := by
  rcases hz with rfl | rfl | rfl <;> omega

private theorem small_cut_zero (z e c : Nat)
    (hz : z ≤ 5) (he : e ≤ 1) (hcut : (z + e) / 10 = c) :
    c = 0 := by
  omega

private theorem fifth_sixth_small (z4 z5 e4 : Nat)
    (hz : z4 ≤ 2) (he : e4 ≤ 1)
    (h : z5 = z4 % 10 + (z4 + e4) % 10) :
    z5 ≤ 5 := by
  omega

private theorem fifth_nine_tail (y5 y6 c4 c5 : Nat)
    (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (hcut4 : (9 + c4) / 10 = 0)
    (h5 : y5 = (9 + 1) % 10 + (9 + c4) % 10)
    (hcut5 : (y5 + c5) / 10 = 1)
    (h6 : y6 = y5 % 10 + (y5 + c5) % 10) :
    y6 = 9 := by
  omega

/-- Same-column carry linkage forces the row-six fifth value to be 9 or14. -/
theorem two_six_nine_fifth_support
    (a y1 y2 y3 y4 y5 y6 z1 z2 z3 z4 z5 c1 c2 c3 c4 c5 e2 e3 e4 e5 : Nat)
    (ha : a ≤ 1)
    (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1)
    (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (he2 : e2 ≤ 1) (he3 : e3 ≤ 1) (he4 : e4 ≤ 1) (he5 : e5 ≤ 1)
    (hy1b : y1 ≤ 18) (hy2b : y2 ≤ 18) (hy3b : y3 ≤ 18)
    (hy2 : y2 = (y1 + a) % 10 + (4 - a) + (y1 + c1) / 10)
    (hB2 : (y2 + c2) / 10 = 0)
    (hy3 : y3 = (y2 + 1) % 10 + (y2 + c2) % 10)
    (hy4 : y4 = y3 % 10 + 7 + (y3 + c3) / 10)
    (hB4 : (y4 + c4) / 10 = 0)
    (hy5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hB5 : (y5 + c5) / 10 = 1)
    (hy6 : y6 = y5 % 10 + (y5 + c5) % 10)
    (hC2 : (z2 + e2) / 10 = c2)
    (hC3 : (z3 + e3) / 10 = c3)
    (hC4 : (z4 + e4) / 10 = c4)
    (hC5 : (z5 + e5) / 10 = c5)
    (hz2 : z2 = (z1 + (y1 + a) / 10) % 10 + (y1 + c1) % 10)
    (hz3 : z3 = (z2 + (y2 + 1) / 10) % 10 + (z2 + e2) % 10)
    (hz4 : z4 = (z3 + y3 / 10) % 10 + (y3 + c3) % 10)
    (hz5 : z5 = (z4 + (y4 + 1) / 10) % 10 + (z4 + e4) % 10) :
    y6 = 9 ∨ y6 = 14 := by
  have hy2lo := first_lower a y1 y2 c1 ha hy2
  have hy3lo := previous_lower y2 y3 c2 hy2lo hy2b hc2 hB2 hy3
  rcases middle_cases y3 y4 c3 c4 hy3lo hy3b hc3 hc4 hB4 hy4 with
    ⟨hy310, hy48⟩ | ⟨_, hy49⟩
  · have h10 : 10 = (y2 + 1) % 10 + (y2 + c2) % 10 := by
      simpa only [hy310] using hy3
    obtain ⟨hy24, hc21⟩ := predecessor_of_ten y2 c2 hy2b hc2 hB2 h10
    have h4 : 4 = (y1 + a) % 10 + (4 - a) + (y1 + c1) / 10 := by
      simpa only [hy24] using hy2
    have hres := first_residue a y1 c1 ha hy1b hc1 h4
    have hz2small := second_sixth_small z1 z2 y1 a c1 hres hz2
    have hz3eq : z3 = z2 % 10 + (z2 + e2) % 10 := by
      have h := hz3
      rw [hy24] at h
      simpa only [Nat.add_zero] using h
    have hcut2 : (z2 + e2) / 10 = 1 := hC2.trans hc21
    have hz3cases := third_sixth_cases z2 z3 e2 hz2small he2 hcut2 hz3eq
    have hz4eq : z4 = (z3 + 1) % 10 + c3 := by
      have h := hz4
      rw [hy310, ten_mod_bit c3 hc3] at h
      exact h
    have hz4small := fourth_sixth_small z3 z4 c3 e3 hz3cases he3 hC3 hz4eq
    have hc40 := small_cut_zero z4 e4 c4
      (Nat.le_trans hz4small (by decide : 2 ≤ 5)) he4 hC4
    have hz5eq : z5 = z4 % 10 + (z4 + e4) % 10 := by
      have h := hz5
      rw [hy48] at h
      simpa only [Nat.add_zero] using h
    have hz5small := fifth_sixth_small z4 z5 e4 hz4small he4 hz5eq
    have hc50 := small_cut_zero z5 e5 c5 hz5small he5 hC5
    have hy517 : y5 = 17 := by
      have h := hy5
      rw [hy48, hc40] at h
      exact h
    have hy614 : y6 = 14 := by
      have h := hy6
      rw [hy517, hc50] at h
      exact h
    exact Or.inr hy614
  · have hcut4 : (9 + c4) / 10 = 0 := by
      simpa only [hy49] using hB4
    have h5 : y5 = (9 + 1) % 10 + (9 + c4) % 10 := by
      simpa only [hy49] using hy5
    exact Or.inl (fifth_nine_tail y5 y6 c4 c5 hc4 hc5 hcut4 h5 hB5 hy6)

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnTwoSixArithmetic.two_six_nine_fifth_support

end P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnTwoSixArithmetic
