import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSixArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-!
Symbolic necessary fifth-coordinate cover for the time-six fourth=6 branch.
All quotient cuts refer to the same incoming history. No saved-table,
initial-fifth, future-row, or terminal-bound premise is assumed by this raw
statement. The separate physical consumer must produce every actual equation.
-/

private theorem growth_at_least_eight (y v c : Nat)
    (h : v = (y + 1) % 10 + 8 + (y + c) / 10) : 8 ≤ v := by
  omega

private theorem two_zero_cuts (y v c d : Nat)
    (hy : 8 ≤ y)
    (hcut : (y + c) / 10 = 0)
    (h : v = (y + 1) % 10 + (y + c) % 10)
    (hnext : (v + d) / 10 = 0) :
    y = 9 ∧ c = 0 ∧ v = 9 ∧ d = 0 := by
  have hcases : y = 8 ∨ y = 9 := by omega
  rcases hcases with h8 | h9
  · have hm : (y + c) % 10 = y + c := Nat.mod_eq_of_lt (by omega)
    rw [hm, h8] at h
    have hv : 17 ≤ v := by omega
    omega
  · have hc0 : c = 0 := by omega
    rw [h9, hc0] at h
    have hv9 : v = 9 := h
    have hd0 : d = 0 := by
      rw [hv9] at hnext
      omega
    exact ⟨h9, hc0, hv9, hd0⟩

private theorem growth_before_nine (y c : Nat)
    (hy : y ≤ 18) (hc : c ≤ 1)
    (h : 9 = (y + 1) % 10 + 8 + (y + c) / 10) :
    y = 0 ∨ y = 9 := by
  by_cases hlow : y < 9
  · have hm : (y + 1) % 10 = y + 1 := Nat.mod_eq_of_lt (by omega)
    have hq : (y + c) / 10 = 0 := by omega
    rw [hm, hq] at h
    exact Or.inl (by omega)
  · by_cases hy9 : y = 9
    · exact Or.inr hy9
    · have hten : 10 ≤ y := by omega
      have hq : (y + c) / 10 = 1 := by omega
      have hqy : (y + 1) / 10 = 1 := by omega
      have hm := Nat.mod_add_div (y + 1) 10
      rw [hqy] at hm
      omega

private theorem nongrowth_before_zero_nine (y v c : Nat)
    (hy : y ≤ 18) (hc : c ≤ 1)
    (hcut : (y + c) / 10 = 1)
    (hv : v = 0 ∨ v = 9)
    (h : v = (y + 1) % 10 + (y + c) % 10) :
    y = 9 ∨ y = 14 := by
  by_cases hlow : y < 10
  · exact Or.inl (by omega)
  · have hten : 10 ≤ y := by omega
    have hq : (y + 1) / 10 = 1 := by omega
    have hm1 := Nat.mod_add_div (y + 1) 10
    have hm2 := Nat.mod_add_div (y + c) 10
    rw [hq] at hm1
    rw [hcut] at hm2
    exact Or.inr (by omega)

private theorem growth_before_nine_fourteen (y v c : Nat)
    (hy : y ≤ 18) (hc : c ≤ 1)
    (hv : v = 9 ∨ v = 14)
    (h : v = (y + 1) % 10 + 8 + (y + c) / 10) :
    y = 0 ∨ y = 5 ∨ y = 9 ∨ y = 14 := by
  by_cases hlow : y < 9
  · have hm : (y + 1) % 10 = y + 1 := Nat.mod_eq_of_lt (by omega)
    have hq : (y + c) / 10 = 0 := by omega
    rw [hm, hq] at h
    omega
  · by_cases hy9 : y = 9
    · exact Or.inr (Or.inr (Or.inl hy9))
    · have hten : 10 ≤ y := by omega
      have hq : (y + c) / 10 = 1 := by omega
      have hqy : (y + 1) / 10 = 1 := by omega
      have hm := Nat.mod_add_div (y + 1) 10
      rw [hqy] at hm
      omega

private theorem initial_predecessor (y v c : Nat)
    (hc : c ≤ 1)
    (hcut : (y + c) / 10 = 0)
    (hv : v = 0 ∨ v = 5 ∨ v = 9 ∨ v = 14)
    (h : v = y % 10 + (y + c) % 10) :
    y = 0 ∨ y = 2 ∨ y = 4 ∨ y = 7 := by
  have hm0 : y % 10 = y := Nat.mod_eq_of_lt (by omega)
  have hm1 : (y + c) % 10 = y + c := Nat.mod_eq_of_lt (by omega)
  rw [hm0, hm1] at h
  omega

theorem fourth_six_fifth_joint_support
    (y0 y1 y2 y3 y4 y5 y6 c0 c1 c2 c3 c4 c5 : Nat)
    (hc0 : c0 ≤ 1) (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1)
    (hy1 : y1 ≤ 18) (hy2 : y2 ≤ 18) (hy3 : y3 ≤ 18)
    (hcut0 : (y0 + c0) / 10 = 0)
    (h1 : y1 = y0 % 10 + (y0 + c0) % 10)
    (h2 : y2 = (y1 + 1) % 10 + 8 + (y1 + c1) / 10)
    (hcut2 : (y2 + c2) / 10 = 1)
    (h3 : y3 = (y2 + 1) % 10 + (y2 + c2) % 10)
    (h4 : y4 = (y3 + 1) % 10 + 8 + (y3 + c3) / 10)
    (hcut4 : (y4 + c4) / 10 = 0)
    (h5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hcut5 : (y5 + c5) / 10 = 0)
    (h6 : y6 = (y5 + 1) % 10 + (y5 + c5) % 10) :
    y6 = 9 ∧ (y0 = 0 ∨ y0 = 2 ∨ y0 = 4 ∨ y0 = 7) := by
  have hlo4 := growth_at_least_eight y3 y4 c3 h4
  obtain ⟨hy4nine, _, hy5nine, hc5zero⟩ :=
    two_zero_cuts y4 y5 c4 c5 hlo4 hcut4 h5 hcut5
  have hy6nine : y6 = 9 := by
    simpa only [hy5nine, hc5zero] using h6
  have hs3 := growth_before_nine y3 c3 hy3 hc3 (hy4nine.symm.trans h4)
  have hs2 := nongrowth_before_zero_nine y2 y3 c2 hy2 hc2 hcut2 hs3 h3
  have hs1 := growth_before_nine_fourteen y1 y2 c1 hy1 hc1 hs2 h2
  have hs0 := initial_predecessor y0 y1 c0 hc0 hcut0 hs1 h1
  exact ⟨hy6nine, hs0⟩

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSixArithmetic.fourth_six_fifth_joint_support

end P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleSixArithmetic
