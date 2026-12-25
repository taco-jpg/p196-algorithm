import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFourArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-!
Symbolic arithmetic for the row-six fourth=4 branch of the complete
same-history fifth-tuple cover. Actual physical transport is separate.
The two statements share real carry variables when used by that transport;
no table membership or finite-search completeness is assumed here.
-/

private theorem future_upper (y v b : Nat) (hb : b ≤ 1)
    (h : v = y % 10 + 4 + b) : v ≤ 14 := by
  have hm := Nat.mod_lt y (by decide : 0 < 10)
  omega

private theorem future_middle (y v c d : Nat)
    (hy : y ≤ 14) (hc : c ≤ 1) (hd : d ≤ 1)
    (hcut : (y + c) / 10 = 1)
    (h : v = (y + 1) % 10 + (y + c) % 10)
    (hnext : (v + d) / 10 = 1) : y = 14 := by
  by_cases hlow : y < 10
  · have hy9 : y = 9 := by omega
    have hc1 : c = 1 := by omega
    rw [hy9, hc1] at h
    have hv0 : v = 0 := h
    rw [hv0] at hnext
    omega
  · have hten : 10 ≤ y := by omega
    have hq : (y + 1) / 10 = 1 := by omega
    have hm1 := Nat.mod_add_div (y + 1) 10
    have hm2 := Nat.mod_add_div (y + c) 10
    rw [hq] at hm1
    rw [hcut] at hm2
    have hlo : 10 ≤ v + d := by omega
    omega

private theorem future_start (y b c : Nat)
    (hy : y ≤ 18) (hc : c ≤ 1)
    (h : 14 = y % 10 + 4 + b)
    (hcut : (y + c) / 10 = b) :
    y = 9 ∧ b = 1 ∧ c = 1 := by
  have hb : b ≤ 1 := by omega
  have hm_lt := Nat.mod_lt y (by decide : 0 < 10)
  have hb1 : b = 1 := by omega
  have hrem : y % 10 = 9 := by omega
  have hq : y / 10 ≤ 1 := by omega
  have hm := Nat.mod_add_div y 10
  have hy9 : y = 9 := by omega
  have hc1 : c = 1 := by
    rw [hy9, hb1] at hcut
    omega
  exact ⟨hy9, hb1, hc1⟩

private theorem before_nine (y c : Nat) (hc : c ≤ 1)
    (hcut : (y + c) / 10 = 0)
    (h : 9 = (y + 1) % 10 + (y + c) % 10) :
    y = 4 ∨ y = 9 := by
  by_cases hy9 : y = 9
  · exact Or.inr hy9
  · have hy8 : y ≤ 8 := by omega
    have hm1 : (y + 1) % 10 = y + 1 :=
      Nat.mod_eq_of_lt (by omega)
    have hm2 : (y + c) % 10 = y + c :=
      Nat.mod_eq_of_lt (by omega)
    rw [hm1, hm2] at h
    exact Or.inl (by omega)

private theorem before_four_or_nine (y v c : Nat)
    (hy : y ≤ 18) (hc : c ≤ 1)
    (hcut : (y + c) / 10 = 1)
    (hv : v = 4 ∨ v = 9)
    (h : v = (y + 1) % 10 + (y + c) % 10) :
    y = 11 ∨ y = 14 := by
  by_cases hlow : y < 10
  · have hy9 : y = 9 := by omega
    have hc1 : c = 1 := by omega
    rw [hy9, hc1] at h
    have hv0 : v = 0 := h
    omega
  · have hten : 10 ≤ y := by omega
    have hq : (y + 1) / 10 = 1 := by omega
    have hm1 := Nat.mod_add_div (y + 1) 10
    have hm2 := Nat.mod_add_div (y + c) 10
    rw [hq] at hm1
    rw [hcut] at hm2
    omega

private theorem growth_before_eleven_fourteen (y v c : Nat)
    (hy : y ≤ 18) (hc : c ≤ 1)
    (hv : v = 11 ∨ v = 14)
    (h : v = y % 10 + 8 + (y + c) / 10) :
    y = 3 ∨ y = 6 ∨ y = 12 ∨ y = 15 := by
  by_cases hlow : y < 10
  · have hm : y % 10 = y := Nat.mod_eq_of_lt hlow
    rw [hm] at h
    have hy6 : y ≤ 6 := by omega
    have hq : (y + c) / 10 = 0 := by omega
    omega
  · have hten : 10 ≤ y := by omega
    have hq : (y + c) / 10 = 1 := by omega
    have hqy : y / 10 = 1 := by omega
    have hm := Nat.mod_add_div y 10
    rw [hqy] at hm
    omega

private theorem first_growth_upper (a y v c : Nat)
    (hy : y ≤ 18) (hc : c ≤ 1)
    (h : v = (y + a) % 10 + (4 - a) + (y + c) / 10) :
    v ≤ 14 := by
  have hm := Nat.mod_lt (y + a) (by decide : 0 < 10)
  have hq : (y + c) / 10 ≤ 1 := by omega
  omega

private theorem second_predecessor (y v c : Nat)
    (hy : y ≤ 14) (hc : c ≤ 1)
    (hcut : (y + c) / 10 = 1)
    (hv : v = 3 ∨ v = 6 ∨ v = 12 ∨ v = 15)
    (h : v = (y + 1) % 10 + (y + c) % 10) :
    y = 11 ∨ y = 12 := by
  by_cases hlow : y < 10
  · have hy9 : y = 9 := by omega
    have hc1 : c = 1 := by omega
    rw [hy9, hc1] at h
    have hv0 : v = 0 := h
    omega
  · have hten : 10 ≤ y := by omega
    have hq : (y + 1) / 10 = 1 := by omega
    have hm1 := Nat.mod_add_div (y + 1) 10
    have hm2 := Nat.mod_add_div (y + c) 10
    rw [hq] at hm1
    rw [hcut] at hm2
    omega

private theorem first_predecessor (a y v c : Nat)
    (ha : a ≤ 1) (hy : y ≤ 18) (hc : c ≤ 1)
    (hv : v = 11 ∨ v = 12)
    (h : v = (y + a) % 10 + (4 - a) + (y + c) / 10) :
    y = 7 ∨ y = 8 ∨ y = 16 ∨ y = 17 := by
  by_cases hlow : y < 9
  · have hm : (y + a) % 10 = y + a :=
      Nat.mod_eq_of_lt (by omega)
    have hq : (y + c) / 10 = 0 := by omega
    rw [hm, hq] at h
    omega
  · by_cases hy9 : y = 9
    · have hq : (y + c) / 10 ≤ 1 := by omega
      have hac : a = 0 ∨ a = 1 := by omega
      rw [hy9] at h hq
      rcases hac with rfl | rfl <;> omega
    · have hten : 10 ≤ y := by omega
      have hq : (y + c) / 10 = 1 := by omega
      have hqa : (y + a) / 10 = 1 := by omega
      have hm := Nat.mod_add_div (y + a) 10
      rw [hqa] at hm
      omega

private theorem initial_predecessor (a y v c : Nat)
    (ha : a ≤ 1) (hc : c ≤ 1)
    (hcut : (y + c) / 10 = a)
    (hv : v = 7 ∨ v = 8 ∨ v = 16 ∨ v = 17)
    (h : v = y % 10 + (y + c) % 10) :
    (a = 0 ∧ (y = 3 ∨ y = 4 ∨ y = 8)) ∨
      (a = 1 ∧ (y = 13 ∨ y = 14 ∨ y = 18)) := by
  have hac : a = 0 ∨ a = 1 := by omega
  rcases hac with rfl | rfl
  · have hm0 : y % 10 = y := Nat.mod_eq_of_lt (by omega)
    have hm1 : (y + c) % 10 = y + c := Nat.mod_eq_of_lt (by omega)
    rw [hm0, hm1] at h
    exact Or.inl ⟨rfl, by omega⟩
  · by_cases hy9 : y = 9
    · have hc1 : c = 1 := by omega
      rw [hy9, hc1] at h
      have hv9 : v = 9 := h
      omega
    · have hten : 10 ≤ y := by omega
      have hq : y / 10 = 1 := by omega
      have hm0 := Nat.mod_add_div y 10
      have hm1 := Nat.mod_add_div (y + c) 10
      rw [hq] at hm0
      rw [hcut] at hm1
      exact Or.inr ⟨rfl, by omega⟩

theorem fourth_four_future_fifth_is_nine
    (y6 y7 y8 b6 c6 c7 c8 : Nat)
    (hy6 : y6 ≤ 18) (hb6 : b6 ≤ 1)
    (hc6 : c6 ≤ 1) (hc7 : c7 ≤ 1) (hc8 : c8 ≤ 1)
    (hcut6 : (y6 + c6) / 10 = b6)
    (h7 : y7 = y6 % 10 + 4 + b6)
    (hcut7 : (y7 + c7) / 10 = 1)
    (h8 : y8 = (y7 + 1) % 10 + (y7 + c7) % 10)
    (hcut8 : (y8 + c8) / 10 = 1) :
    y6 = 9 ∧ b6 = 1 ∧ c6 = 1 := by
  have hy7 := future_upper y6 y7 b6 hb6 h7
  have h14 := future_middle y7 y8 c7 c8 hy7 hc7 hc8 hcut7 h8 hcut8
  exact future_start y6 b6 c6 hy6 hc6 (h14.symm.trans h7) hcut6

theorem fourth_four_incoming_initial_support
    (a y0 y1 y2 y3 y4 y5 y6 c0 c1 c2 c3 c4 c5 : Nat)
    (ha : a ≤ 1)
    (hc0 : c0 ≤ 1) (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1)
    (hc3 : c3 ≤ 1) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (hy1 : y1 ≤ 18) (hy3 : y3 ≤ 18) (hy4 : y4 ≤ 18)
    (hcut0 : (y0 + c0) / 10 = a)
    (h1 : y1 = y0 % 10 + (y0 + c0) % 10)
    (h2 : y2 = (y1 + a) % 10 + (4 - a) + (y1 + c1) / 10)
    (hcut2 : (y2 + c2) / 10 = 1)
    (h3 : y3 = (y2 + 1) % 10 + (y2 + c2) % 10)
    (h4 : y4 = y3 % 10 + 8 + (y3 + c3) / 10)
    (hcut4 : (y4 + c4) / 10 = 1)
    (h5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hcut5 : (y5 + c5) / 10 = 0)
    (h6 : y6 = (y5 + 1) % 10 + (y5 + c5) % 10)
    (hfinal : y6 = 9) :
    (a = 0 ∧ (y0 = 3 ∨ y0 = 4 ∨ y0 = 8)) ∨
      (a = 1 ∧ (y0 = 13 ∨ y0 = 14 ∨ y0 = 18)) := by
  have h9 : 9 = (y5 + 1) % 10 + (y5 + c5) % 10 := hfinal.symm.trans h6
  have hs5 := before_nine y5 c5 hc5 hcut5 h9
  have hs4 := before_four_or_nine y4 y5 c4 hy4 hc4 hcut4 hs5 h5
  have hs3 := growth_before_eleven_fourteen y3 y4 c3 hy3 hc3 hs4 h4
  have hu2 := first_growth_upper a y1 y2 c1 hy1 hc1 h2
  have hs2 := second_predecessor y2 y3 c2 hu2 hc2 hcut2 hs3 h3
  have hs1 := first_predecessor a y1 y2 c1 ha hy1 hc1 hs2 h2
  exact initial_predecessor a y0 y1 c0 ha hc0 hcut0 hs1 h1

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFourArithmetic.fourth_four_future_fifth_is_nine
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFourArithmetic.fourth_four_incoming_initial_support

end P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFourArithmetic
