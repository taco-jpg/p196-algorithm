import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFiveIncomingArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-!
The two exact incoming arithmetic profiles for the fourth-five branch.
All cuts and recurrences retain their SAME-row variables. These statements
do not assume the saved fifth-tuple table or future-support membership.
Their physical transport and composition with the separately proved-source
future suffix support remain separate obligations. Native verification is pending.
-/

private theorem window (n : Nat) (hlo : 10 ≤ n) (hhi : n < 20) :
    n % 10 + 10 = n := by
  have hd : n / 10 = 1 := by omega
  have hm := Nat.mod_add_div n 10
  omega

private theorem first_growth_upper (a y v c : Nat)
    (hy : y ≤ 18) (hc : c ≤ 1)
    (h : v = (y + a) % 10 + (4 - a) + (y + c) / 10) :
    v ≤ 14 := by
  have hm := Nat.mod_lt (y + a) (by decide : 0 < 10)
  have hq : (y + c) / 10 ≤ 1 := by omega
  omega

private theorem growth_at_least_eight (y v c : Nat)
    (h : v = (y + 1) % 10 + 8 + (y + c) / 10) : 8 ≤ v := by
  omega

private theorem tail_forces_fourteen (y v c d : Nat)
    (hy : y ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1)
    (hcut : (y + c) / 10 = 1)
    (h : v = (y + 1) % 10 + (y + c) % 10)
    (hnext : (v + d) / 10 = 1) : 14 ≤ y := by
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
    omega

private theorem two_nongrowth_window (y v w c d : Nat)
    (hylo : 15 ≤ y) (hyhi : y ≤ 18) (hc : c ≤ 1) (hd : d ≤ 1)
    (hv : v = (y + 1) % 10 + (y + c) % 10)
    (hw : w = (v + 1) % 10 + (v + d) % 10) :
    w + 57 = 4 * y + 2 * c + d := by
  have hq1 : (y + 1) / 10 = 1 := by omega
  have hq2 : (y + c) / 10 = 1 := by omega
  have hm1 := Nat.mod_add_div (y + 1) 10
  have hm2 := Nat.mod_add_div (y + c) 10
  rw [hq1] at hm1
  rw [hq2] at hm2
  have hvlo : 11 ≤ v := by omega
  have hvhi : v ≤ 18 := by omega
  have hq3 : (v + 1) / 10 = 1 := by omega
  have hq4 : (v + d) / 10 = 1 := by omega
  have hm3 := Nat.mod_add_div (v + 1) 10
  have hm4 := Nat.mod_add_div (v + d) 10
  rw [hq3] at hm3
  rw [hq4] at hm4
  omega

private theorem fourteen_tail_small (v w c d : Nat)
    (hc : c ≤ 1) (hd : d ≤ 1)
    (hv : v = (14 + 1) % 10 + (14 + c) % 10)
    (hcut : (v + d) / 10 = 1)
    (hw : w = (v + 1) % 10 + (v + d) % 10) : w ≤ 2 := by
  have hm := window (14 + c) (by omega) (by omega)
  have hconst : (14 + 1) % 10 = 5 := rfl
  have hvform : v = 9 + c := by omega
  by_cases hc0 : c = 0
  · have hv9 : v = 9 := by omega
    have hd1 : d = 1 := by omega
    rw [hv9, hd1] at hw
    have hw0 : w = 0 := hw
    omega
  · have hc1 : c = 1 := by omega
    have hv10 : v = 10 := by omega
    have hm2 := window (10 + d) (by omega) (by omega)
    rw [hv10] at hw
    omega

private theorem late_tail_bounds (y v w c d : Nat)
    (hy : 15 ≤ y ∧ y ≤ 16) (hc : c ≤ 1) (hd : d ≤ 1)
    (hv : v = (y + 1) % 10 + (y + c) % 10)
    (hw : w = (v + 1) % 10 + (v + d) % 10) :
    3 ≤ w ∧ w ≤ 10 := by
  have hh := two_nongrowth_window y v w c d hy.1 (by omega) hc hd hv hw
  omega

private theorem two_six_middle_support (y v c : Nat)
    (hy : y ≤ 18) (hc : c ≤ 1) (hv : 14 ≤ v)
    (h : v = y % 10 + 8 + (y + c) / 10) :
    (6 ≤ y ∧ y ≤ 9) ∨ 15 ≤ y := by
  by_cases hlow : y < 9
  · have hm : y % 10 = y := Nat.mod_eq_of_lt (by omega)
    have hq : (y + c) / 10 = 0 := by omega
    rw [hm, hq] at h
    exact Or.inl ⟨by omega, by omega⟩
  · by_cases hy9 : y = 9
    · exact Or.inl ⟨by omega, by omega⟩
    · have hten : 10 ≤ y := by omega
      have hq : (y + c) / 10 = 1 := by omega
      have hqy : y / 10 = 1 := by omega
      have hm := Nat.mod_add_div y 10
      rw [hqy] at hm
      exact Or.inr (by omega)

private theorem two_six_second_window (y v c : Nat)
    (hy : y ≤ 14) (hc : c ≤ 1)
    (hcut : (y + c) / 10 = 1)
    (hv : (6 ≤ v ∧ v ≤ 9) ∨ 15 ≤ v)
    (h : v = (y + 1) % 10 + (y + c) % 10) :
    (12 ≤ y ∧ y ≤ 14) ∧ (6 ≤ v ∧ v ≤ 9) := by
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
    have hvwin : 6 ≤ v ∧ v ≤ 9 := by omega
    exact ⟨⟨by omega, hy⟩, hvwin⟩

private theorem first_growth_profile (a y v c : Nat)
    (ha : a ≤ 1) (hy : y ≤ 18) (hc : c ≤ 1)
    (hv : 12 ≤ v ∧ v ≤ 14)
    (h : v = (y + a) % 10 + (4 - a) + (y + c) / 10) :
    y = 8 ∨ (a = 0 ∧ y = 9) ∨ y = 17 ∨ y = 18 := by
  by_cases hlow : y < 9
  · have hm : (y + a) % 10 = y + a := Nat.mod_eq_of_lt (by omega)
    have hq : (y + c) / 10 = 0 := by omega
    rw [hm, hq] at h
    exact Or.inl (by omega)
  · by_cases hy9 : y = 9
    · have hac : a = 0 ∨ a = 1 := by omega
      rcases hac with ha0 | ha1
      · exact Or.inr (Or.inl ⟨ha0, hy9⟩)
      · have hq : (9 + c) / 10 ≤ 1 := by omega
        rw [hy9, ha1] at h
        omega
    · have hten : 10 ≤ y := by omega
      have hq : (y + c) / 10 = 1 := by omega
      have hqa : (y + a) / 10 = 1 := by omega
      have hm := Nat.mod_add_div (y + a) 10
      rw [hqa] at hm
      omega

private theorem initial_profile (a y v c : Nat)
    (ha : a ≤ 1) (hy : y ≤ 18) (hc : c ≤ 1)
    (hcut : (y + c) / 10 = a)
    (hv : v = 8 ∨ (a = 0 ∧ v = 9) ∨ v = 17 ∨ v = 18)
    (h : v = y % 10 + (y + c) % 10) :
    (a = 0 ∧ y = 4 ∧ (v = 8 ∨ v = 9)) ∨
    (a = 0 ∧ y = 8 ∧ v = 17) ∨
    (a = 0 ∧ y = 9 ∧ v = 18) ∨
    (a = 1 ∧ y = 14 ∧ v = 8) ∨
    (a = 1 ∧ y = 18 ∧ v = 17) := by
  have hac : a = 0 ∨ a = 1 := by omega
  rcases hac with rfl | rfl
  · have hm0 : y % 10 = y := Nat.mod_eq_of_lt (by omega)
    have hm1 : (y + c) % 10 = y + c := Nat.mod_eq_of_lt (by omega)
    rw [hm0, hm1] at h
    omega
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
      omega

private theorem first_small_second (a y v c : Nat)
    (ha : a ≤ 1) (hc : c ≤ 1) (hy : y = 8 ∨ y = 17)
    (h : v = (y + a) % 10 + (4 - a) + (y + c) / 10) :
    v = 12 := by
  rcases hy with h8 | h17
  · have hm : (8 + a) % 10 = 8 + a := Nat.mod_eq_of_lt (by omega)
    have hq : (8 + c) / 10 = 0 := by omega
    rw [h8, hm, hq] at h
    omega
  · have hm := window (17 + a) (by omega) (by omega)
    have hq : (17 + c) / 10 = 1 := by omega
    rw [h17, hq] at h
    omega

private theorem first_eighteen_second (a v c : Nat)
    (ha : a ≤ 1) (hc : c ≤ 1)
    (h : v = (18 + a) % 10 + (4 - a) + (18 + c) / 10) :
    v = 13 := by
  have hm := window (18 + a) (by omega) (by omega)
  have hq : (18 + c) / 10 = 1 := by omega
  rw [hq] at h
  omega

private theorem twelve_third (v c : Nat)
    (hc : c ≤ 1) (hvlo : 6 ≤ v)
    (h : v = (12 + 1) % 10 + (12 + c) % 10) :
    v = 6 := by
  have hm := window (12 + c) (by omega) (by omega)
  have hconst : (12 + 1) % 10 = 3 := rfl
  omega

private theorem thirteen_third (v c : Nat)
    (hc : c ≤ 1)
    (h : v = (13 + 1) % 10 + (13 + c) % 10) :
    7 ≤ v ∧ v ≤ 8 := by
  have hm := window (13 + c) (by omega) (by omega)
  have hconst : (13 + 1) % 10 = 4 := rfl
  omega

private theorem six_fourth (v c : Nat)
    (hc : c ≤ 1)
    (h : v = 6 % 10 + 8 + (6 + c) / 10) : v = 14 := by
  have hq : (6 + c) / 10 = 0 := by omega
  rw [hq] at h
  exact h

private theorem seven_eight_fourth (y v c : Nat)
    (hy : 7 ≤ y ∧ y ≤ 8) (hc : c ≤ 1)
    (h : v = y % 10 + 8 + (y + c) / 10) :
    15 ≤ v ∧ v ≤ 16 := by
  have hm : y % 10 = y := Nat.mod_eq_of_lt (by omega)
  have hq : (y + c) / 10 = 0 := by omega
  rw [hm, hq] at h
  omega

private theorem nine_second_eight (y v w c d : Nat)
    (hy : 8 ≤ y) (hd : d ≤ 1)
    (hcut : (y + c) / 10 = 0)
    (hv : v = (y + 1) % 10 + (y + c) % 10)
    (hw : w = (v + 1) % 10 + 7 + (v + d) / 10)
    (hwlo : 14 ≤ w) : y = 8 := by
  have hyhi : y ≤ 9 := by omega
  by_cases hy8 : y = 8
  · exact hy8
  · have hy9 : y = 9 := by omega
    have hc0 : c = 0 := by omega
    rw [hy9, hc0] at hv
    have hv9 : v = 9 := hv
    have hq : (9 + d) / 10 ≤ 1 := by omega
    rw [hv9] at hw
    omega

private theorem first_inverse_eight (y c : Nat)
    (h : 8 = (y + 1) % 10 + 8 + (y + c) / 10) :
    y = 9 ∧ c = 0 := by
  have hq : (y + c) / 10 = 0 := by omega
  have hyhi : y ≤ 9 := by omega
  have hy9 : y = 9 := by
    by_cases heq : y = 9
    · exact heq
    · have hm : (y + 1) % 10 = y + 1 :=
        Nat.mod_eq_of_lt (by omega)
      rw [hm] at h
      omega
  have hc0 : c = 0 := by omega
  exact ⟨hy9, hc0⟩

private theorem initial_nine_value (y c : Nat)
    (hc : c ≤ 1) (hcut : (y + c) / 10 = 0)
    (h : 9 = y % 10 + (y + c) % 10) : y = 4 := by
  have hm0 : y % 10 = y := Nat.mod_eq_of_lt (by omega)
  have hm1 : (y + c) % 10 = y + c := Nat.mod_eq_of_lt (by omega)
  rw [hm0, hm1] at h
  omega

private theorem nine_middle_bounds (y v c d : Nat)
    (hd : d ≤ 1)
    (hcut : (8 + c) / 10 = 0)
    (hy : y = (8 + 1) % 10 + (8 + c) % 10)
    (hv : v = (y + 1) % 10 + 7 + (y + d) / 10) :
    16 ≤ v ∧ v ≤ 17 := by
  have hc : c ≤ 1 := by omega
  have hm : (8 + c) % 10 = 8 + c := Nat.mod_eq_of_lt (by omega)
  rw [hm] at hy
  have hylo : 17 ≤ y := by omega
  have hyhi : y ≤ 18 := by omega
  have hq1 : (y + 1) / 10 = 1 := by omega
  have hq2 : (y + d) / 10 = 1 := by omega
  have hm2 := Nat.mod_add_div (y + 1) 10
  rw [hq1] at hm2
  omega

private theorem nine_late_bounds (y v w c d : Nat)
    (hy : 16 ≤ y ∧ y ≤ 17) (hc : c ≤ 1) (hd : d ≤ 1)
    (hv : v = (y + 1) % 10 + (y + c) % 10)
    (hw : w = (v + 1) % 10 + (v + d) % 10) :
    7 ≤ w ∧ w ≤ 14 := by
  have hh := two_nongrowth_window y v w c d (by omega) (by omega) hc hd hv hw
  omega

theorem fourth_five_two_six_incoming_profile
    (a y0 y1 y2 y3 y4 y5 y6 c0 c1 c2 c3 c4 c5 : Nat)
    (ha : a ≤ 1)
    (hc0 : c0 ≤ 1) (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1)
    (hc3 : c3 ≤ 1) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (hy0 : y0 ≤ 18) (hy1 : y1 ≤ 18) (hy3 : y3 ≤ 18) (hy4 : y4 ≤ 18)
    (hcut0 : (y0 + c0) / 10 = a)
    (h1 : y1 = y0 % 10 + (y0 + c0) % 10)
    (h2 : y2 = (y1 + a) % 10 + (4 - a) + (y1 + c1) / 10)
    (hcut2 : (y2 + c2) / 10 = 1)
    (h3 : y3 = (y2 + 1) % 10 + (y2 + c2) % 10)
    (h4 : y4 = y3 % 10 + 8 + (y3 + c3) / 10)
    (hcut4 : (y4 + c4) / 10 = 1)
    (h5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hcut5 : (y5 + c5) / 10 = 1)
    (h6 : y6 = (y5 + 1) % 10 + (y5 + c5) % 10) :
    (a = 0 ∧
      (y0 = 4 ∨ (y0 = 8 ∧ y6 ≤ 2) ∨ (y0 = 9 ∧ 3 ≤ y6 ∧ y6 ≤ 10))) ∨
    (a = 1 ∧ (y0 = 14 ∨ y0 = 18) ∧ y6 ≤ 2) := by
  have hlo4 := tail_forces_fourteen y4 y5 c4 c5 hy4 hc4 hc5 hcut4 h5 hcut5
  have hs3 := two_six_middle_support y3 y4 c3 hy3 hc3 hlo4 h4
  have hu2 := first_growth_upper a y1 y2 c1 hy1 hc1 h2
  have hwin := two_six_second_window y2 y3 c2 hu2 hc2 hcut2 hs3 h3
  have hfirst := first_growth_profile a y1 y2 c1 ha hy1 hc1 hwin.1 h2
  have hinit := initial_profile a y0 y1 c0 ha hy0 hc0 hcut0 hfirst h1
  have hsmall (hv : y1 = 8 ∨ y1 = 17) : y6 ≤ 2 := by
    have hd2 := first_small_second a y1 y2 c1 ha hc1 hv h2
    have h3small : y3 = (12 + 1) % 10 + (12 + c2) % 10 := by
      simpa only [hd2] using h3
    have hd3 := twelve_third y3 c2 hc2 hwin.2.1 h3small
    have h4small : y4 = 6 % 10 + 8 + (6 + c3) / 10 := by
      simpa only [hd3] using h4
    have hd4 := six_fourth y4 c3 hc3 h4small
    have h5small : y5 = (14 + 1) % 10 + (14 + c4) % 10 := by
      simpa only [hd4] using h5
    exact fourteen_tail_small y5 y6 c4 c5 hc4 hc5 h5small hcut5 h6
  have hlarge (hv : y1 = 18) : 3 ≤ y6 ∧ y6 ≤ 10 := by
    have h2large : y2 = (18 + a) % 10 + (4 - a) + (18 + c1) / 10 := by
      simpa only [hv] using h2
    have hd2 := first_eighteen_second a y2 c1 ha hc1 h2large
    have h3large : y3 = (13 + 1) % 10 + (13 + c2) % 10 := by
      simpa only [hd2] using h3
    have hd3 := thirteen_third y3 c2 hc2 h3large
    have hd4 := seven_eight_fourth y3 y4 c3 hd3 hc3 h4
    exact late_tail_bounds y4 y5 y6 c4 c5 hd4 hc4 hc5 h5 h6
  rcases hinit with h4case | h8case | h9case | h14case | h18case
  · exact Or.inl ⟨h4case.1, Or.inl h4case.2.1⟩
  · exact Or.inl ⟨h8case.1, Or.inr (Or.inl
      ⟨h8case.2.1, hsmall (Or.inr h8case.2.2)⟩)⟩
  · exact Or.inl ⟨h9case.1, Or.inr (Or.inr
      ⟨h9case.2.1, hlarge h9case.2.2⟩)⟩
  · exact Or.inr ⟨h14case.1, Or.inl h14case.2.1,
      hsmall (Or.inl h14case.2.2)⟩
  · exact Or.inr ⟨h18case.1, Or.inr h18case.2.1,
      hsmall (Or.inr h18case.2.2)⟩

theorem fourth_five_nine_incoming_profile
    (y0 y1 y2 y3 y4 y5 y6 c0 c1 c2 c3 c4 c5 : Nat)
    (hc0 : c0 ≤ 1) (hc3 : c3 ≤ 1) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (hy4 : y4 ≤ 18)
    (hcut0 : (y0 + c0) / 10 = 0)
    (h1 : y1 = y0 % 10 + (y0 + c0) % 10)
    (h2 : y2 = (y1 + 1) % 10 + 8 + (y1 + c1) / 10)
    (hcut2 : (y2 + c2) / 10 = 0)
    (h3 : y3 = (y2 + 1) % 10 + (y2 + c2) % 10)
    (h4 : y4 = (y3 + 1) % 10 + 7 + (y3 + c3) / 10)
    (hcut4 : (y4 + c4) / 10 = 1)
    (h5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hcut5 : (y5 + c5) / 10 = 1)
    (h6 : y6 = (y5 + 1) % 10 + (y5 + c5) % 10) :
    y0 = 4 ∧ 7 ≤ y6 ∧ y6 ≤ 14 := by
  have hlo4 := tail_forces_fourteen y4 y5 c4 c5 hy4 hc4 hc5 hcut4 h5 hcut5
  have hlo2 := growth_at_least_eight y1 y2 c1 h2
  have hy2eight := nine_second_eight y2 y3 y4 c2 c3 hlo2 hc3 hcut2 h3 h4 hlo4
  have hfirst := first_inverse_eight y1 c1 (hy2eight.symm.trans h2)
  have hs0 := initial_nine_value y0 c0 hc0 hcut0 (hfirst.1.symm.trans h1)
  have hcut2eight : (8 + c2) / 10 = 0 := by
    simpa only [hy2eight] using hcut2
  have h3eight : y3 = (8 + 1) % 10 + (8 + c2) % 10 := by
    simpa only [hy2eight] using h3
  have hm := nine_middle_bounds y3 y4 c2 c3 hc3 hcut2eight h3eight h4
  have ht := nine_late_bounds y4 y5 y6 c4 c5 hm hc4 hc5 h5 h6
  exact ⟨hs0, ht⟩

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFiveIncomingArithmetic.fourth_five_two_six_incoming_profile
#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFiveIncomingArithmetic.fourth_five_nine_incoming_profile

end P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFiveIncomingArithmetic
