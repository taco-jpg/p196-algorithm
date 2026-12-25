import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnTwoSixFiveSmallArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Shared fifth/sixth transitions exclude fifth4 and fifth5 in the
physical fourth2/6-to5 branch. No initial-fifth premise is assumed.
A separate physical producer must supply these exact same-row equations.
This excluded checkpoint has complete source; native verification is pending. -/

private theorem before_four (y c : Nat)
    (hc : c ≤ 1) (hcut : (y + c) / 10 = 1)
    (h : 4 = (y + 1) % 10 + (y + c) % 10) :
    y = 11 ∧ c = 1 := by
  omega

private theorem before_five (y c : Nat)
    (hc : c ≤ 1) (hcut : (y + c) / 10 = 1)
    (h : 5 = (y + 1) % 10 + (y + c) % 10) :
    y = 12 ∧ c = 0 := by
  omega

private theorem before_eleven (y c : Nat)
    (hc : c ≤ 1) (hcut : (y + c) / 10 = 1)
    (h : 11 = (y + 1) % 10 + (y + c) % 10) :
    y = 15 ∧ c = 0 := by
  omega

private theorem before_twelve (y c : Nat)
    (hc : c ≤ 1) (hcut : (y + c) / 10 = 1)
    (h : 12 = (y + 1) % 10 + (y + c) % 10) :
    y = 15 ∧ c = 1 := by
  omega

private theorem terminal_profile (y4 y5 y6 c4 c5 : Nat)
    (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (hB4 : (y4 + c4) / 10 = 1)
    (hB5 : (y5 + c5) / 10 = 1)
    (hy5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hy6 : y6 = (y5 + 1) % 10 + (y5 + c5) % 10)
    (hv : y6 = 4 ∨ y6 = 5) :
    y4 = 15 ∧ ((c4 = 0 ∧ c5 = 1) ∨ (c4 = 1 ∧ c5 = 0)) := by
  rcases hv with hv | hv
  · have h4 := hy6
    rw [hv] at h4
    obtain ⟨hy511, hc51⟩ := before_four y5 c5 hc5 hB5 h4
    have h11 := hy5
    rw [hy511] at h11
    obtain ⟨hy415, hc40⟩ := before_eleven y4 c4 hc4 hB4 h11
    exact ⟨hy415, Or.inl ⟨hc40, hc51⟩⟩
  · have h5 := hy6
    rw [hv] at h5
    obtain ⟨hy512, hc50⟩ := before_five y5 c5 hc5 hB5 h5
    have h12 := hy5
    rw [hy512] at h12
    obtain ⟨hy415, hc41⟩ := before_twelve y4 c4 hc4 hB4 h12
    exact ⟨hy415, Or.inr ⟨hc41, hc50⟩⟩

private theorem growing_predecessor (y c : Nat)
    (hy : y ≤ 18) (hc : c ≤ 1)
    (h : 15 = y % 10 + 8 + (y + c) / 10) :
    y = 7 ∨ y = 16 := by
  by_cases hlow : y < 10
  · have hm : y % 10 = y := Nat.mod_eq_of_lt hlow
    have hqbound : (y + c) / 10 ≤ 1 := by omega
    rw [hm] at h
    have hyseven : y ≤ 7 := by omega
    have hqzero : (y + c) / 10 = 0 := by omega
    exact Or.inl (by omega)
  · have hten : 10 ≤ y := by omega
    have hq : (y + c) / 10 = 1 := by omega
    have hqy : y / 10 = 1 := by omega
    have hm := Nat.mod_add_div y 10
    exact Or.inr (by omega)

private theorem second_fifth_upper (a y c : Nat)
    (hy : y ≤ 18) (hc : c ≤ 1) :
    (y + a) % 10 + (4 - a) + (y + c) / 10 ≤ 14 := by
  have hm := Nat.mod_lt (y + a) (by decide : 0 < 10)
  have hd : (y + c) / 10 ≤ 1 := by omega
  omega

private theorem second_fifth_profile (y v c : Nat)
    (hy : y ≤ 14) (hc : c ≤ 1)
    (hcut : (y + c) / 10 = 1)
    (hv : v = 7 ∨ v = 16)
    (h : v = (y + 1) % 10 + (y + c) % 10) :
    y = 13 ∧ v = 7 ∧ c = 0 := by
  rcases hv with hv | hv
  · constructor
    · omega
    · constructor <;> omega
  · omega

private theorem first_fifth_profile (a y c : Nat)
    (ha : a ≤ 1) (hy : y ≤ 18) (hc : c ≤ 1)
    (h : 13 = (y + a) % 10 + (4 - a) + (y + c) / 10) :
    (a = 0 ∧ y = 9 ∧ c = 0) ∨ y = 18 := by
  have hac : a = 0 ∨ a = 1 := by omega
  rcases hac with rfl | rfl
  · have h0 : 13 = y % 10 + 4 + (y + c) / 10 := h
    by_cases hlow : y < 10
    · have hm : y % 10 = y := Nat.mod_eq_of_lt hlow
      rw [hm] at h0
      have hqbound : (y + c) / 10 ≤ 1 := by omega
      have hqzero : (y + c) / 10 = 0 := by
        apply Decidable.byContradiction
        intro hn
        have hqone : (y + c) / 10 = 1 := by omega
        have hylower : 9 ≤ y := by omega
        omega
      have hynine : y = 9 := by omega
      have hczero : c = 0 := by omega
      exact Or.inl ⟨rfl, hynine, hczero⟩
    · have hten : 10 ≤ y := by omega
      have hq : (y + c) / 10 = 1 := by omega
      have hqy : y / 10 = 1 := by omega
      have hm := Nat.mod_add_div y 10
      exact Or.inr (by omega)
  · have h1 : 13 = (y + 1) % 10 + 3 + (y + c) / 10 := h
    by_cases hlow : y < 9
    · have hm : (y + 1) % 10 = y + 1 := Nat.mod_eq_of_lt (by omega)
      have hqzero : (y + c) / 10 = 0 := by omega
      rw [hm, hqzero] at h1
      omega
    · by_cases hnine : y = 9
      · have hqbound : (y + c) / 10 ≤ 1 := by omega
        rw [hnine] at h1
        omega
      · have hten : 10 ≤ y := by omega
        have hq : (y + c) / 10 = 1 := by omega
        have hqy : (y + 1) / 10 = 1 := by omega
        have hm := Nat.mod_add_div (y + 1) 10
        exact Or.inr (by omega)

private theorem second_sixth_lower (a y c z w : Nat)
    (hc : c ≤ 1)
    (hp : (a = 0 ∧ y = 9 ∧ c = 0) ∨ y = 18)
    (h : w = (z + (y + a) / 10) % 10 + (y + c) % 10) :
    8 ≤ w := by
  rcases hp with ⟨ha, hy, hc0⟩ | hy
  · subst a
    subst y
    subst c
    omega
  · subst y
    have hm : (18 + c) % 10 = 8 + c := by omega
    rw [hm] at h
    omega

private theorem third_sixth_support (z w e : Nat)
    (_he : e ≤ 1) (hz : 8 ≤ z)
    (hcut : (z + e) / 10 = 0)
    (h : w = (z + 1) % 10 + (z + e) % 10) :
    w = 9 ∨ w = 17 ∨ w = 18 := by
  omega

private theorem fourth_sixth_support (z w c e : Nat)
    (he : e ≤ 1)
    (hz : z = 9 ∨ z = 17 ∨ z = 18)
    (hcut : (z + e) / 10 = c)
    (h : w = z % 10 + (7 + c) % 10) :
    15 ≤ w ∧ w ≤ 17 := by
  rcases hz with rfl | rfl | rfl <;> constructor <;> omega

private theorem fourth_cut_one (z e c : Nat)
    (hzlo : 15 ≤ z) (hzhi : z ≤ 17) (he : e ≤ 1)
    (hcut : (z + e) / 10 = c) :
    c = 1 := by
  omega

private theorem fifth_sixth_lower (z w e : Nat)
    (hzlo : 15 ≤ z) (hzhi : z ≤ 17) (he : e ≤ 1)
    (h : w = (z + 1) % 10 + (z + e) % 10) :
    10 ≤ w := by
  omega

private theorem large_zero_cut_impossible (z e : Nat)
    (hz : 10 ≤ z) (hcut : (z + e) / 10 = 0) : False := by
  omega

/-- Actual shared sixth cuts exclude both small fifth-coordinate alternatives. -/
theorem two_six_five_equations_force_fifth_ne_four_five
    (a y1 y2 y3 y4 y5 y6 z1 z2 z3 z4 z5 c1 c2 c3 c4 c5 e2 e3 e4 e5 : Nat)
    (ha : a ≤ 1)
    (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1)
    (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (he2 : e2 ≤ 1) (he3 : e3 ≤ 1) (he4 : e4 ≤ 1)
    (hy1b : y1 ≤ 18) (hy3b : y3 ≤ 18)
    (hy2 : y2 = (y1 + a) % 10 + (4 - a) + (y1 + c1) / 10)
    (hB2 : (y2 + c2) / 10 = 1)
    (hy3 : y3 = (y2 + 1) % 10 + (y2 + c2) % 10)
    (hy4 : y4 = y3 % 10 + 8 + (y3 + c3) / 10)
    (hB4 : (y4 + c4) / 10 = 1)
    (hy5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hB5 : (y5 + c5) / 10 = 1)
    (hy6 : y6 = (y5 + 1) % 10 + (y5 + c5) % 10)
    (hC2 : (z2 + e2) / 10 = c2)
    (hC3 : (z3 + e3) / 10 = c3)
    (hC4 : (z4 + e4) / 10 = c4)
    (hC5 : (z5 + e5) / 10 = c5)
    (hz2 : z2 = (z1 + (y1 + a) / 10) % 10 + (y1 + c1) % 10)
    (hz3 : z3 = (z2 + (y2 + 1) / 10) % 10 + (z2 + e2) % 10)
    (hz4 : z4 = (z3 + y3 / 10) % 10 + (y3 + c3) % 10)
    (hz5 : z5 = (z4 + (y4 + 1) / 10) % 10 + (z4 + e4) % 10) :
    y6 ≠ 4 ∧ y6 ≠ 5 := by
  have impossible : y6 = 4 ∨ y6 = 5 → False := by
    intro hv
    obtain ⟨hy415, hcuts⟩ :=
      terminal_profile y4 y5 y6 c4 c5 hc4 hc5 hB4 hB5 hy5 hy6 hv
    have h15 := hy4
    rw [hy415] at h15
    have hy3cases := growing_predecessor y3 c3 hy3b hc3 h15
    have hy2upper : y2 ≤ 14 := by
      calc
        y2 = (y1 + a) % 10 + (4 - a) + (y1 + c1) / 10 := hy2
        _ ≤ 14 := second_fifth_upper a y1 c1 hy1b hc1
    obtain ⟨hy213, hy37, hc20⟩ :=
      second_fifth_profile y2 y3 c2 hy2upper hc2 hB2 hy3cases hy3
    have h13 := hy2
    rw [hy213] at h13
    have first := first_fifth_profile a y1 c1 ha hy1b hc1 h13
    have hz2lower := second_sixth_lower a y1 c1 z1 z2 hc1 first hz2
    have hcut2 : (z2 + e2) / 10 = 0 := hC2.trans hc20
    have hz3eq : z3 = (z2 + 1) % 10 + (z2 + e2) % 10 := by
      have h := hz3
      rw [hy213] at h
      exact h
    have hz3cases := third_sixth_support z2 z3 e2 he2 hz2lower hcut2 hz3eq
    have hz4eq : z4 = z3 % 10 + (7 + c3) % 10 := by
      have h := hz4
      rw [hy37] at h
      exact h
    obtain ⟨hz4lower, hz4upper⟩ :=
      fourth_sixth_support z3 z4 c3 e3 he3 hz3cases hC3 hz4eq
    have hc41 := fourth_cut_one z4 e4 c4 hz4lower hz4upper he4 hC4
    have hc50 : c5 = 0 := by
      rcases hcuts with hcut | hcut
      · exact False.elim (Nat.zero_ne_one (hcut.1.symm.trans hc41))
      · exact hcut.2
    have hz5eq : z5 = (z4 + 1) % 10 + (z4 + e4) % 10 := by
      have h := hz5
      rw [hy415] at h
      exact h
    have hz5lower := fifth_sixth_lower z4 z5 e4 hz4lower hz4upper he4 hz5eq
    have hcut5 : (z5 + e5) / 10 = 0 := hC5.trans hc50
    exact large_zero_cut_impossible z5 e5 hz5lower hcut5
  exact ⟨fun h => impossible (Or.inl h), fun h => impossible (Or.inr h)⟩

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnTwoSixFiveSmallArithmetic.two_six_five_equations_force_fifth_ne_four_five

end P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnTwoSixFiveSmallArithmetic
