import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-!
A symbolic sixth-column obstruction for the SAME 010100 incoming history.
No saved-path table or finite-search coverage is a hypothesis.
The physical consumer binds every coefficient and boundary cut.
-/

private theorem mod_ten_window (n : Nat) (hn : 10 ≤ n) (hn20 : n < 20) :
    n % 10 + 10 = n := by
  have hd : n / 10 = 1 := by omega
  have hm := Nat.mod_add_div n 10
  omega

private theorem forced_fifth_profile
    (y1 y2 y3 y4 y5 y6 b1 b3 c1 c2 c3 c4 c5 : Nat)
    (hb1 : b1 ≤ 1) (hb3 : b3 ≤ 1)
    (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1)
    (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (hcut1 : (y1 + c1) / 10 = b1)
    (h2 : y2 = (y1 + 1) % 10 + (18 + b1) % 10)
    (hcut2 : (y2 + c2) / 10 = 0)
    (h3 : y3 = (y2 + 1) % 10 + (y2 + c2) % 10)
    (hcut3 : (y3 + c3) / 10 = b3)
    (h4 : y4 = (y3 + 1) % 10 + (17 + b3) % 10)
    (hcut4 : (y4 + c4) / 10 = 1)
    (h5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hcut5 : (y5 + c5) / 10 = 1)
    (h6 : y6 = (y5 + 1) % 10 + (y5 + c5) % 10)
    (h9 : y6 = 9) :
    y1 = 9 ∧ y2 = 8 ∧ y3 = 17 ∧ y4 = 16 ∧ y5 = 14 ∧
      c1 = 0 ∧ c2 = 0 ∧ c4 = 1 ∧ c5 = 0 := by
  have hm18 := mod_ten_window (18 + b1) (by omega) (by omega)
  have hm17 := mod_ten_window (17 + b3) (by omega) (by omega)
  have hy2range : 8 ≤ y2 ∧ y2 ≤ 9 := by omega
  have hy2 : y2 = 8 := by
    by_cases he : y2 = 9
    · have hc : c2 = 0 := by omega
      have hy3 : y3 = 9 := by simpa only [he, hc] using h3
      have hy4 : y4 ≤ 8 := by
        have h4' := h4
        rw [hy3] at h4'
        omega
      omega
    · omega
  have hm21 : (y2 + 1) % 10 = 9 := by
    simpa only [hy2] using (show (8 + 1) % 10 = 9 from rfl)
  have hm22 : (y2 + c2) % 10 = y2 + c2 :=
    Nat.mod_eq_of_lt (by omega)
  have hy3 : y3 = 17 + c2 := by omega
  have hb3one : b3 = 1 := by omega
  have hm31 := mod_ten_window (y3 + 1) (by omega) (by omega)
  have hy4 : y4 = 16 + c2 := by omega
  have hm41 := mod_ten_window (y4 + 1) (by omega) (by omega)
  have hm42 := mod_ten_window (y4 + c4) (by omega) (by omega)
  have hy5 : y5 = 13 + 2 * c2 + c4 := by omega
  have hm51 := mod_ten_window (y5 + 1) (by omega) (by omega)
  have hm52 := mod_ten_window (y5 + c5) (by omega) (by omega)
  have hy6 : y6 = 7 + 4 * c2 + 2 * c4 + c5 := by omega
  have hc2zero : c2 = 0 := by omega
  have hc4one : c4 = 1 := by omega
  have hc5zero : c5 = 0 := by omega
  have hb1zero : b1 = 0 := by omega
  have hy1hi : y1 ≤ 9 := by omega
  have hy1 : y1 = 9 := by
    by_cases he : y1 < 9
    · have hm : (y1 + 1) % 10 = y1 + 1 :=
        Nat.mod_eq_of_lt (by omega)
      omega
    · omega
  have hc1zero : c1 = 0 := by omega
  exact ⟨hy1, hy2, by omega, by omega, by omega,
    hc1zero, hc2zero, hc4one, hc5zero⟩

/-- Fifth value9 at row6 is inconsistent with these linked fifth/sixth
equations for fourth trace9,18,18,17,15,12,5. Every repeated cut and row
coefficient is the SAME variable. No terminal-row premise is needed. -/
theorem nine_five_sixth_equations_force_fifth_ne_nine
    (y1 y2 y3 y4 y5 y6 b1 b3 c1 c2 c3 c4 c5 : Nat)
    (z1 z2 z3 z4 z5 e1 e2 e3 e4 e5 : Nat)
    (hb1 : b1 ≤ 1) (hb3 : b3 ≤ 1)
    (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1) (hc3 : c3 ≤ 1)
    (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (he3 : e3 ≤ 1)
    (he4 : e4 ≤ 1) (he5 : e5 ≤ 1)
    (hcut1 : (y1 + c1) / 10 = b1)
    (h2 : y2 = (y1 + 1) % 10 + (18 + b1) % 10)
    (hcut2 : (y2 + c2) / 10 = 0)
    (h3 : y3 = (y2 + 1) % 10 + (y2 + c2) % 10)
    (hcut3 : (y3 + c3) / 10 = b3)
    (h4 : y4 = (y3 + 1) % 10 + (17 + b3) % 10)
    (hcut4 : (y4 + c4) / 10 = 1)
    (h5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hcut5 : (y5 + c5) / 10 = 1)
    (h6 : y6 = (y5 + 1) % 10 + (y5 + c5) % 10)
    (hzcut1 : (z1 + e1) / 10 = c1)
    (hz2 : z2 = (z1 + (y1 + 1) / 10) % 10 + (y1 + c1) % 10)
    (hzcut2 : (z2 + e2) / 10 = c2)
    (hz3 : z3 = (z2 + (y2 + 1) / 10) % 10 + (z2 + e2) % 10)
    (hzcut3 : (z3 + e3) / 10 = c3)
    (hz4 : z4 = (z3 + (y3 + 1) / 10) % 10 + (y3 + c3) % 10)
    (hzcut4 : (z4 + e4) / 10 = c4)
    (hz5 : z5 = (z4 + (y4 + 1) / 10) % 10 + (z4 + e4) % 10)
    (hzcut5 : (z5 + e5) / 10 = c5) :
    y6 ≠ 9 := by
  intro h9
  rcases forced_fifth_profile y1 y2 y3 y4 y5 y6 b1 b3 c1 c2 c3 c4 c5
      hb1 hb3 hc1 hc2 hc3 hc4 hc5
      hcut1 h2 hcut2 h3 hcut3 h4 hcut4 h5 hcut5 h6 h9 with
    ⟨hy1, hy2, hy3, hy4, hy5, hc1zero, hc2zero, hc4one, hc5zero⟩
  have hz1hi : z1 ≤ 9 := by omega
  have hz2hi : z2 ≤ 9 := by omega
  have hz2' : z2 = (z1 + 1) % 10 + 9 := by
    simpa only [hy1, hc1zero] using hz2
  have hz2nine : z2 = 9 := by omega
  have he2zero : e2 = 0 := by omega
  have hz3eighteen : z3 = 18 := by
    simpa only [hz2nine, hy2, he2zero] using hz3
  have hc3one : c3 = 1 := by omega
  have hz4seventeen : z4 = 17 := by
    simpa only [hz3eighteen, hy3, hc3one] using hz4
  have hz5' : z5 = 8 + (17 + e4) % 10 := by
    simpa only [hz4seventeen, hy4] using hz5
  have hm := mod_ten_window (17 + e4) (by omega) (by omega)
  have hz5lo : 15 ≤ z5 := by omega
  omega

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnArithmetic.nine_five_sixth_equations_force_fifth_ne_nine

end P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnArithmetic
