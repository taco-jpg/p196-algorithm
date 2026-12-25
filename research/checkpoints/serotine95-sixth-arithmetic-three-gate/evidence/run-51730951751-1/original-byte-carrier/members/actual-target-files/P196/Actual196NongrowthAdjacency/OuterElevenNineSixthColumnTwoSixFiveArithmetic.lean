import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnTwoSixFiveArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! A raw uniform fifth/sixth-column obstruction for row-six fourth5.
The physical producer must supply the SAME rows, cuts, fourth trace8 at
row3, low-four carries0,1,1 at rows3,4,5, 和 high-four cuts1 at rows4,5.
There is no initial-fifth premise, saved-table premise, or trajectory claim. -/

private theorem window (n : Nat) (hlo : 10 ≤ n) (hhi : n < 20) :
    n % 10 + 10 = n := by
  have hd : n / 10 = 1 := by omega
  have hm := Nat.mod_add_div n 10
  omega

private theorem before_eighteen (x c : Nat)
    (hx : x ≤ 18) (hc : c ≤ 1)
    (hcut : (x + c) / 10 = 1)
    (h : 18 = (x + 1) % 10 + (x + c) % 10) :
    x = 18 ∧ c = 1 := by
  have hxlo : 9 ≤ x := by omega
  by_cases h9 : x = 9
  · have hc1 : c = 1 := by omega
    have hzero : (18 : Nat) = 0 := by
      simpa only [h9, hc1] using h
    omega
  · have hm1 := window (x + 1) (by omega) (by omega)
    have hmc := window (x + c) (by omega) (by omega)
    constructor <;> omega

private theorem growth_before_eighteen (y c b : Nat)
    (hy : y ≤ 18) (hc : c ≤ 1)
    (hcut : (y + c) / 10 = b)
    (h : 18 = y % 10 + (8 + b) % 10) :
    y = 9 ∧ c = 1 := by
  have hb : b ≤ 1 := by omega
  have hm8 : (8 + b) % 10 = 8 + b :=
    Nat.mod_eq_of_lt (by omega)
  by_cases hsmall : y < 10
  · have hmy : y % 10 = y := Nat.mod_eq_of_lt hsmall
    have hy9 : y = 9 := by omega
    have hc1 : c = 1 := by omega
    exact ⟨hy9, hc1⟩
  · have hmy := window y (by omega) (by omega)
    omega

private theorem remainder_cut_one (z w e : Nat)
    (he : e ≤ 1) (hmod : w = z % 10)
    (hcut : (w + e) / 10 = 1) :
    w = 9 ∧ e = 1 := by
  have hw : w < 10 := by
    rw [hmod]
    exact Nat.mod_lt z (by decide : 0 < 10)
  omega

private theorem zero_cut_impossible (e : Nat)
    (he : e ≤ 1) (hcut : e / 10 = 1) : False := by
  omega

/-- The SAME fifth/sixth equations exclude row-six fifth18 without an initial-fifth premise. -/
theorem two_six_five_equations_force_fifth_ne_eighteen
    (y3 y4 y5 y6 z3 z4 z5 b3 c3 c4 c5 e4 e5 : Nat)
    (hc3 : c3 ≤ 1) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (he4 : e4 ≤ 1) (he5 : e5 ≤ 1)
    (hy3b : y3 ≤ 18) (hy4b : y4 ≤ 18) (hy5b : y5 ≤ 18)
    (hB3 : (y3 + c3) / 10 = b3)
    (hy4 : y4 = y3 % 10 + (8 + b3) % 10)
    (hB4 : (y4 + c4) / 10 = 1)
    (hy5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hB5 : (y5 + c5) / 10 = 1)
    (hy6 : y6 = (y5 + 1) % 10 + (y5 + c5) % 10)
    (hC4 : (z4 + e4) / 10 = c4)
    (hC5 : (z5 + e5) / 10 = c5)
    (hz4 : z4 = (z3 + y3 / 10) % 10 + (y3 + c3) % 10)
    (hz5 : z5 = (z4 + (y4 + 1) / 10) % 10 + (z4 + e4) % 10) :
    y6 ≠ 18 := by
  intro hy618
  have h18last : 18 = (y5 + 1) % 10 + (y5 + c5) % 10 := by
    simpa only [hy618] using hy6
  obtain ⟨hy518, hc51⟩ :=
    before_eighteen y5 c5 hy5b hc5 hB5 h18last
  have h18previous : 18 = (y4 + 1) % 10 + (y4 + c4) % 10 := by
    simpa only [hy518] using hy5
  obtain ⟨hy418, hc41⟩ :=
    before_eighteen y4 c4 hy4b hc4 hB4 h18previous
  have h18growth : 18 = y3 % 10 + (8 + b3) % 10 := by
    simpa only [hy418] using hy4
  obtain ⟨hy39, hc31⟩ :=
    growth_before_eighteen y3 c3 b3 hy3b hc3 hB3 h18growth
  have hz4mod : z4 = z3 % 10 := by
    simpa only [hy39, hc31, Nat.add_zero] using hz4
  have hcut4 : (z4 + e4) / 10 = 1 := by
    simpa only [hc41] using hC4
  obtain ⟨hz49, he41⟩ := remainder_cut_one z3 z4 e4 he4 hz4mod hcut4
  have hz50 : z5 = 0 := by
    simpa only [hz49, hy418, he41] using hz5
  have hcut5 : e5 / 10 = 1 := by
    simpa only [hz50, hc51, Nat.zero_add] using hC5
  exact zero_cut_impossible e5 he5 hcut5

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnTwoSixFiveArithmetic.two_six_five_equations_force_fifth_ne_eighteen

end P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnTwoSixFiveArithmetic
