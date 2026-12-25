import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineFourSixArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-! Coupled fifth/sixth-column obstruction for initial fourth9, initial fifth4,
row6 fourth6. No row6 fifth hypothesis or future sixth equation is required.
Physical realization of every shared recurrence remains a separate theorem. -/

private theorem bit_cases (c : Nat) (hc : c ≤ 1) : c = 0 ∨ c = 1 := by
  omega

private theorem window (n : Nat) (hlo : 10 ≤ n) (hhi : n < 20) :
    n % 10 + 10 = n := by
  have hd : n / 10 = 1 := by omega
  have hm := Nat.mod_add_div n 10
  omega

private theorem fourth_lower (y3 y4 b3 : Nat) (hb3 : b3 ≤ 1)
    (h4 : y4 = (y3 + 1) % 10 + (18 + b3) % 10) :
    8 ≤ y4 := by
  have hm := window (18 + b3) (by omega) (by omega)
  omega

private theorem two_zero_cuts (y4 y5 c4 c5 : Nat)
    (_hc4 : c4 ≤ 1) (_hc5 : c5 ≤ 1) (hlo : 8 ≤ y4)
    (hcut4 : (y4 + c4) / 10 = 0)
    (h5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hcut5 : (y5 + c5) / 10 = 0) : y4 = 9 := by
  have hhi : y4 + c4 < 10 := by omega
  by_cases h8 : y4 = 8
  · have hm : (y4 + c4) % 10 = y4 + c4 := Nat.mod_eq_of_lt hhi
    have hm1 : (y4 + 1) % 10 = 9 := by simp only [h8]
    omega
  · omega

private theorem third_support (y3 b3 : Nat)
    (hb3 : b3 ≤ 1) (hy3 : y3 ≤ 18)
    (h4 : 9 = (y3 + 1) % 10 + (18 + b3) % 10) :
    y3 = 0 ∨ y3 = 9 ∨ y3 = 10 := by
  have hm18 := window (18 + b3) (by omega) (by omega)
  by_cases hsmall : y3 ≤ 8
  · have hm : (y3 + 1) % 10 = y3 + 1 :=
      Nat.mod_eq_of_lt (by omega)
    omega
  · have hm := window (y3 + 1) (by omega) (by omega)
    omega

private theorem eight_fifth_impossible (y2 y3 b1 c1 c2 : Nat)
    (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1)
    (hcut1 : (8 + c1) / 10 = b1)
    (h2 : y2 = (8 + 1) % 10 + (18 + b1) % 10)
    (h3 : y3 = (y2 + 1) % 10 + (y2 + c2) % 10)
    (hs : y3 = 0 ∨ y3 = 9 ∨ y3 = 10) : False := by
  have hb1 : b1 = 0 := by omega
  have hy2 : y2 = 17 := by simpa only [hb1] using h2
  have hm := window (17 + c2) (by omega) (by omega)
  have h3' : y3 = 8 + (17 + c2) % 10 := by
    simpa only [hy2] using h3
  omega

private theorem nine_fifth_forcing (y2 b1 c1 c2 : Nat)
    (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1)
    (hcut1 : (9 + c1) / 10 = b1)
    (h2 : y2 = (9 + 1) % 10 + (18 + b1) % 10)
    (hcut2 : (y2 + c2) / 10 = 1) :
    c1 = 1 ∧ c2 = 1 := by
  have hb1 : b1 ≤ 1 := by omega
  have hm := window (18 + b1) (by omega) (by omega)
  have h2' : y2 = (18 + b1) % 10 := by
    simpa only [show ((9 : Nat) + 1) % 10 = 0 from rfl, Nat.zero_add] using h2
  have hy2 : y2 = 8 + b1 := by omega
  omega

private theorem first_sixth_bound (z0 z1 e0 : Nat)
    (hz0 : z0 ≤ 18) (he0 : e0 ≤ 1)
    (hcut0 : (z0 + e0) / 10 = 1)
    (hz1 : z1 = z0 % 10 + (z0 + e0) % 10) :
    z1 ≤ 17 := by
  have hlo : 9 ≤ z0 := by omega
  by_cases h9 : z0 = 9
  · have he : e0 = 1 := by omega
    have hz : z1 = 9 := by simpa only [h9, he] using hz1
    omega
  · have hm0 := window z0 (by omega) (by omega)
    have hm1 := window (z0 + e0) (by omega) (by omega)
    omega

private theorem second_sixth_impossible (z1 z2 e1 e2 : Nat)
    (he1 : e1 ≤ 1) (he2 : e2 ≤ 1) (hz1hi : z1 ≤ 17)
    (hcut1 : (z1 + e1) / 10 = 1)
    (hz2 : z2 = (z1 + 1) % 10)
    (hcut2 : (z2 + e2) / 10 = 1) : False := by
  have hz2hi : (z1 + 1) % 10 < 10 := Nat.mod_lt _ (by omega)
  have hz2nine : z2 = 9 := by omega
  have hz1lo : 9 ≤ z1 := by omega
  by_cases h9 : z1 = 9
  · have hz2zero : z2 = 0 := by simpa only [h9] using hz2
    omega
  · have hm := window (z1 + 1) (by omega) (by omega)
    omega

theorem nine_four_six_equations_impossible
    (y1 y2 y3 y4 y5 z0 z1 z2 b1 c0 c1 c2 b3 c4 c5 e0 e1 e2 : Nat)
    (_hb1 : b1 ≤ 1) (hc0 : c0 ≤ 1) (hc1 : c1 ≤ 1)
    (hc2 : c2 ≤ 1) (hb3 : b3 ≤ 1) (hc4 : c4 ≤ 1)
    (hc5 : c5 ≤ 1) (he0 : e0 ≤ 1) (he1 : e1 ≤ 1) (he2 : e2 ≤ 1)
    (hy3 : y3 ≤ 18) (hz0 : z0 ≤ 18)
    (h1 : y1 = 8 + c0)
    (hcut1 : (y1 + c1) / 10 = b1)
    (h2 : y2 = (y1 + 1) % 10 + (18 + b1) % 10)
    (hcut2 : (y2 + c2) / 10 = 1)
    (h3 : y3 = (y2 + 1) % 10 + (y2 + c2) % 10)
    (h4 : y4 = (y3 + 1) % 10 + (18 + b3) % 10)
    (hcut4 : (y4 + c4) / 10 = 0)
    (h5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hcut5 : (y5 + c5) / 10 = 0)
    (hzcut0 : (z0 + e0) / 10 = c0)
    (hz1 : z1 = z0 % 10 + (z0 + e0) % 10)
    (hzcut1 : (z1 + e1) / 10 = c1)
    (hz2 : z2 = (z1 + (y1 + 1) / 10) % 10 + (y1 + c1) % 10)
    (hzcut2 : (z2 + e2) / 10 = c2) :
    False := by
  have hy4 := two_zero_cuts y4 y5 c4 c5 hc4 hc5
    (fourth_lower y3 y4 b3 hb3 h4) hcut4 h5 hcut5
  have hs3 := third_support y3 b3 hb3 hy3 (by simpa only [hy4] using h4)
  rcases bit_cases c0 hc0 with hzero | hone
  · have hy1 : y1 = 8 := by simpa only [hzero] using h1
    exact eight_fifth_impossible y2 y3 b1 c1 c2 hc1 hc2
      (by simpa only [hy1] using hcut1)
      (by simpa only [hy1] using h2) h3 hs3
  · have hy1 : y1 = 9 := by simpa only [hone] using h1
    rcases nine_fifth_forcing y2 b1 c1 c2 hc1 hc2
        (by simpa only [hy1] using hcut1)
        (by simpa only [hy1] using h2) hcut2 with ⟨hc1one, hc2one⟩
    have hz1hi := first_sixth_bound z0 z1 e0 hz0 he0
      (by simpa only [hone] using hzcut0) hz1
    exact second_sixth_impossible z1 z2 e1 e2 he1 he2 hz1hi
      (by simpa only [hc1one] using hzcut1)
      (by simpa only [hy1, hc1one] using hz2)
      (by simpa only [hc2one] using hzcut2)

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineFourSixArithmetic.nine_four_six_equations_impossible

end P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineFourSixArithmetic
