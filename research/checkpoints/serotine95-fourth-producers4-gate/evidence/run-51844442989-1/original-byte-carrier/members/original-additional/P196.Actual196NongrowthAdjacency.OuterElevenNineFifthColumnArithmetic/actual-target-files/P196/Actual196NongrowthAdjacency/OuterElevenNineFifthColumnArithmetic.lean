import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-!
Pure arithmetic for the two fifth-column obstructions.
All equations and binary-cut assumptions are explicit. No saved-path table,
enumeration, physical realization, or original196 membership is assumed.
Actual physical rows and carries are bound by a separate consumer.
-/

private theorem mod_ten_window (n : Nat) (hn : 10 ≤ n) (hn20 : n < 20) :
    n % 10 + 10 = n := by
  have hd : n / 10 = 1 := by omega
  have hm := Nat.mod_add_div n 10
  omega

/-- The original six fourth-coordinate recurrences at initial fourth9 determine the entire trace symbolically. No saved-path membership premise occurs. -/
theorem initial_nine_fourth_trace
    (d1 d2 d3 d4 d5 d6 b0 b1 b2 b3 b4 b5 : Nat)
    (hb1 : b1 ≤ 1) (hb2 : b2 ≤ 1) (hb3 : b3 ≤ 1)
    (hb4 : b4 ≤ 1) (hb5 : b5 ≤ 1)
    (hcut0 : 9 + b0 < 10)
    (h1 : d1 = 18 + b0)
    (h2 : d2 = (d1 + 1) % 10 + 8 + (d1 + b1) / 10)
    (h3 : d3 = (d2 + 1) % 10 + (d2 + b2) % 10)
    (h4 : d4 = (d3 + 1) % 10 + 6 + (d3 + b3) / 10)
    (h5 : d5 = (d4 + 1) % 10 + (d4 + b4) % 10)
    (h6 : d6 = d5 % 10 + (d5 + b5) % 10) :
    b0 = 0 ∧ d1 = 18 ∧ d2 = 18 ∧ d3 = 17 + b2 ∧
      d4 = 15 + b2 ∧ d5 = 11 + 2 * b2 + b4 ∧
      d6 = 2 + 4 * b2 + 2 * b4 + b5 := by
  have hb0 : b0 = 0 := by omega
  have hd1 : d1 = 18 := by omega
  have hm11 := mod_ten_window (d1 + 1) (by omega) (by omega)
  have hdiv1 : (d1 + b1) / 10 = 1 := by omega
  have hd2 : d2 = 18 := by omega
  have hm21 := mod_ten_window (d2 + 1) (by omega) (by omega)
  have hm22 := mod_ten_window (d2 + b2) (by omega) (by omega)
  have hd3 : d3 = 17 + b2 := by omega
  have hm31 := mod_ten_window (d3 + 1) (by omega) (by omega)
  have hdiv3 : (d3 + b3) / 10 = 1 := by omega
  have hd4 : d4 = 15 + b2 := by omega
  have hm41 := mod_ten_window (d4 + 1) (by omega) (by omega)
  have hm42 := mod_ten_window (d4 + b4) (by omega) (by omega)
  have hd5 : d5 = 11 + 2 * b2 + b4 := by omega
  have hm50 := mod_ten_window d5 (by omega) (by omega)
  have hm51 := mod_ten_window (d5 + b5) (by omega) (by omega)
  have hd6 : d6 = 2 + 4 * b2 + 2 * b4 + b5 := by omega
  exact ⟨hb0, hd1, hd2, hd3, hd4, hd5, hd6⟩

/-- The fifth equations forced by fourth trace9,18,18,17,15,12,4 are inconsistent. Old cuts2,4,5 are0,1,0. No terminal-row hypothesis is needed. -/
theorem nine_four_fifth_equations_impossible
    (y1 y2 y3 y4 y5 b1 b3 c2 c4 c5 : Nat)
    (hb1 : b1 ≤ 1) (hb3 : b3 ≤ 1)
    (hc2 : c2 ≤ 1) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (h2 : y2 = (y1 + 1) % 10 + (18 + b1) % 10)
    (hcut2 : (y2 + c2) / 10 = 0)
    (h3 : y3 = (y2 + 1) % 10 + (y2 + c2) % 10)
    (h4 : y4 = (y3 + 1) % 10 + (17 + b3) % 10)
    (hcut4 : (y4 + c4) / 10 = 1)
    (h5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hcut5 : (y5 + c5) / 10 = 0) :
    False := by
  have h18 := mod_ten_window (18 + b1) (by omega) (by omega)
  have h17 := mod_ten_window (17 + b3) (by omega) (by omega)
  have hy2 : y2 = 8 ∨ y2 = 9 := by omega
  have hy3 : y3 = 9 ∨ y3 = 17 ∨ y3 = 18 := by
    rcases hy2 with rfl | rfl
    · have hm : (8 + c2) % 10 = 8 + c2 :=
        Nat.mod_eq_of_lt (by omega)
      omega
    · have hc : c2 = 0 := by omega
      subst c2
      change y3 = 9 at h3
      exact Or.inl h3
  have hy4 : 15 ≤ y4 ∧ y4 ≤ 17 := by
    rcases hy3 with rfl | rfl | rfl <;> omega
  have hm1 := mod_ten_window (y4 + 1) (by omega) (by omega)
  have hm2 := mod_ten_window (y4 + c4) (by omega) (by omega)
  have hy5 : 11 ≤ y5 := by omega
  have hc : c5 = 0 ∨ c5 = 1 := by omega
  rcases hc with rfl | rfl <;> omega

/-- Fourth trace9,18,18,18,16,13,7 forces this necessary support for the SAME row-six fifth via the last three incoming edges. -/
theorem nine_seven_past_fifth_support
    (y3 y4 y5 y6 b3 c4 c5 : Nat)
    (hb3 : b3 ≤ 1) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (h4 : y4 = (y3 + 1) % 10 + (18 + b3) % 10)
    (hcut4 : (y4 + c4) / 10 = 0)
    (h5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hcut5 : (y5 + c5) / 10 = 1)
    (h6 : y6 = (y5 + 1) % 10 + (y5 + c5) % 10) :
    y6 = 0 ∨ y6 = 15 ∨ y6 = 16 ∨ y6 = 17 ∨ y6 = 18 := by
  have h18 := mod_ten_window (18 + b3) (by omega) (by omega)
  have hy4 : y4 = 8 ∨ y4 = 9 := by omega
  have hy5 : y5 = 9 ∨ y5 = 17 ∨ y5 = 18 := by
    rcases hy4 with rfl | rfl
    · have hm : (8 + c4) % 10 = 8 + c4 :=
        Nat.mod_eq_of_lt (by omega)
      omega
    · have hc : c4 = 0 := by omega
      subst c4
      change y5 = 9 at h5
      exact Or.inl h5
  rcases hy5 with rfl | rfl | rfl
  · have hc : c5 = 1 := by omega
    subst c5
    change y6 = 0 at h6
    exact Or.inl h6
  · have hm := mod_ten_window (17 + c5) (by omega) (by omega)
    omega
  · have hm := mod_ten_window (18 + c5) (by omega) (by omega)
    omega

/-- Fourth continuation7,17,14 with a small terminal row forces the SAME row-six fifth2 or11 via three outgoing edges. -/
theorem nine_seven_future_fifth_support
    (y6 y7 y8 y9 b6 c6 c7 c8 : Nat)
    (hb6 : b6 ≤ 1) (hc6 : c6 ≤ 1)
    (hc7 : c7 ≤ 1) (hc8 : c8 ≤ 1)
    (hcut6 : (y6 + c6) / 10 = b6)
    (h7 : y7 = y6 % 10 + (7 + b6) % 10)
    (hcut7 : (y7 + c7) / 10 = 0)
    (h8 : y8 = (y7 + 1) % 10 + (y7 + c7) % 10)
    (h9 : y9 = (y8 + 1) % 10 + (y8 + c8) % 10)
    (hterminal : y9 ≤ 9) :
    y6 = 2 ∨ y6 = 11 := by
  have hsmall : (7 + b6) % 10 = 7 + b6 :=
    Nat.mod_eq_of_lt (by omega)
  have hy7lo : 7 ≤ y7 := by omega
  have hy7hi : y7 ≤ 9 := by omega
  have hy7 : y7 = 9 := by
    by_cases h : y7 = 9
    · exact h
    · have hyrange : 7 ≤ y7 ∧ y7 ≤ 8 := by omega
      have hm1 : (y7 + 1) % 10 = y7 + 1 :=
        Nat.mod_eq_of_lt (by omega)
      have hm2 : (y7 + c7) % 10 = y7 + c7 :=
        Nat.mod_eq_of_lt (by omega)
      have hy8 : 15 ≤ y8 ∧ y8 ≤ 18 := by omega
      have hm3 := mod_ten_window (y8 + 1) (by omega) (by omega)
      have hm4 := mod_ten_window (y8 + c8) (by omega) (by omega)
      omega
  have hb : b6 = 0 ∨ b6 = 1 := by omega
  rcases hb with rfl | rfl
  · have hy6 : y6 < 10 := by omega
    have hm : y6 % 10 = y6 := Nat.mod_eq_of_lt hy6
    exact Or.inl (by omega)
  · by_cases hy6 : y6 < 10
    · have hm : y6 % 10 = y6 := Nat.mod_eq_of_lt hy6
      omega
    · have hm := mod_ten_window y6 (by omega) (by omega)
      exact Or.inr (by omega)

/-- The incoming and outgoing constraints refer to the SAME y6; their supports are disjoint. Physical transport remains separate. -/
theorem nine_seven_fifth_equations_impossible
    (y3 y4 y5 y6 y7 y8 y9 b3 b6 c4 c5 c6 c7 c8 : Nat)
    (hb3 : b3 ≤ 1) (hb6 : b6 ≤ 1)
    (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (hc6 : c6 ≤ 1) (hc7 : c7 ≤ 1) (hc8 : c8 ≤ 1)
    (h4 : y4 = (y3 + 1) % 10 + (18 + b3) % 10)
    (hcut4 : (y4 + c4) / 10 = 0)
    (h5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hcut5 : (y5 + c5) / 10 = 1)
    (h6 : y6 = (y5 + 1) % 10 + (y5 + c5) % 10)
    (hcut6 : (y6 + c6) / 10 = b6)
    (h7 : y7 = y6 % 10 + (7 + b6) % 10)
    (hcut7 : (y7 + c7) / 10 = 0)
    (h8 : y8 = (y7 + 1) % 10 + (y7 + c7) % 10)
    (h9 : y9 = (y8 + 1) % 10 + (y8 + c8) % 10)
    (hterminal : y9 ≤ 9) :
    False := by
  have hp := nine_seven_past_fifth_support y3 y4 y5 y6 b3 c4 c5
    hb3 hc4 hc5 h4 hcut4 h5 hcut5 h6
  have hf := nine_seven_future_fifth_support y6 y7 y8 y9 b6 c6 c7 c8
    hb6 hc6 hc7 hc8 hcut6 h7 hcut7 h8 h9 hterminal
  omega

#print axioms initial_nine_fourth_trace
#print axioms nine_four_fifth_equations_impossible
#print axioms nine_seven_past_fifth_support
#print axioms nine_seven_future_fifth_support
#print axioms nine_seven_fifth_equations_impossible

end P196.Actual196NongrowthAdjacency.OuterElevenNineFifthColumnArithmetic
