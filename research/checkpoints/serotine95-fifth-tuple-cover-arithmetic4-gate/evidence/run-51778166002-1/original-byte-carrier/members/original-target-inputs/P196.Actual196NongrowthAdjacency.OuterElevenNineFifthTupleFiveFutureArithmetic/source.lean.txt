import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFiveFutureArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000

/-!
Necessary fifth support from the actual final growth/nongrowth/nongrowth
suffix of the fourth-five branch. The same C6 cut defines B6. No saved
candidate list, initial-fifth premise, or independent carry is used.
-/

private theorem low_middle_impossible (y v c d : Nat)
    (hylo : 7 ≤ y) (hyhi : y ≤ 8) (hc : c ≤ 1) (hd : d ≤ 1)
    (h : v = (y + 1) % 10 + (y + c) % 10)
    (ht : (v + 1) % 10 + (v + d) % 10 ≤ 9) : False := by
  have hm1 : (y + 1) % 10 = y + 1 := Nat.mod_eq_of_lt (by omega)
  have hm2 : (y + c) % 10 = y + c := Nat.mod_eq_of_lt (by omega)
  rw [hm1, hm2] at h
  have hvlo : 15 ≤ v := by omega
  have hvhi : v ≤ 18 := by omega
  have hq1 : (v + 1) / 10 = 1 := by omega
  have hq2 : (v + d) / 10 = 1 := by omega
  have hm3 := Nat.mod_add_div (v + 1) 10
  have hm4 := Nat.mod_add_div (v + d) 10
  rw [hq1] at hm3
  rw [hq2] at hm4
  omega

private theorem high_middle_impossible (y v c d : Nat)
    (hylo : 12 ≤ y) (hyhi : y ≤ 13) (hc : c ≤ 1) (hd : d ≤ 1)
    (h : v = (y + 1) % 10 + (y + c) % 10)
    (ht : (v + 1) % 10 + (v + d) % 10 ≤ 9) : False := by
  have hq1 : (y + 1) / 10 = 1 := by omega
  have hq2 : (y + c) / 10 = 1 := by omega
  have hm1 := Nat.mod_add_div (y + 1) 10
  have hm2 := Nat.mod_add_div (y + c) 10
  rw [hq1] at hm1
  rw [hq2] at hm2
  have hvlo : 5 ≤ v := by omega
  have hvhi : v ≤ 8 := by omega
  have hm3 : (v + 1) % 10 = v + 1 := Nat.mod_eq_of_lt (by omega)
  have hm4 : (v + d) % 10 = v + d := Nat.mod_eq_of_lt (by omega)
  rw [hm3, hm4] at ht
  omega

private theorem two_nongrowth_forbidden (y v c d : Nat)
    (hc : c ≤ 1) (hd : d ≤ 1)
    (h : v = (y + 1) % 10 + (y + c) % 10)
    (ht : (v + 1) % 10 + (v + d) % 10 ≤ 9) :
    ¬ (7 ≤ y ∧ y ≤ 8) ∧ ¬ (12 ≤ y ∧ y ≤ 13) := by
  constructor
  · intro hs
    exact low_middle_impossible y v c d hs.1 hs.2 hc hd h ht
  · intro hs
    exact high_middle_impossible y v c d hs.1 hs.2 hc hd h ht

private theorem growth_inverse_support (y b c v : Nat)
    (hy : y ≤ 18) (hc : c ≤ 1)
    (hcut : (y + c) / 10 = b)
    (h : v = y % 10 + 5 + b)
    (hbad : ¬ (7 ≤ v ∧ v ≤ 8) ∧ ¬ (12 ≤ v ∧ v ≤ 13)) :
    y = 0 ∨ y = 1 ∨ y = 4 ∨ y = 5 ∨ y = 6 ∨ y = 9 ∨
      y = 10 ∨ y = 13 ∨ y = 14 ∨ y = 15 ∨ y = 18 := by
  by_cases hlow : y < 9
  · have hq : (y + c) / 10 = 0 := by omega
    have hb0 : b = 0 := by omega
    have hm : y % 10 = y := Nat.mod_eq_of_lt (by omega)
    rw [hm, hb0] at h
    omega
  · by_cases hy9 : y = 9
    · omega
    · have hten : 10 ≤ y := by omega
      have hq : (y + c) / 10 = 1 := by omega
      have hb1 : b = 1 := by omega
      have hqy : y / 10 = 1 := by omega
      have hm := Nat.mod_add_div y 10
      rw [hqy] at hm
      rw [hb1] at h
      omega

theorem fourth_five_future_fifth_support
    (y6 y7 y8 y9 b6 c6 c7 c8 : Nat)
    (hy6 : y6 ≤ 18) (hc6 : c6 ≤ 1) (hc7 : c7 ≤ 1) (hc8 : c8 ≤ 1)
    (hcut6 : (y6 + c6) / 10 = b6)
    (h7 : y7 = y6 % 10 + 5 + b6)
    (h8 : y8 = (y7 + 1) % 10 + (y7 + c7) % 10)
    (h9 : y9 = (y8 + 1) % 10 + (y8 + c8) % 10)
    (hterminal : y9 ≤ 9) :
    y6 = 0 ∨ y6 = 1 ∨ y6 = 4 ∨ y6 = 5 ∨ y6 = 6 ∨ y6 = 9 ∨
      y6 = 10 ∨ y6 = 13 ∨ y6 = 14 ∨ y6 = 15 ∨ y6 = 18 := by
  have ht : (y8 + 1) % 10 + (y8 + c8) % 10 ≤ 9 := by
    rw [← h9]
    exact hterminal
  have hbad := two_nongrowth_forbidden y7 y8 c7 c8 hc7 hc8 h8 ht
  exact growth_inverse_support y6 b6 c6 y7 hy6 hc6 hcut6 h7 hbad

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFiveFutureArithmetic.fourth_five_future_fifth_support

end P196.Actual196NongrowthAdjacency.OuterElevenNineFifthTupleFiveFutureArithmetic
