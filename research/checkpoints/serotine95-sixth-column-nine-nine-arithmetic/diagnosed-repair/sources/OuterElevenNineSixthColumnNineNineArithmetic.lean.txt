import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineNineArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
A SAME fifth/sixth carry obstruction for initial fourth9 and row6 fourth9.
The physical adapter supplies fourth values18,16,14 at rows3,4,5 and actual
low-fourth carries. Under the excluded fifth7 branch its future prefixes
are2199 and4399, justifying the supplied later nongrowth fifth equations.
No initial fifth value, table membership, or extra width is assumed.
Native verification remains pending in this source checkpoint.
-/

private theorem before_seven (y c : Nat)
    (_hy : y ≤ 18) (hc : c ≤ 1) (hcut : (y + c) / 10 = 1)
    (h : 7 = (y + 1) % 10 + (y + c) % 10) :
    y = 13 ∧ c = 0 := by
  omega

private theorem before_thirteen (y c : Nat)
    (_hy : y ≤ 18) (hc : c ≤ 1) (hcut : (y + c) / 10 = 1)
    (h : 13 = (y + 1) % 10 + (y + c) % 10) :
    y = 16 ∧ c = 0 := by
  omega

private theorem growth_predecessor (y c : Nat)
    (hy : y ≤ 18) (hc : c ≤ 1)
    (h : 16 = (y + 1) % 10 + 8 + (y + c) / 10) :
    y = 7 ∨ y = 16 := by
  by_cases hsmall : y < 9
  · have hm : (y + 1) % 10 = y + 1 := Nat.mod_eq_of_lt (by omega)
    have hq : (y + c) / 10 = 0 := by omega
    exact Or.inl (by omega)
  · by_cases hnine : y = 9
    · have hq : (y + c) / 10 ≤ 1 := by omega
      have hm : (y + 1) % 10 = 0 := by simp only [hnine]
      omega
    · have hlo : 10 ≤ y := by omega
      have hq1 : (y + 1) / 10 = 1 := by omega
      have hq2 : (y + c) / 10 = 1 := by omega
      have hm := Nat.mod_add_div (y + 1) 10
      exact Or.inr (by omega)

private theorem fourth_sixth_lower (y z w c : Nat)
    (hy : y = 7 ∨ y = 16) (hc : c ≤ 1)
    (h : w = (z + (y + 1) / 10) % 10 + (y + c) % 10) :
    6 ≤ w := by
  rcases hy with rfl | rfl <;> omega

private theorem two_small_cuts (z4 z5 e4 e5 : Nat)
    (hlo : 6 ≤ z4) (he4 : e4 ≤ 1) (he5 : e5 ≤ 1)
    (hcut4 : (z4 + e4) / 10 = 0)
    (hcut5 : (z5 + e5) / 10 = 0)
    (h : z5 = (z4 + 1) % 10 + (z4 + e4) % 10) :
    z5 = 9 ∧ e5 = 0 := by
  omega

private theorem next_fifth_seventeen (y7 c6 : Nat)
    (hc : c6 ≤ 1)
    (h : y7 = (7 + 1) % 10 + (9 + (7 + c6) / 10) % 10) :
    y7 = 17 := by
  omega

private theorem terminal_fifth_cut (y8 y9 c7 c8 : Nat)
    (hc7 : c7 ≤ 1) (hc8 : c8 ≤ 1)
    (h8 : y8 = 17 % 10 + (17 + c7) % 10)
    (h9 : y9 = y8 % 10 + (y8 + c8) % 10)
    (ht : y9 ≤ 9) :
    c7 = 0 := by
  omega

private theorem final_cut_contradiction (z7 c6 e7 : Nat)
    (hc6 : c6 ≤ 1) (he7 : e7 ≤ 1)
    (h : z7 = (9 + (7 + 1) / 10) % 10 + (7 + c6) % 10)
    (hcut : (z7 + e7) / 10 = 0) :
    False := by
  omega

/-- Actual shared sixth cuts exclude row-six fifth7 in the nine-nine branch. -/
theorem nine_nine_sixth_equations_force_fifth_ne_seven
    (y3 y4 y5 y6 y7 y8 y9 z3 z4 z5 z6 z7 c3 c4 c5 c6 c7 c8 e4 e5 e7 : Nat)
    (hc3 : c3 ≤ 1) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (hc6 : c6 ≤ 1) (hc7 : c7 ≤ 1) (hc8 : c8 ≤ 1)
    (he4 : e4 ≤ 1) (he5 : e5 ≤ 1) (he7 : e7 ≤ 1)
    (hy3b : y3 ≤ 18) (hy4b : y4 ≤ 18) (hy5b : y5 ≤ 18)
    (hy4 : y4 = (y3 + 1) % 10 + 8 + (y3 + c3) / 10)
    (hB4 : (y4 + c4) / 10 = 1)
    (hy5 : y5 = (y4 + 1) % 10 + (y4 + c4) % 10)
    (hB5 : (y5 + c5) / 10 = 1)
    (hy6 : y6 = (y5 + 1) % 10 + (y5 + c5) % 10)
    (hy7 : y7 = (y6 + 1) % 10 + (9 + (y6 + c6) / 10) % 10)
    (hy8 : y8 = y7 % 10 + (y7 + c7) % 10)
    (hy9 : y9 = y8 % 10 + (y8 + c8) % 10)
    (hterminal : y9 ≤ 9)
    (hC4 : (z4 + e4) / 10 = c4)
    (hC5 : (z5 + e5) / 10 = c5)
    (hC7 : (z7 + e7) / 10 = c7)
    (hz4 : z4 = (z3 + (y3 + 1) / 10) % 10 + (y3 + c3) % 10)
    (hz5 : z5 = (z4 + (y4 + 1) / 10) % 10 + (z4 + e4) % 10)
    (hz6 : z6 = (z5 + (y5 + 1) / 10) % 10 + (z5 + e5) % 10)
    (hz7 : z7 = (z6 + (y6 + 1) / 10) % 10 + (y6 + c6) % 10) :
    y6 ≠ 7 := by
  intro hy67
  have h7 : 7 = (y5 + 1) % 10 + (y5 + c5) % 10 := by
    simpa only [hy67] using hy6
  obtain ⟨hy513, hc50⟩ := before_seven y5 c5 hy5b hc5 hB5 h7
  have h13 : 13 = (y4 + 1) % 10 + (y4 + c4) % 10 := by
    simpa only [hy513] using hy5
  obtain ⟨hy416, hc40⟩ := before_thirteen y4 c4 hy4b hc4 hB4 h13
  have h16 : 16 = (y3 + 1) % 10 + 8 + (y3 + c3) / 10 := by
    simpa only [hy416] using hy4
  have hy3cases := growth_predecessor y3 c3 hy3b hc3 h16
  have hz4lo := fourth_sixth_lower y3 z3 z4 c3 hy3cases hc3 hz4
  have hcut4 : (z4 + e4) / 10 = 0 := hC4.trans hc40
  have hcut5 : (z5 + e5) / 10 = 0 := hC5.trans hc50
  have hz5eq : z5 = (z4 + 1) % 10 + (z4 + e4) % 10 := by
    have h := hz5
    rw [hy416] at h
    exact h
  obtain ⟨hz59, he50⟩ :=
    two_small_cuts z4 z5 e4 e5 hz4lo he4 he5 hcut4 hcut5 hz5eq
  have hz69 : z6 = 9 := by
    have h := hz6
    rw [hz59, hy513, he50] at h
    exact h
  have hy7eq : y7 = (7 + 1) % 10 + (9 + (7 + c6) / 10) % 10 := by
    simpa only [hy67] using hy7
  have hy717 := next_fifth_seventeen y7 c6 hc6 hy7eq
  have hy8eq : y8 = 17 % 10 + (17 + c7) % 10 := by
    simpa only [hy717] using hy8
  have hc70 := terminal_fifth_cut y8 y9 c7 c8 hc7 hc8 hy8eq hy9 hterminal
  have hcut7 : (z7 + e7) / 10 = 0 := hC7.trans hc70
  have hz7eq : z7 = (9 + (7 + 1) / 10) % 10 + (7 + c6) % 10 := by
    have h := hz7
    rw [hz69, hy67] at h
    exact h
  exact final_cut_contradiction z7 c6 e7 hc6 he7 hz7eq hcut7

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineNineArithmetic.nine_nine_sixth_equations_force_fifth_ne_seven

end P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineNineArithmetic
