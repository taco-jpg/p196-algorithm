import P196.Foundations.LychrelDigitSums

/-! Source only; no compilation or replay is claimed.
An immediate actual nextColumns predecessor calculation, not an inverse
census or an assumption of 196 orbit ancestry. -/
namespace P196.Actual196NongrowthAdjacency.ZeroFourImmediatePredecessor

open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

private theorem nongrowing_outer_not_one (a h : Nat)
    (ha : 0 < a) (haBound : a ≤ 18) (hh : h ≤ 1)
    (hc : (a+h)/10 = 0)
    (hout : 1 = a%10+(a+h)%10) : False := by omega

private theorem seven_second_predecessor (b h₁ h₂ : Nat)
    (hb : b ≤ 18) (hh₁ : h₁ ≤ 1) (hh₂ : h₂ ≤ 1)
    (hc : h₁ = (b+h₂)/10)
    (hout : 7 = (b+1)%10+(10+h₁)%10) :
    b = 6 ∨ b = 15 := by omega

private theorem ten_third_predecessor (b c h₂ h₃ : Nat)
    (hb : b = 6 ∨ b = 15) (hcBound : c ≤ 18)
    (hh₂ : h₂ ≤ 1) (hh₃ : h₃ ≤ 1)
    (hcarry : h₂ = (c+h₃)/10)
    (hout : 10 = (c+(b+1)/10)%10+(b+h₂)%10) :
    c = 4 ∨ c = 13 := by
  rcases hb with hb | hb <;> omega

private theorem small_fourth_predecessor (b c d h₃ h₄ v : Nat)
    (hb : b = 6 ∨ b = 15) (hc : c = 4 ∨ c = 13)
    (hd : d ≤ 18) (hh₃ : h₃ ≤ 1) (hh₄ : h₄ ≤ 1)
    (hcarry : h₃ = (d+h₄)/10)
    (hout : v = (d+(c+(b+1)/10)/10)%10+(c+h₃)%10)
    (hv : v ≤ 3) :
    c = 13 ∧ d = 9 ∧ h₃ = 0 ∧ h₄ = 0 ∧ v = 3 := by
  rcases hb with hb | hb <;> rcases hc with hc | hc
  all_goals refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> omega

/-- The same immediate predecessor and its actual inward carry are kept. -/
theorem actual_predecessor_fourth_three
    (P : Nat → Nat) (K : Nat) (hP : Admissible K P) (hK : 4 ≤ K)
    (hU0 : nextColumns P K 0 = 1)
    (hU1 : nextColumns P K 1 = 7)
    (hU2 : nextColumns P K 2 = 10)
    (hU3 : nextColumns P K 3 ≤ 3) :
    carry P K = 1 ∧ nextColumns P K 3 = 3 ∧
    P 0 = 10 ∧ (P 1 = 6 ∨ P 1 = 15) ∧
    P 2 = 13 ∧ P 3 = 9 ∧ carry P (K-4) = 0 := by
  have hi0 : 0 < K := by omega
  have hi1 : 1 < K := by omega
  have hi2 : 2 < K := by omega
  have hi3 : 3 < K := by omega
  have hr1 : K-1-1 = K-2 := by omega
  have hr2 : K-1-2 = K-3 := by omega
  have hr3 : K-1-3 = K-4 := by omega
  have hb0 := hP.2.2.1 0 hi0
  have hb1 := hP.2.2.1 1 hi1
  have hb2 := hP.2.2.1 2 hi2
  have hb3 := hP.2.2.1 3 hi3
  have ht := carry_bounded P K hP.2.2.1 K (Nat.le_refl K)
  have hh1 := carry_bounded P K hP.2.2.1 (K-1) (Nat.sub_le K 1)
  have hh2 := carry_bounded P K hP.2.2.1 (K-2) (Nat.sub_le K 2)
  have hh3 := carry_bounded P K hP.2.2.1 (K-3) (Nat.sub_le K 3)
  have hh4 := carry_bounded P K hP.2.2.1 (K-4) (Nat.sub_le K 4)
  have low0 : carry P 0 = 0 := rfl
  have high0 := (folded_carry_transition P K 0 hi0 hP.2.2.2.1).2
  simp only [Nat.sub_zero] at high0
  have hg : carry P K = 1 := by
    apply Classical.byContradiction
    intro hn
    have hc : carry P K = 0 := by omega
    have ho := folded_emission_no_overflow P K 0 hi0 hP.2.2.2.1 hc
    simp only [hU0, low0, Nat.add_zero, Nat.sub_zero] at ho
    rw [hc] at high0
    exact nongrowing_outer_not_one (P 0) (carry P (K-1))
      hP.2.1 hb0 hh1 high0.symm ho
  have p0 : P 0 = 10 := by
    have ho := next_column_overflow_outer P K hi0 hg
    have low1raw : carry P 1 = P 0/10 := by
      change (P 0+0)/10 = P 0/10
      rw [Nat.add_zero]
    rw [hU0, low1raw] at ho
    have hp0 := hP.2.1
    omega
  have low1 : carry P 1 = 1 := by
    change (P 0+0)/10 = 1
    rw [p0]
  have low2 : carry P 2 = (P 1+1)/10 := by
    change (P 1+carry P 1)/10 = (P 1+1)/10
    rw [low1]
  have low3 : carry P 3 = (P 2+(P 1+1)/10)/10 := by
    change (P 2+carry P 2)/10 = (P 2+(P 1+1)/10)/10
    rw [low2]
  have high1 := (folded_carry_transition P K 1 hi1 hP.2.2.2.1).2
  have high2 := (folded_carry_transition P K 2 hi2 hP.2.2.2.1).2
  have high3 := (folded_carry_transition P K 3 hi3 hP.2.2.2.1).2
  rw [hr1] at high1
  rw [hr2] at high2
  rw [hr3] at high3
  have delay0 := folded_delay_update P K 0 hi0 hP.2.2.2.1
  have delay1 := folded_delay_update P K 1 hi1 hP.2.2.2.1
  have delay2 := folded_delay_update P K 2 hi2 hP.2.2.2.1
  simp only [Nat.sub_zero, p0] at delay0
  rw [hr1] at delay1
  rw [hr2] at delay2
  have emit1 := folded_emission_overflow P K 1 hi1 hg
  have emit2 := folded_emission_overflow P K 2 hi2 hg
  have emit3 := folded_emission_overflow P K 3 hi3 hg
  rw [hU1, low1, delay0] at emit1
  rw [hU2, low2, delay1] at emit2
  rw [low3, delay2] at emit3
  have p1 := seven_second_predecessor (P 1) (carry P (K-1))
    (carry P (K-2)) hb1 hh1 hh2 high1 emit1
  have p2cases := ten_third_predecessor (P 1) (P 2)
    (carry P (K-2)) (carry P (K-3)) p1 hb2 hh2 hh3 high2 emit2
  obtain ⟨p2, p3, _, hcarry4, hthree⟩ := small_fourth_predecessor
    (P 1) (P 2) (P 3) (carry P (K-3)) (carry P (K-4))
    (nextColumns P K 3) p1 p2cases hb3 hh3 hh4 high3 emit3 hU3
  exact ⟨hg, hthree, p0, p1, p2, p3, hcarry4⟩

#print axioms actual_predecessor_fourth_three

end P196.Actual196NongrowthAdjacency.ZeroFourImmediatePredecessor
