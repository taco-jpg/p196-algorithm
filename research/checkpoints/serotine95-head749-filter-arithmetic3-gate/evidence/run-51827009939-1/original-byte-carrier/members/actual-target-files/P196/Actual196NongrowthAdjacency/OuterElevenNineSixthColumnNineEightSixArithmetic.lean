import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineEightSixArithmetic

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-!
A necessary SAME-cut sixth-column profile for the remaining tuple(9,8,9,6).
The physical supplier must derive the displayed fifth prefix from actual
rows and must use the identical c/e carries in every recurrence and cut.
This is a necessary condition only; no exclusion or realization is claimed.
Source-only, independent review and native verification pending.
-/

private theorem double_one_linear (x e y : Nat)
    (hx : 10 ≤ x) (hx18 : x ≤ 18) (he : e ≤ 1)
    (hy : y = (x + 1) % 10 + (x + e) % 10) :
    y + 19 = 2 * x + e := by
  have hq1 : (x + 1) / 10 = 1 := by omega
  have hqe : (x + e) / 10 = 1 := by omega
  have hm1 := Nat.mod_add_div (x + 1) 10
  have hme := Nat.mod_add_div (x + e) 10
  rw [hq1] at hm1
  rw [hqe] at hme
  omega

private theorem six_from_upper_one (x e : Nat)
    (hx : x ≤ 18) (he : e ≤ 1) (hcut : (x + e) / 10 = 1)
    (hy : 6 = (x + 1) % 10 + (x + e) % 10) :
    x = 12 ∧ e = 1 := by
  have hx9 : 9 ≤ x := by omega
  by_cases hnine : x = 9
  · have he1 : e = 1 := by omega
    rw [hnine, he1] at hy
    change (6 : Nat) = 0 at hy
    cases hy
  · have hx10 : 10 ≤ x := by omega
    have hlin := double_one_linear x e 6 hx10 hx he hy
    exact ⟨by omega, by omega⟩

private theorem fifth_six_profile (y c0 c2 c4 c5 : Nat)
    (_hc0 : c0 ≤ 1) (hc2 : c2 ≤ 1) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (hy : y = 7 + 4 * c0 + 2 * c2 + c4)
    (hcut : (y + c5) / 10 = 1)
    (hout : 6 = (y + 1) % 10 + (y + c5) % 10) :
    c0 = 1 ∧ c2 = 0 ∧ c4 = 1 ∧ c5 = 1 := by
  have hy18 : y ≤ 18 := by omega
  obtain ⟨hy12, hc51⟩ := six_from_upper_one y c5 hy18 hc5 hcut hout
  exact ⟨by omega, by omega, by omega, hc51⟩

private theorem residue_sum_bound (a b z : Nat)
    (hz : z = a % 10 + b % 10) : z ≤ 18 := by
  have ha := Nat.mod_lt a (by decide : 0 < 10)
  have hb := Nat.mod_lt b (by decide : 0 < 10)
  omega

private theorem growth_seventeen (z w c : Nat) (hc : c ≤ 1)
    (hw : w = (z + 1) % 10 + (17 + c) % 10) :
    w = (z + 1) % 10 + 7 + c ∧ 7 ≤ w := by
  have hq : (17 + c) / 10 = 1 := by omega
  have hm := Nat.mod_add_div (17 + c) 10
  rw [hq] at hm
  have hr : (17 + c) % 10 = 7 + c := by omega
  rw [hr] at hw
  exact ⟨by omega, by omega⟩

private theorem growth_fifteen (z w c : Nat) (hc : c ≤ 1)
    (hw : w = (z + 1) % 10 + (15 + c) % 10) :
    w = (z + 1) % 10 + 5 + c ∧ w ≤ 15 := by
  have hq : (15 + c) / 10 = 1 := by omega
  have hm := Nat.mod_add_div (15 + c) 10
  rw [hq] at hm
  have hr : (15 + c) % 10 = 5 + c := by omega
  have hz := Nat.mod_lt (z + 1) (by decide : 0 < 10)
  rw [hr] at hw
  exact ⟨by omega, by omega⟩

private theorem two_upper_ones_force_fourteen (z w e f : Nat)
    (hz15 : z ≤ 15) (he : e ≤ 1) (hf : f ≤ 1)
    (hcz : (z + e) / 10 = 1)
    (hw : w = (z + 1) % 10 + (z + e) % 10)
    (hcw : (w + f) / 10 = 1) : 14 ≤ z := by
  have hz9 : 9 ≤ z := by omega
  by_cases hnine : z = 9
  · have he1 : e = 1 := by omega
    rw [hnine, he1] at hw
    change w = 0 at hw
    rw [hw] at hcw
    omega
  · have hz10 : 10 ≤ z := by omega
    have hz18 : z ≤ 18 := by omega
    have hlin := double_one_linear z e w hz10 hz18 he hw
    omega

private theorem middle_zero_cut_profile (z w c e f : Nat)
    (hz7 : 7 ≤ z) (hc : c ≤ 1) (he : e ≤ 1) (hf : f ≤ 1)
    (hcz : (z + e) / 10 = 0)
    (hw : w = (z + 1) % 10 + (z + e) % 10)
    (hcw : (w + f) / 10 = c)
    (hlarge : 14 ≤ (w + 1) % 10 + 5 + c) : z = 8 ∧ c = 1 := by
  have hsum : z + e < 10 := by omega
  have hz9 : z ≤ 9 := by omega
  by_cases hnine : z = 9
  · have he0 : e = 0 := by omega
    rw [hnine, he0] at hw
    change w = 9 at hw
    rw [hw] at hlarge
    change 14 ≤ 0 + 5 + c at hlarge
    omega
  · have hnext : z + 1 < 10 := by omega
    rw [Nat.mod_eq_of_lt hnext, Nat.mod_eq_of_lt hsum] at hw
    have hw15 : 15 ≤ w := by omega
    have hw18 : w ≤ 18 := by omega
    have hc1 : c = 1 := by omega
    have hq : (w + 1) / 10 = 1 := by omega
    have hm := Nat.mod_add_div (w + 1) 10
    rw [hq] at hm
    exact ⟨by omega, hc1⟩

private theorem growing_to_eight_profile (z c e : Nat)
    (hz : z ≤ 18) (hc : c ≤ 1) (he : e ≤ 1)
    (hcut : (z + e) / 10 = c)
    (hw : 8 = (z + 1) % 10 + 7 + c) : z = 0 ∨ z = 9 := by
  have hcCases : c = 0 ∨ c = 1 := by omega
  rcases hcCases with hzero | hone
  · rw [hzero] at hcut hw
    have hsum : z + e < 10 := by omega
    have hz9 : z ≤ 9 := by omega
    by_cases hnine : z = 9
    · rw [hnine] at hw
      change (8 : Nat) = 7 at hw
      cases hw
    · have hnext : z + 1 < 10 := by omega
      rw [Nat.mod_eq_of_lt hnext] at hw
      exact Or.inl (by omega)
  · rw [hone] at hcut hw
    have hq : (z + 1) / 10 = 1 := by omega
    have hm := Nat.mod_add_div (z + 1) 10
    rw [hq] at hm
    exact Or.inr (by omega)

private theorem initial_sixth_profile (z e w : Nat)
    (hz : z ≤ 18) (he : e ≤ 1) (hcut : (z + e) / 10 = 1)
    (hw : w = z % 10 + (z + e) % 10) (hwCases : w = 0 ∨ w = 9) :
    (z = 10 ∧ e = 0) ∨ (z = 9 ∧ e = 1) ∨ (z = 14 ∧ e = 1) := by
  by_cases hsmall : z < 10
  · have hz9 : z = 9 := by omega
    have he1 : e = 1 := by omega
    exact Or.inr (Or.inl ⟨hz9, he1⟩)
  · have hq : z / 10 = 1 := by omega
    have hm0 := Nat.mod_add_div z 10
    have hme := Nat.mod_add_div (z + e) 10
    rw [hq] at hm0
    rw [hcut] at hme
    have hlin : w + 20 = 2 * z + e := by omega
    rcases hwCases with hzero | hnine
    · exact Or.inl ⟨by omega, by omega⟩
    · exact Or.inr (Or.inr ⟨by omega, by omega⟩)

/-- The linked equations force exactly this necessary initial-sixth profile. -/
theorem nine_eight_six_forces_initial_sixth_profile
    (y5 z0 z1 z2 z3 z4 z5 c0 c1 c2 c3 c4 c5 e0 e1 e2 e3 e4 e5 : Nat)
    (hc0 : c0 ≤ 1) (hc1 : c1 ≤ 1) (hc2 : c2 ≤ 1)
    (hc3 : c3 ≤ 1) (hc4 : c4 ≤ 1) (hc5 : c5 ≤ 1)
    (he0 : e0 ≤ 1) (he1 : e1 ≤ 1) (he2 : e2 ≤ 1)
    (he3 : e3 ≤ 1) (he4 : e4 ≤ 1) (he5 : e5 ≤ 1)
    (hz0 : z0 ≤ 18)
    (hy5 : y5 = 7 + 4 * c0 + 2 * c2 + c4)
    (hB5 : (y5 + c5) / 10 = 1)
    (hy6 : 6 = (y5 + 1) % 10 + (y5 + c5) % 10)
    (hz1 : z1 = z0 % 10 + (z0 + e0) % 10)
    (hC0 : (z0 + e0) / 10 = c0)
    (hz2 : z2 = (z1 + 1) % 10 + (16 + c0 + c1) % 10)
    (hC1 : (z1 + e1) / 10 = c1)
    (hz3 : z3 = (z2 + 1) % 10 + (z2 + e2) % 10)
    (hC2 : (z2 + e2) / 10 = c2)
    (hz4 : z4 = (z3 + 1) % 10 + (13 + 2 * c0 + c2 + c3) % 10)
    (hC3 : (z3 + e3) / 10 = c3)
    (hz5 : z5 = (z4 + 1) % 10 + (z4 + e4) % 10)
    (hC4 : (z4 + e4) / 10 = c4)
    (hC5 : (z5 + e5) / 10 = c5) :
    (z0 = 10 ∧ e0 = 0) ∨ (z0 = 9 ∧ e0 = 1) ∨ (z0 = 14 ∧ e0 = 1) := by
  obtain ⟨hc01, hc20, hc41, hc51⟩ :=
    fifth_six_profile y5 c0 c2 c4 c5 hc0 hc2 hc4 hc5 hy5 hB5 hy6
  have hz1bound : z1 ≤ 18 := residue_sum_bound z0 (z0 + e0) z1 hz1
  have hz2copy := hz2
  rw [hc01] at hz2copy
  change z2 = (z1 + 1) % 10 + (17 + c1) % 10 at hz2copy
  have hsecond := growth_seventeen z1 z2 c1 hc1 hz2copy
  have hz4copy := hz4
  rw [hc01, hc20] at hz4copy
  change z4 = (z3 + 1) % 10 + (15 + c3) % 10 at hz4copy
  have hfourth := growth_fifteen z3 z4 c3 hc3 hz4copy
  have hlarge := two_upper_ones_force_fourteen z4 z5 e4 e5
    hfourth.2 he4 he5 (hC4.trans hc41) hz5 (hC5.trans hc51)
  rw [hfourth.1] at hlarge
  have hmiddle := middle_zero_cut_profile z2 z3 c3 e2 e3
    hsecond.2 hc3 he2 he3 (hC2.trans hc20) hz3 hC3 hlarge
  have hfirstCases := growing_to_eight_profile z1 c1 e1
    hz1bound hc1 he1 hC1 (hmiddle.1.symm.trans hsecond.1)
  exact initial_sixth_profile z0 e0 z1 hz0 he0
    (hC0.trans hc01) hz1 hfirstCases

#print axioms P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineEightSixArithmetic.nine_eight_six_forces_initial_sixth_profile
end P196.Actual196NongrowthAdjacency.OuterElevenNineSixthColumnNineEightSixArithmetic
