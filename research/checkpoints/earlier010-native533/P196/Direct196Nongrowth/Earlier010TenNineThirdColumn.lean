import P196.Direct196Nongrowth.Earlier010SecondColumn

/-!
SOURCE_ONLY_UNCOMPILED. Correct third-column constraints for the earlier010
arm ending in outer coefficients [10,9]. Current next-index low carries are
retained. The broad raw exclusion proposed in room15401 is false; the
separate62521 counterexample records that failure. No original196 occurrence
or converse realizability is asserted.
-/
namespace P196.Direct196Nongrowth.Earlier010TenNineThirdColumn

open DecimalDigits FoldedDecimal NormalizationBridge
open P196.Direct196Nongrowth.Earlier010SecondColumn

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 600000

/-- Parameters are U2,V2,R2,G2 and inward reflected carries
U(L-3),V(L-3),R(L-2). Exact quotient balances retain both phases. -/
def ThirdProfiles (a y z w b e j : Nat) : Prop :=
  a ≤ 18 ∧ b ≤ 1 ∧ e ≤ 1 ∧ j ≤ 1 ∧
  1 = (a + b) / 10 ∧
  0 = (y + e) / 10 ∧
  1 = (z + j) / 10 ∧
  y + 10 * (a / 10 + 1) = 2 * a + b ∧
  z + 10 * ((y + 1) / 10) = y + 10 ∧
  w + 10 * (z / 10 + 1) = 2 * z + j

/-- Full physical hypotheses and the entire established second-column
conclusion remain explicit. The extra result constrains the SAME third
columns with no width cap, parity assumption, or tail truncation. -/
theorem physical010_ten_nine_third_profiles
    (u : Nat → Nat) (L : Nat)
    (hu : Admissible L u) (hL : 3 ≤ L) (hu0 : u 0 = 7)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 1)
    (hcR : carry (nextColumns (nextColumns u L) L) (L + 1) = 0)
    (hG0 : nextColumns (nextColumns (nextColumns u L) L) (L + 1) 0 = 10)
    (hG1 : nextColumns (nextColumns (nextColumns u L) L) (L + 1) 1 = 9) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r (L + 1)
    (v 0 = 14 ∧ r 0 = 5 ∧
      carry u 1 = 0 ∧ carry u 2 = 0 ∧ carry u (L - 1) = 0 ∧
      carry v 1 = 1 ∧ carry r 1 = 0 ∧
      carry v 2 = (v 1 + 1) / 10 ∧
      carry v (L - 1) = (v 1 + carry v (L - 2)) / 10 ∧
      carry r 2 = r 1 / 10 ∧
      carry r L = (r 1 + carry r (L - 1)) / 10 ∧
      SecondProfiles (u 1) (v 1) (r 1) (g 0) (g 1)
        (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1))) ∧
    ThirdProfiles (u 2) (v 2) (r 2) (g 2)
      (carry u (L - 3)) (carry v (L - 3)) (carry r (L - 2)) := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r (L + 1)
  change carry v L = 1 at hcV
  change carry r (L + 1) = 0 at hcR
  change g 0 = 10 at hG0
  change g 1 = 9 at hG1
  have hBase := physical010_second_profiles u L hu (by omega) hu0
    hcU hcV hcR (Or.inl hG0)
  have hRetained := hBase
  rcases hBase with ⟨hv0, hr0, huLow1, huLow2, huBack1,
    hvLow1, hrLow1, hvLow2eq, hvBack1eq, hrLow2eq, hrBack1eq, hP⟩
  have hNine := ten_nine_profile (u 1) (v 1) (r 1) (g 0) (g 1)
    (carry u (L - 2)) (carry v (L - 2)) (carry r (L - 1)) hP hG0 hG1
  rcases hNine with ⟨hu1, hv1, hr1, huBack2, hvBack2, hrBack2,
    hvLow2quot, hvBack1quot, hrLow2quot⟩
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible (L + 1) r := by
    simpa only [nextWidth, hcV, Nat.one_ne_zero, if_false] using admissible_next v L hv
  have hvLow2 : carry v 2 = 1 := hvLow2eq.trans hvLow2quot
  have hvBack1 : carry v (L - 1) = 0 := hvBack1eq.trans hvBack1quot
  have hrLow2 : carry r 2 = 0 := hrLow2eq.trans hrLow2quot
  have huLow3 : carry u 3 = u 2 / 10 := by
    rw [carry, huLow2, Nat.add_zero]
  have hvLow3 : carry v 3 = (v 2 + 1) / 10 := by
    rw [carry, hvLow2]
  have hrLow3 : carry r 3 = r 2 / 10 := by
    rw [carry, hrLow2, Nat.add_zero]
  have hb := carry_bounded u L hu.2.2.1 (L - 3) (Nat.sub_le L 3)
  have he := carry_bounded v L hv.2.2.1 (L - 3) (Nat.sub_le L 3)
  have hj := carry_bounded r (L + 1) hr.2.2.1 (L - 2) (by omega)
  have huBackEq := (folded_carry_transition u L 2 (by omega) hu.2.2.2.1).2
  have huBackEq' : 1 = (u 2 + carry u (L - 3)) / 10 := by
    simpa only [show L - 1 - 2 = L - 3 by omega, huBack2] using huBackEq
  have hvBackEq := (folded_carry_transition v L 2 (by omega) hv.2.2.2.1).2
  have hvBackEq' : 0 = (v 2 + carry v (L - 3)) / 10 := by
    simpa only [show L - 1 - 2 = L - 3 by omega, hvBack2] using hvBackEq
  have hrBackEq := (folded_carry_transition r (L + 1) 2 (by omega) hr.2.2.2.1).2
  have hrBackEq' : 1 = (r 2 + carry r (L - 2)) / 10 := by
    simpa only [show L + 1 - 2 = L - 1 by omega,
      Nat.add_sub_cancel, hrBack2] using hrBackEq
  have hv2eq := next_column_no_overflow u L 2 (by omega) hu.2.2.2.1 hcU
  have hv2eq' :
      v 2 + 10 * (u 2 / 10 + 1) = 2 * u 2 + carry u (L - 3) := by
    change v 2 + 10 * (carry u 3 + carry u (L - 2)) =
      2 * u 2 + carry u 2 + carry u (L - 1 - 2) at hv2eq
    simpa only [show L - 1 - 2 = L - 3 by omega,
      huLow3, huBack2, huLow2, Nat.add_zero] using hv2eq
  have hr2eq := next_column_overflow_interior v L 2 (by decide) (by omega)
    hv.2.2.2.1 hcV
  have hr2eq' :
      r 2 + 10 * ((v 2 + 1) / 10) = v 2 + 10 := by
    change r 2 + 10 * (carry v 3 + carry v (L - 2 + 1)) =
      v 2 + v 1 + carry v 2 + carry v (L - 2) at hr2eq
    rw [show L - 2 + 1 = L - 1 by omega, hvLow3, hvBack1,
      hv1, hvLow2, hvBack2] at hr2eq
    omega
  have hg2eq := next_column_no_overflow r (L + 1) 2 (by omega)
    hr.2.2.2.1 hcR
  have hg2eq' :
      g 2 + 10 * (r 2 / 10 + 1) = 2 * r 2 + carry r (L - 2) := by
    change g 2 + 10 * (carry r 3 + carry r (L + 1 - 2)) =
      2 * r 2 + carry r 2 + carry r (L + 1 - 1 - 2) at hg2eq
    simpa only [show L + 1 - 2 = L - 1 by omega, Nat.add_sub_cancel,
      hrLow3, hrBack2, hrLow2, Nat.add_zero] using hg2eq
  exact ⟨hRetained, hu.2.2.1 2 (by omega), hb, he, hj,
    huBackEq', hvBackEq', hrBackEq', hv2eq', hr2eq', hg2eq'⟩

/-- Exact two-phase alternative and useful bounds. In the nine phase,
U2 is9 or14; in the other phase G2=2*V2+j with V2≤8. -/
theorem third_profile_bounds
    (a y z w b e j : Nat) (hP : ThirdProfiles a y z w b e j) :
    9 ≤ a ∧ a ≤ 14 ∧ w ≤ 17 ∧
    (((a = 9 ∨ a = 14) ∧ b = 1 ∧ y = 9 ∧ z = 9 ∧
        w = 9 ∧ e = 0 ∧ j = 1) ∨
      (10 ≤ a ∧ a ≤ 14 ∧ y ≤ 8 ∧
        y + 20 = 2 * a + b ∧ z = y + 10 ∧ w = 2 * y + j)) := by
  rcases hP with ⟨ha, hb, he, hj, hBackU, hBackV, hBackR, hU, hV, hG⟩
  have hLower : 9 ≤ a := by omega
  have hY : y ≤ 9 := by omega
  by_cases hNine : y = 9
  · have hz : z = 9 := by
      rw [hNine] at hV
      simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at hV
      omega
    have hj1 : j = 1 := by omega
    have he0 : e = 0 := by omega
    have hw : w = 9 := by
      rw [hz, hj1] at hG
      simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at hG
      omega
    have hStart : (a = 9 ∨ a = 14) ∧ b = 1 := by
      by_cases hSmall : a ≤ 9
      · have ha9 : a = 9 := by omega
        rw [ha9, hNine] at hU
        simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at hU
        exact ⟨Or.inl ha9, by omega⟩
      · have hDiv : a / 10 = 1 := by omega
        rw [hDiv, hNine] at hU
        exact ⟨Or.inr (by omega), by omega⟩
    exact ⟨hLower, by omega, by omega,
      Or.inl ⟨hStart.1, hStart.2, hNine, hz, hw, he0, hj1⟩⟩
  · have hY8 : y ≤ 8 := by omega
    have hVDiv : (y + 1) / 10 = 0 := by omega
    rw [hVDiv] at hV
    have hz : z = y + 10 := by omega
    have hZDiv : z / 10 = 1 := by omega
    rw [hZDiv] at hG
    have hw : w = 2 * y + j := by omega
    have hATen : 10 ≤ a := by
      by_cases hTen : 10 ≤ a
      · exact hTen
      · have ha9 : a = 9 := by omega
        rw [ha9] at hU
        simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv] at hU
        omega
    have hADiv : a / 10 = 1 := by omega
    rw [hADiv] at hU
    have ha14 : a ≤ 14 := by omega
    exact ⟨hLower, ha14, by omega,
      Or.inr ⟨hATen, ha14, hY8, by omega, hz, hw⟩⟩

#print axioms physical010_ten_nine_third_profiles
#print axioms third_profile_bounds

end P196.Direct196Nongrowth.Earlier010TenNineThirdColumn
