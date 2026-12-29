import P196.Foundations.LychrelDigitSums
import P196.Direct196Nongrowth.Earlier000HighSixteenSixthScalar

/-! SOURCE_ONLY_UNCOMPILED.
Versioned diagnostic split after the two resource failures. The public
physical contract 和 all SAME U/V/R/G equations are unchanged. -/
namespace P196.Direct196Nongrowth.Earlier000HighSixteenSixthResidual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

private theorem six_sum_div_ten (a b : Nat)
    (ha : a = 6) (hb : b ≤ 1) : (a+b)/10 = 0 := by
  omega

private theorem teen_sum_div_ten (a b : Nat)
    (ha : a = 13 ∨ a = 14) (hb : b ≤ 1) : (a+b)/10 = 1 := by
  rcases ha with rfl | rfl <;> omega

/-- The physical SAME U/V/R/G chain retains all three reflected sixth carry bits. -/
theorem physical_high_sixteen_sixth_residual
    (u : Nat → Nat) (L : Nat) (hu : Admissible L u) (hL : 6 ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hLowU : carry u 5 = 1)
    (hLowV : carry (nextColumns u L) 5 = 0)
    (hLowR : carry (nextColumns (nextColumns u L) L) 5 = 1)
    (hBackR : carry (nextColumns (nextColumns u L) L) (L-5) = 0)
    (hRange : u 5 = 6 ∨ u 5 = 7) :
    let v := nextColumns u L
    let r := nextColumns v L
    let g := nextColumns r L
    HighSixteenSixthEquations (u 5) (v 5) (r 5) (g 5)
      (carry u (L-6)) (carry v (L-6)) (carry r (L-6)) ∧
    HighSixteenSixthProfiles (u 5) (v 5) (r 5) (g 5)
      (carry u (L-6)) (carry v (L-6)) (carry r (L-6)) ∧
    carry u 6 = 0 ∧ carry v 6 = 1 ∧
    carry u (L-5) = 0 ∧ carry v (L-5) = 1 := by
  let v := nextColumns u L
  let r := nextColumns v L
  let g := nextColumns r L
  have hcV' : carry v L = 0 := hcV
  have hcR' : carry r L = 0 := hcR
  have hLowV' : carry v 5 = 0 := hLowV
  have hLowR' : carry r 5 = 1 := hLowR
  have hBackR' : carry r (L-5) = 0 := hBackR
  have hv : Admissible L v := by
    simpa only [nextWidth,hcU,if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth,hcV',if_true] using admissible_next v L hv
  have hi : 5 < L := by omega
  have hx := carry_bounded u L hu.2.2.1 (L-6) (Nat.sub_le L 6)
  have hy := carry_bounded v L hv.2.2.1 (L-6) (Nat.sub_le L 6)
  have hz := carry_bounded r L hr.2.2.1 (L-6) (Nat.sub_le L 6)
  have hR : 0 = (r 5+carry r (L-6))/10 := by
    have hh := (folded_carry_transition r L 5 hi hr.2.2.2.1).2
    simpa only [Nat.sub_sub,Nat.reduceAdd,hBackR'] using hh
  have hUV : v 5 = (u 5+1)%10 + (u 5+carry u (L-6))%10 := by
    have hh := folded_emission_no_overflow u L 5 hi hu.2.2.2.1 hcU
    simpa only [Nat.sub_sub,Nat.reduceAdd,hLowU] using hh
  have hVR : r 5 = (v 5)%10 + (v 5+carry v (L-6))%10 := by
    have hh := folded_emission_no_overflow v L 5 hi hv.2.2.2.1 hcV'
    simpa only [Nat.sub_sub,Nat.reduceAdd,hLowV',Nat.add_zero] using hh
  have hRG : g 5 = (r 5+1)%10 + (r 5+carry r (L-6))%10 := by
    have hh := folded_emission_no_overflow r L 5 hi hr.2.2.2.1 hcR'
    simpa only [Nat.sub_sub,Nat.reduceAdd,hLowR'] using hh
  have hEq : HighSixteenSixthEquations (u 5) (v 5) (r 5) (g 5)
      (carry u (L-6)) (carry v (L-6)) (carry r (L-6)) :=
    ⟨hx,hy,hz,hRange,hR,hUV,hVR,hRG⟩
  have hSelected := high_sixteen_sixth_profiles
    (u 5) (v 5) (r 5) (g 5) (carry u (L-6)) (carry v (L-6)) (carry r (L-6)) hEq
  have hU5 : u 5 = 6 := hSelected.2.1
  have hVRange : v 5 = 13 ∨ v 5 = 14 := by
    rcases hSelected.2.2 with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact Or.inl h1.1
    · exact Or.inl h2.1
    · exact Or.inl h3.1
    · exact Or.inl h4.1
    · exact Or.inr h5.1
    · exact Or.inr h6.1
    · exact Or.inr h7.1
  have hLowU6 : carry u 6 = 0 := by
    change (u 5+carry u 5)/10 = 0
    rw [hU5,hLowU]
  have hLowV6 : carry v 6 = 1 := by
    change (v 5+carry v 5)/10 = 1
    exact teen_sum_div_ten (v 5) (carry v 5) hVRange
      (by simpa only [hLowV'] using (Nat.zero_le 1))
  have hBackU5 : carry u (L-5) = 0 := by
    have hh := (folded_carry_transition u L 5 hi hu.2.2.2.1).2
    calc
      carry u (L-5) = (u 5+carry u (L-6))/10 := by
        simpa only [Nat.sub_sub,Nat.reduceAdd] using hh
      _ = 0 := six_sum_div_ten (u 5) (carry u (L-6)) hU5 hx
  have hBackV5 : carry v (L-5) = 1 := by
    have hh := (folded_carry_transition v L 5 hi hv.2.2.2.1).2
    calc
      carry v (L-5) = (v 5+carry v (L-6))/10 := by
        simpa only [Nat.sub_sub,Nat.reduceAdd] using hh
      _ = 1 := teen_sum_div_ten (v 5) (carry v (L-6)) hVRange hy
  exact ⟨hSelected.1,hSelected.2,hLowU6,hLowV6,hBackU5,hBackV5⟩

#print axioms high_sixteen_sixth_profiles
#print axioms physical_high_sixteen_sixth_residual
end P196.Direct196Nongrowth.Earlier000HighSixteenSixthResidual
