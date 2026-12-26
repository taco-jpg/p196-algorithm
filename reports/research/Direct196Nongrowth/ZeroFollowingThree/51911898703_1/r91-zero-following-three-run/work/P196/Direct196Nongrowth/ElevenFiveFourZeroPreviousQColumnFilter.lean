import P196.Foundations.LychrelDigitSums

/-! A necessary ten-value Q-column cover from the same actual Q/S/Z/W rows. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem back_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) :
    carry q (L-i) = (q i + carry q (L-(i+1))) / 10 := by
  have he := (folded_carry_transition q L i hi hq.2.2.2.1).2
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he


private theorem growth_identity (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hg : carry q N = 1)
    (hi0 : 0 < i) (hi : i < N) :
    nextColumns q N i + 10 * carry q (N-(i-1)) =
      output q i + q (i-1) + carry q (N-i) := by
  have he := next_column_overflow_interior q N i hi0 hi hq.2.2.2.1 hg
  have hc := column_equation q i
  have hind : N-i+1 = N-(i-1) := by omega
  rw [hind] at he
  omega

private theorem nongrowth_equation (q : Nat → Nat) (L i : Nat)
    (hq : Admissible L q) (hi : i < L) (hg : carry q L = 0) :
    nextColumns q L i + 10*(carry q (i+1)+carry q (L-i)) =
      2*q i+carry q i+carry q (L-(i+1)) := by
  have he := next_column_no_overflow q L i hi hq.2.2.2.1 hg
  have hind : L-1-i = L-(i+1) := by omega
  simpa only [hind] using he

private theorem zero_previous_growth_bad_image
    (x s xi : Nat) (hxi : xi≤1)
    (hx : x=3 ∨ x=8 ∨ x=12)
    (hs : s=x%10+(x+xi)/10) :
    s=3 ∨ s=8 := by
  rcases hx with rfl | rfl | rfl
  · have hd : (3+xi)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hd] at hs
    exact Or.inl (by omega)
  · have hd : (8+xi)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hd] at hs
    exact Or.inr (by omega)
  · have hd : (12+xi)/10=1 := by omega
    rw [hd] at hs
    exact Or.inl (by omega)

private theorem s_three_or_eight_forces_large_w
    (s z w beta zeta ds bs dz bz : Nat)
    (hs : s=3 ∨ s=8) (hbeta : beta≤1) (hzeta : zeta≤1)
    (hds : ds=s/10) (hbs : bs=(s+beta)/10)
    (hz : z+10*(ds+bs)=2*s+beta)
    (hdz : dz=(z+1)/10) (hbz : bz=(z+zeta)/10)
    (hw : w+10*(dz+bz)=2*z+1+zeta) :
    13≤w := by
  rcases hs with rfl | rfl
  · have hdsZero : ds=0 := by omega
    have hbsZero : bs=0 := by
      rw [hbs]
      exact Nat.div_eq_of_lt (by omega)
    have hzRange : 6≤z ∧ z≤7 := by omega
    have hdzZero : dz=0 := by
      rw [hdz]
      exact Nat.div_eq_of_lt (by omega)
    have hbzZero : bz=0 := by
      rw [hbz]
      exact Nat.div_eq_of_lt (by omega)
    omega
  · have hdsZero : ds=0 := by omega
    have hbsZero : bs=0 := by
      rw [hbs]
      exact Nat.div_eq_of_lt (by omega)
    have hzRange : 16≤z ∧ z≤17 := by omega
    have hdzOne : dz=1 := by
      rw [hdz]
      omega
    have hbzOne : bz=1 := by
      rw [hbz]
      omega
    omega

private theorem ten_values_of_bound_and_exclusions
    (x : Nat) (hx : x≤12) (hnot : ¬(x=3 ∨ x=8 ∨ x=12)) :
    x=0 ∨ x=1 ∨ x=2 ∨ x=4 ∨ x=5 ∨
      x=6 ∨ x=7 ∨ x=9 ∨ x=10 ∨ x=11 := by
  omega

theorem physical_zero_previous_q_column_filter
    (q : Nat → Nat) (L r : Nat)
    (hq : Admissible L q) (hr0 : 0<r) (hrL : r<L)
    (hQg : carry q L=1)
    (hS0 : carry (nextColumns q L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hPrevious : q (r-1)=0) (hQL : carry q r=0)
    (hPreviousBack : carry q (L-(r-1))=0)
    (hSL : carry (nextColumns q L) r=0)
    (hZL : carry (nextColumns (nextColumns q L) (L+1)) r=1)
    (hQBound : q r≤12)
    (hSmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) r≤9) :
    q r=0 ∨ q r=1 ∨ q r=2 ∨ q r=4 ∨ q r=5 ∨
      q r=6 ∨ q r=7 ∨ q r=9 ∨ q r=10 ∨ q r=11 := by
  let S := nextColumns q L
  let Z := nextColumns S (L+1)
  let W := nextColumns Z (L+1)
  let xi := carry q (L-(r+1))
  let beta := carry S (L+1-(r+1))
  let zeta := carry Z (L+1-(r+1))
  change carry S (L+1)=0 at hS0
  change carry Z (L+1)=0 at hZ0
  change carry S r=0 at hSL
  change carry Z r=1 at hZL
  change W r≤9 at hSmall
  have hrS : r<L+1 := by omega
  have hSAdm : Admissible (L+1) S := by
    simpa [nextWidth,hQg] using NormalizationBridge.admissible_next q L hq
  have hZAdm : Admissible (L+1) Z := by
    simpa [nextWidth,hS0] using NormalizationBridge.admissible_next S (L+1) hSAdm
  have hXi : xi≤1 :=
    carry_bounded q L hq.2.2.1 (L-(r+1)) (Nat.sub_le L (r+1))
  have hBeta : beta≤1 :=
    carry_bounded S (L+1) hSAdm.2.2.1 (L+1-(r+1)) (Nat.sub_le (L+1) (r+1))
  have hZeta : zeta≤1 :=
    carry_bounded Z (L+1) hZAdm.2.2.1 (L+1-(r+1)) (Nat.sub_le (L+1) (r+1))
  have hQBack := back_equation q L r hq hrL
  change carry q (L-r)=(q r+xi)/10 at hQBack
  have hQOutputEq : output q r=q r%10 := by
    simp only [output,hQL,Nat.add_zero]
  have hGrowth := growth_identity q L r hq hQg hr0 hrL
  change S r+10*carry q (L-(r-1))=output q r+q (r-1)+carry q (L-r) at hGrowth
  have hSFormula : S r=q r%10+(q r+xi)/10 := by
    simpa only [hPreviousBack,hPrevious,Nat.mul_zero,Nat.add_zero,hQOutputEq,hQBack] using hGrowth
  have hSLowNext : carry S (r+1)=S r/10 := by
    change (S r+carry S r)/10=S r/10
    rw [hSL,Nat.add_zero]
  have hSBack := back_equation S (L+1) r hSAdm hrS
  change carry S (L+1-r)=(S r+beta)/10 at hSBack
  have hZBalance :
      Z r+10*(carry S (r+1)+carry S (L+1-r))=2*S r+beta := by
    have he := nongrowth_equation S (L+1) r hSAdm hrS hS0
    change Z r+10*(carry S (r+1)+carry S (L+1-r))=2*S r+carry S r+beta at he
    simpa only [hSL,Nat.add_zero] using he
  have hZLowNext : carry Z (r+1)=(Z r+1)/10 := by
    change (Z r+carry Z r)/10=(Z r+1)/10
    rw [hZL]
  have hZBack := back_equation Z (L+1) r hZAdm hrS
  change carry Z (L+1-r)=(Z r+zeta)/10 at hZBack
  have hWBalance :
      W r+10*(carry Z (r+1)+carry Z (L+1-r))=2*Z r+1+zeta := by
    have he := nongrowth_equation Z (L+1) r hZAdm hrS hZ0
    change W r+10*(carry Z (r+1)+carry Z (L+1-r))=2*Z r+carry Z r+zeta at he
    simpa only [hZL] using he
  have hNot : ¬(q r=3 ∨ q r=8 ∨ q r=12) := by
    intro hBad
    have hSBad := zero_previous_growth_bad_image (q r) (S r) xi hXi hBad hSFormula
    have hWLarge := s_three_or_eight_forces_large_w
      (S r) (Z r) (W r) beta zeta
      (carry S (r+1)) (carry S (L+1-r)) (carry Z (r+1)) (carry Z (L+1-r))
      hSBad hBeta hZeta hSLowNext hSBack hZBalance hZLowNext hZBack hWBalance
    exact (by decide : ¬((13 : Nat)≤9)) (Nat.le_trans hWLarge hSmall)
  exact ten_values_of_bound_and_exclusions (q r) hQBound hNot

end P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter

#print axioms P196.Direct196Nongrowth.ElevenFiveFourZeroPreviousQColumnFilter.physical_zero_previous_q_column_filter
