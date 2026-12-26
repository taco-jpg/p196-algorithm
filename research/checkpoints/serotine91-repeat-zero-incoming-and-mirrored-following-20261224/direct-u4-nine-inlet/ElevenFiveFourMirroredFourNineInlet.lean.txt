import P196.Direct196Nongrowth.ElevenFiveFourMirroredInletCore

/-! The U=11 boundary is excluded using actual low010/back101 carries.
The existing public inlet supplies the all9 point after the bound is reduced to10.
The incoming endpoint retains both SAME-E aliases8 and17; no complete A-frame recurrence is asserted. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet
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

private theorem incoming_a_base (a alpha delta back lowNext c : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hC0 : 1≤c) (hC8 : c≤8)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back=c+10*lowNext) :
    a=c+9*back ∧ lowNext=back := by
  by_cases hSmall : a≤8
  · have hBDiv : (a+delta)/10=0 := Nat.div_eq_of_lt (by omega)
    have hLDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
    rw [hBDiv] at hBack
    rw [hLDiv] at hLow
    omega
  · by_cases hNine : a=9
    · have hBackBound : back≤1 := by omega
      have hLowBound : lowNext≤1 := by omega
      omega
    · have hBDiv : (a+delta)/10=1 := by
        clear hBalance
        omega
      have hLDiv : (a+alpha)/10=1 := by
        clear hBalance
        omega
      rw [hBDiv] at hBack
      rw [hLDiv] at hLow
      omega

private theorem eleven_input_impossible (t r eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hT : t=11%10+(11+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10)
    (hBack : 1=(r+phi)/10) : False := by
  have hQuotient : (11+eta)/10=1 := by omega
  have hRemainder := Nat.mod_add_div (11+eta) 10
  rw [hQuotient] at hRemainder
  have hModulo : (11+eta)%10=1+eta := by omega
  have hEleven : 11%10=1 := rfl
  rw [hEleven,hModulo] at hT
  have hTUpper : t≤3 := by omega
  have hFirst : t+1<10 := by omega
  have hSecond : t+theta<10 := by omega
  rw [Nat.mod_eq_of_lt hFirst,Nat.mod_eq_of_lt hSecond] at hR
  have hRUpper : r≤8 := by omega
  have hFinal : (r+phi)/10=0 := Nat.div_eq_of_lt (by omega)
  rw [hFinal] at hBack
  omega

theorem actual_reflected_one_upper_eleven
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hULow : carry u i=0) (hUBack : carry u (L-i)=1)
    (hTLow : carry (nextColumns u L) i=1)
    (hTBack : carry (nextColumns u L) (L-i)=0)
    (hRLow : carry (nextColumns (nextColumns u L) L) i=0)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hUpper : u i≤11) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧
    carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 := by
  let T := nextColumns u L
  let R := nextColumns T L
  have hTNG : carry T L=0 := hT0
  have hTL : carry T i=1 := hTLow
  have hRB : carry R (L-i)=1 := hRBack
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hNotEleven : u i≠11 := by
    intro hEleven
    let eta := carry u (L-(i+1))
    let theta := carry T (L-(i+1))
    let phi := carry R (L-(i+1))
    have hEta : eta≤1 := carry_bounded u L hu.2.2.1
      (L-(i+1)) (Nat.sub_le L (i+1))
    have hTheta : theta≤1 := carry_bounded T L hTAdm.2.2.1
      (L-(i+1)) (Nat.sub_le L (i+1))
    have hPhi : phi≤1 := carry_bounded R L hRAdm.2.2.1
      (L-(i+1)) (Nat.sub_le L (i+1))
    have hind : L-1-i=L-(i+1) := by omega
    have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
    have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
    rw [hind] at hTF hRF
    change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF
    change R i=(T i+carry T i)%10+(T i+theta)%10 at hRF
    rw [hULow,Nat.add_zero,hEleven] at hTF
    rw [hTL] at hRF
    have hRBEquation := back_equation R L i hRAdm hi
    rw [hRB] at hRBEquation
    change 1=(R i+phi)/10 at hRBEquation
    exact eleven_input_impossible (T i) (R i) eta theta phi
      hEta hTheta hPhi hTF hRF hRBEquation
  have hUpperTen : u i≤10 := by omega
  exact ElevenFiveFourMirroredInletCore.actual_reflected_one_small_inlet
    u L i hu hi hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hUpperTen

theorem physical_one_ten_incoming_nine
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hLE : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hiE : i<E)
    (hEPrevious : e (i-1)=1+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hULow : carry u i=0) (hUBack : carry u (L-i)=1)
    (hTLow : carry (nextColumns u L) i=1)
    (hTBack : carry (nextColumns u L) (L-i)=0)
    (hRLow : carry (nextColumns (nextColumns u L) L) i=0)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=1) :
    (    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry u (L-(i+1))=1 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧
    carry u (i+1)=0 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0) ∧
    carry e (E-(i-1))≤1 ∧ carry e (E-i)≤1 ∧
    carry e (E-(i+1))≤1 ∧ carry e (i+1)≤1 ∧
    u i+carry e (E-(i-1))=output e i+1+carry e (E-i) ∧
    e i+carry e (E-i)=8+10*carry e (i+1) ∧
    e i=8+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) ∧
    ((e i=8 ∧ carry e (E-i)=0 ∧ carry e (i+1)=0) ∨
      (e i=17 ∧ carry e (E-i)=1 ∧ carry e (i+1)=1)) := by
  have hiL : i<L := by omega
  have hEAt : nextColumns e E i=u i := heu i hiL
  have hPreviousBound : carry e (E-(i-1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le E (i-1))
  have hBackBound : carry e (E-i)≤1 :=
    carry_bounded e E he.2.2.1 (E-i) (Nat.sub_le E i)
  have hInnerBound : carry e (E-(i+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le E (i+1))
  have hLowBound : carry e (i+1)≤1 :=
    carry_bounded e E he.2.2.1 (i+1) (by omega)
  have hOutputBound : output e i≤9 := output_bounded e i
  have hGrowth := growth_identity e E i he heg hi0 hiE
  rw [hEAt,hEPrevious] at hGrowth
  have hUIdentity :
      u i+carry e (E-(i-1))=output e i+1+carry e (E-i) := by omega
  have hUpper : u i≤11 := by omega
  have hPoint := actual_reflected_one_upper_eleven u L i hu hiL
    hU0 hT0 hR0 hULow hUBack hTLow hTBack hRLow hRBack hUpper
  have hUNine : u i=9 := hPoint.1
  have hColumn := column_equation e i
  rw [hELow] at hColumn
  have hBalance : e i+carry e (E-i)=8+10*carry e (i+1) := by omega
  have hBack := back_equation e E i he hiE
  have hLow : carry e (i+1)=(e i+carry e (E-(i-1)))/10 := by
    change (e i+carry e i)/10=(e i+carry e (E-(i-1)))/10
    rw [hELow]
  have hRefinement := incoming_a_base (e i) (carry e (E-(i-1)))
    (carry e (E-(i+1))) (carry e (E-i)) (carry e (i+1)) 8
    (he.2.2.1 i hiE) hPreviousBound hInnerBound (by omega) (by omega)
    hBack hLow hBalance
  have hCases :
      (e i=8 ∧ carry e (E-i)=0 ∧ carry e (i+1)=0) ∨
      (e i=17 ∧ carry e (E-i)=1 ∧ carry e (i+1)=1) := by
    by_cases hZero : carry e (E-i)=0
    · exact Or.inl ⟨by omega,hZero,by omega⟩
    · have hOne : carry e (E-i)=1 := by omega
      exact Or.inr ⟨by omega,hOne,by omega⟩
  exact ⟨hPoint,hPreviousBound,hBackBound,hInnerBound,hLowBound,hUIdentity,
    hBalance,hRefinement.1,hRefinement.2,hCases⟩

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet.actual_reflected_one_upper_eleven
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet.physical_one_ten_incoming_nine

end P196.Direct196Nongrowth.ElevenFiveFourMirroredFourNineInlet
