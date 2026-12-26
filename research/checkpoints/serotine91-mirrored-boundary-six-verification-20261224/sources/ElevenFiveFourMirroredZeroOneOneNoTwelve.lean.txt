import P196.Direct196Nongrowth.ElevenFiveFourMirroredPairedFirstExit
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTwelve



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

private theorem matched_frame_balance
    (x value base c alpha beta digit low : Nat)
    (hValue : value=base+c)
    (hGrowth : value+10*alpha=digit+(base+9*alpha)+beta)
    (hColumn : digit+10*low=x+alpha) :
    x+beta=c+10*low := by
  omega

private theorem matched_e_step
    (e : Nat → Nat) (E i base c : Nat)
    (he : Admissible E e) (hi0 : 0<i) (hi : i<E)
    (heg : carry e E=1) (hc0 : 1≤c) (hc8 : c≤8)
    (hPrevious : e (i-1)=base+9*carry e (E-(i-1)))
    (hLow : carry e i=carry e (E-(i-1)))
    (hNext : nextColumns e E i=base+c) :
    e i=c+9*carry e (E-i) ∧ carry e (i+1)=carry e (E-i) := by
  have hAlpha : carry e (E-(i-1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i-1)) (Nat.sub_le _ _)
  have hDelta : carry e (E-(i+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(i+1)) (Nat.sub_le _ _)
  have hGrowth := growth_identity e E i he heg hi0 hi
  rw [hNext,hPrevious] at hGrowth
  have hColumn := column_equation e i
  rw [hLow] at hColumn
  have hBalance := matched_frame_balance (e i) (base+c) base c
    (carry e (E-(i-1))) (carry e (E-i)) (output e i) (carry e (i+1))
    rfl hGrowth hColumn
  have hBack := back_equation e E i he hi
  have hLowEquation : carry e (i+1)=(e i+carry e (E-(i-1)))/10 := by
    change (e i+carry e i)/10=(e i+carry e (E-(i-1)))/10
    rw [hLow]
  exact incoming_a_base (e i) (carry e (E-(i-1)))
    (carry e (E-(i+1))) (carry e (E-i)) (carry e (i+1)) c
    (he.2.2.1 i hi) hAlpha hDelta hc0 hc8 hBack hLowEquation hBalance

private theorem zero_cut_upper (v b : Nat)
    (hCut : 0=(v+b)/10) : v≤9 := by
  omega

private theorem zero_cut_nine_bit (b : Nat)
    (hCut : 0=(9+b)/10) : b=0 := by
  omega

private theorem actual_two_equations
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0) :
    let T := nextColumns u L
    let R := nextColumns T L
    let eta := carry u (L-(i+1))
    let theta := carry T (L-(i+1))
    let phi := carry R (L-(i+1))
    eta≤1 ∧ theta≤1 ∧
    carry u (L-i)=(u i+eta)/10 ∧
    carry T (L-i)=(T i+theta)/10 ∧
    carry R (L-i)=(R i+phi)/10 ∧
    T i=(u i+carry u i)%10+(u i+eta)%10 ∧
    R i=(T i+carry T i)%10+(T i+theta)%10 := by
  let T := nextColumns u L
  let R := nextColumns T L
  have hTNG : carry T L=0 := hT0
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta := carry_bounded u L hu.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hTheta := carry_bounded T L hTAdm.2.2.1 (L-(i+1)) (Nat.sub_le L (i+1))
  have hUB := back_equation u L i hu hi
  have hTB := back_equation T L i hTAdm hi
  have hRB := back_equation R L i hRAdm hi
  have hIndex : L-1-i=L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  rw [hIndex] at hTF hRF
  exact ⟨hEta,hTheta,hUB,hTB,hRB,hTF,hRF⟩

private theorem one_zero_zero_backs_upper_one
    (x t r eta theta phi : Nat)
    (hUB : 0=(x+eta)/10)
    (hTB : 0=(t+theta)/10)
    (hRB : 0=(r+phi)/10)
    (hT : t=(x+1)%10+(x+eta)%10)
    (hR : r=t%10+(t+theta)%10) :
    x≤1 := by
  have hXEta : x+eta<10 := by omega
  have hTTheta : t+theta<10 := by omega
  have hTMod : t%10=t := Nat.mod_eq_of_lt (by omega)
  have hTBackMod : (t+theta)%10=t+theta := Nat.mod_eq_of_lt hTTheta
  rw [hTMod,hTBackMod] at hR
  have hRUpper : r≤9 := zero_cut_upper r phi hRB
  have hTUpper : t≤4 := by omega
  by_cases hNine : x=9
  · have hEtaZero : eta=0 := by omega
    have hTNine : t=9 := by
      simpa only [hNine,hEtaZero] using hT
    omega
  · have hXEight : x≤8 := by omega
    have hXLowMod : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
    have hXBackMod : (x+eta)%10=x+eta := Nat.mod_eq_of_lt hXEta
    rw [hXLowMod,hXBackMod] at hT
    omega

private theorem zero_one_one_twelve_seed
    (t r eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1)
    (hRB : 0=(r+phi)/10)
    (hT : t=12%10+(12+eta)%10)
    (hR : r=(t+1)%10+(t+theta)%10) :
    t=4 ∧ r=9 ∧ eta=0 ∧ theta=0 ∧ phi=0 := by
  have hDiv : (12+eta)/10=1 := by omega
  have hMod := Nat.mod_add_div (12+eta) 10
  rw [hDiv] at hMod
  change t=2+(12+eta)%10 at hT
  have hTValue : t=4+eta := by omega
  have hTLowMod : (t+1)%10=t+1 := Nat.mod_eq_of_lt (by omega)
  have hTBackMod : (t+theta)%10=t+theta := Nat.mod_eq_of_lt (by omega)
  rw [hTLowMod,hTBackMod] at hR
  have hRUpper : r≤9 := zero_cut_upper r phi hRB
  have hEtaZero : eta=0 := by omega
  have hThetaZero : theta=0 := by omega
  have hTFour : t=4 := by omega
  have hRNine : r=9 := by omega
  have hPhiZero : phi=0 :=
    zero_cut_nine_bit phi (by simpa only [hRNine] using hRB)
  exact ⟨hTFour,hRNine,hEtaZero,hThetaZero,hPhiZero⟩

private theorem growing_four_lower_three
    (value digit alpha beta : Nat) (hAlpha : alpha≤1)
    (hGrowth : value+10*alpha=digit+(4+9*alpha)+beta) :
    3≤value := by
  omega

theorem actual_one_zero_zero_backs_upper_one
    (u : Nat → Nat) (L i : Nat)
    (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hUL : carry u i=1) (hUB : carry u (L-i)=0)
    (hTL : carry (nextColumns u L) i=0)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0) :
    u i≤1 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  obtain ⟨_hEta,_hTheta,hUBEq,hTBEq,hRBEq,hTF,hRF⟩ :=
    actual_two_equations u L i hu hi hU0 hT0
  change carry u (L-i)=(u i+eta)/10 at hUBEq
  change carry T (L-i)=(T i+theta)/10 at hTBEq
  change carry R (L-i)=(R i+phi)/10 at hRBEq
  change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF
  change R i=(T i+carry T i)%10+(T i+theta)%10 at hRF
  have hTLow : carry T i=0 := hTL
  have hTBack : carry T (L-i)=0 := hTB
  have hRBack : carry R (L-i)=0 := hRB
  rw [hUB] at hUBEq
  rw [hTBack] at hTBEq
  rw [hRBack] at hRBEq
  rw [hUL] at hTF
  rw [hTLow,Nat.add_zero] at hRF
  exact one_zero_zero_backs_upper_one (u i) (T i) (R i)
    eta theta phi hUBEq hTBEq hRBEq hTF hRF

theorem physical_eight_seventeen_zero_one_one_not_twelve
    (e u : Nat → Nat) (E L i : Nat)
    (he : Admissible E e) (hu : Admissible L u)
    (hEL : L=E+1) (heg : carry e E=1)
    (heu : ∀ j, j<L → nextColumns e E j=u j)
    (hi0 : 0<i) (hiE : i<E)
    (hPrevious : e (i-1)=8+9*carry e (E-(i-1)))
    (hELow : carry e i=carry e (E-(i-1)))
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hUL : carry u i=0) (hUB : carry u (L-i)=1)
    (hTL : carry (nextColumns u L) i=1)
    (hTB : carry (nextColumns u L) (L-i)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hTTwo : carry (nextColumns u L) 2=1) :
    u i≠12 := by
  intro hTwelve
  let T := nextColumns u L
  let R := nextColumns T L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  have hiL : i<L := by omega
  have hRoom : i+1<E :=
    ElevenFiveFourMirroredPairedFirstExit.mirrored_pair_frontier_room
      u E L i hu hEL hiL hU0 hUL hUB hTB hTTwo
  have hNextL : i+1<L := by omega
  obtain ⟨hEta,hTheta,_hUBEq,_hTBEq,hRBEq,hTF,hRF⟩ :=
    actual_two_equations u L i hu hiL hU0 hT0
  change carry R (L-i)=(R i+phi)/10 at hRBEq
  change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF
  change R i=(T i+carry T i)%10+(T i+theta)%10 at hRF
  have hTLow : carry T i=1 := hTL
  have hRBack : carry R (L-i)=0 := hRB
  rw [hRBack] at hRBEq
  rw [hUL,Nat.add_zero,hTwelve] at hTF
  rw [hTLow] at hRF
  have hSeed := zero_one_one_twelve_seed (T i) (R i) eta theta phi
    hEta hTheta hRBEq hTF hRF
  have hUNextLow : carry u (i+1)=1 := by
    change (u i+carry u i)/10=1
    rw [hTwelve,hUL]
  have hTNextLow : carry T (i+1)=0 := by
    change (T i+carry T i)/10=0
    rw [hSeed.1,hTLow]
  have hUNextBack : carry u (L-(i+1))=0 := hSeed.2.2.1
  have hTNextBack : carry T (L-(i+1))=0 := hSeed.2.2.2.1
  have hRNextBack : carry R (L-(i+1))=0 := hSeed.2.2.2.2
  have hUpper := actual_one_zero_zero_backs_upper_one
    u L (i+1) hu hNextL hU0 hT0
    hUNextLow hUNextBack hTNextLow hTNextBack hRNextBack
  have hCurrentOutput : nextColumns e E i=8+4 := by
    rw [heu i hiL,hTwelve]
  have hMatched := matched_e_step e E i 8 4 he hi0 hiE heg
    (by decide) (by decide) hPrevious hELow hCurrentOutput
  have hBackBound : carry e (E-i)≤1 :=
    carry_bounded e E he.2.2.1 (E-i) (Nat.sub_le _ _)
  have hPredIndex : (i+1)-1=i := by omega
  have hGrowthNext := growth_identity e E (i+1) he heg (by omega) hRoom
  rw [hPredIndex,heu (i+1) hNextL,hMatched.1] at hGrowthNext
  have hLower := growing_four_lower_three (u (i+1)) (output e (i+1))
    (carry e (E-i)) (carry e (E-(i+1))) hBackBound hGrowthNext
  omega

#print axioms actual_one_zero_zero_backs_upper_one
#print axioms physical_eight_seventeen_zero_one_one_not_twelve

end P196.Direct196Nongrowth.ElevenFiveFourMirroredZeroOneOneNoTwelve
