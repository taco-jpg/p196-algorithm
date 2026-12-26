import P196.Foundations.LychrelDigitSums

/-! A bounded SAME-row advance from the p14 mirrored family. The first endpoint
uses actual low (1,1,0), reflected (0,0,1), and lower bound eight. The second
retains both incoming A aliases through E8 then E10. No uniform run is asserted. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance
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

private theorem zero_cut_upper (v b : Nat)
    (hCut : 0=(v+b)/10) : v≤9 := by
  omega

private theorem zero_cut_nine_bit (b : Nat)
    (hCut : 0=(9+b)/10) : b=0 := by
  omega

private theorem one_cut_nine_bit (b : Nat)
    (hb : b≤1) (hCut : 1=(9+b)/10) : b=1 := by
  omega

private theorem lower_eight_scalar (x y z q eta theta phi : Nat)
    (hLower : 8≤x) (hEta : eta≤1) (hPhi : phi≤1)
    (hXBack : 0=(x+eta)/10) (hYBack : 0=(y+theta)/10)
    (hZBack : 1=(z+phi)/10)
    (hY : y=(x+1)%10+(x+eta)%10)
    (hZ : z=(y+1)%10+(y+theta)%10)
    (hQ : q=z%10+(z+phi)%10) :
    x=9 ∧ y=9 ∧ z=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 := by
  have hXUpper := zero_cut_upper x eta hXBack
  have hYUpper := zero_cut_upper y theta hYBack
  have hXNine : x=9 := by
    by_cases hNine : x=9
    · exact hNine
    · have hEight : x=8 := by omega
      have hYEquation := hY
      rw [hEight] at hYEquation
      change y=9+(8+eta)%10 at hYEquation
      have hMod : (8+eta)%10=8+eta := Nat.mod_eq_of_lt (by omega)
      rw [hMod] at hYEquation
      omega
  have hXCut := hXBack
  rw [hXNine] at hXCut
  have hEtaZero := zero_cut_nine_bit eta hXCut
  have hYNine : y=9 := by
    rw [hXNine,hEtaZero] at hY
    exact hY
  have hYCut := hYBack
  rw [hYNine] at hYCut
  have hThetaZero := zero_cut_nine_bit theta hYCut
  have hZNine : z=9 := by
    rw [hYNine,hThetaZero] at hZ
    exact hZ
  have hZCut := hZBack
  rw [hZNine] at hZCut
  have hPhiOne := one_cut_nine_bit phi hPhi hZCut
  have hQNine : q=9 := by
    rw [hZNine,hPhiOne] at hQ
    exact hQ
  exact ⟨hXNine,hYNine,hZNine,hQNine,hEtaZero,hThetaZero,hPhiOne⟩


private theorem fourteen_seed_scalar (y z q eta theta phi : Nat)
    (hEta : eta≤1) (hPhi : phi≤1)
    (hYBack : 0=(y+theta)/10) (hZBack : 1=(z+phi)/10)
    (hY : y=5+(14+eta)%10)
    (hZ : z=(y+1)%10+(y+theta)%10)
    (hQ : q=z%10+(z+phi)%10) :
    y=9 ∧ z=9 ∧ q=9 ∧ eta=0 ∧ theta=0 ∧ phi=1 := by
  have hYUpper := zero_cut_upper y theta hYBack
  have hDiv : (14+eta)/10=1 := by omega
  have hRemainder := Nat.mod_add_div (14+eta) 10
  rw [hDiv] at hRemainder
  have hEtaZero : eta=0 := by omega
  have hYNine : y=9 := by
    rw [hEtaZero] at hY
    exact hY
  have hYCut := hYBack
  rw [hYNine] at hYCut
  have hThetaZero := zero_cut_nine_bit theta hYCut
  have hZNine : z=9 := by
    rw [hYNine,hThetaZero] at hZ
    exact hZ
  have hZCut := hZBack
  rw [hZNine] at hZCut
  have hPhiOne := one_cut_nine_bit phi hPhi hZCut
  have hQNine : q=9 := by
    rw [hZNine,hPhiOne] at hQ
    exact hQ
  exact ⟨hYNine,hZNine,hQNine,hEtaZero,hThetaZero,hPhiOne⟩

private theorem incoming_digit_cases (e epsilon c : Nat)
    (he : e≤18) (hEpsilon : epsilon≤1) (hC : c≤8)
    (hEquation : c=e%10+(e+epsilon)/10) : e=c ∨ e=c+9 := by
  by_cases hSmall : e≤8
  · have hDiv : (e+epsilon)/10=0 := Nat.div_eq_of_lt (by omega)
    have hMod : e%10=e := Nat.mod_eq_of_lt (by omega)
    rw [hDiv,hMod] at hEquation
    exact Or.inl (by omega)
  · by_cases hNine : e=9
    · rw [hNine] at hEquation
      omega
    · have hDiv : (e+epsilon)/10=1 := by
        clear hEquation
        omega
      have hEDiv : e/10=1 := by
        clear hEquation
        omega
      have hRemainder := Nat.mod_add_div e 10
      rw [hEDiv] at hRemainder
      rw [hDiv] at hEquation
      exact Or.inr (by omega)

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

theorem physical_low_one_one_zero_lower_eight
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hULow : carry u i=1) (hUBack : carry u (L-i)=0)
    (hTLow : carry (nextColumns u L) i=1)
    (hTBack : carry (nextColumns u L) (L-i)=0)
    (hRLow : carry (nextColumns (nextColumns u L) L) i=0)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hLower : 8≤u i) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    u i=9 ∧ T i=9 ∧ R i=9 ∧ Q i=9 ∧
    carry u (L-(i+1))=0 ∧ carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=1 ∧
    carry u (i+1)=1 ∧ carry T (i+1)=1 ∧ carry R (i+1)=0 := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTL : carry T i=1 := hTLow
  have hTB : carry T (L-i)=0 := hTBack
  have hRL : carry R i=0 := hRLow
  have hRB : carry R (L-i)=1 := hRBack
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta≤1 := carry_bounded u L hu.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hPhi : phi≤1 := carry_bounded R L hRAdm.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hUB := back_equation u L i hu hi
  have hTBq := back_equation T L i hTAdm hi
  have hRBq := back_equation R L i hRAdm hi
  rw [hUBack] at hUB
  rw [hTB] at hTBq
  rw [hRB] at hRBq
  change 0=(u i+eta)/10 at hUB
  change 0=(T i+theta)/10 at hTBq
  change 1=(R i+phi)/10 at hRBq
  have hind : L-1-i=L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  rw [hind] at hTF hRF hQF
  change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF
  change R i=(T i+carry T i)%10+(T i+theta)%10 at hRF
  change Q i=(R i+carry R i)%10+(R i+phi)%10 at hQF
  rw [hULow] at hTF
  rw [hTL] at hRF
  rw [hRL,Nat.add_zero] at hQF
  have hProfile := lower_eight_scalar (u i) (T i) (R i) (Q i)
    eta theta phi hLower hEta hPhi hUB hTBq hRBq hTF hRF hQF
  obtain ⟨hUNine,hTNine,hRNine,hQNine,hEtaZero,hThetaZero,hPhiOne⟩ := hProfile
  have hUNext : carry u (i+1)=1 := by
    change (u i+carry u i)/10=1
    rw [hUNine,hULow]
  have hTNext : carry T (i+1)=1 := by
    change (T i+carry T i)/10=1
    rw [hTNine,hTL]
  have hRNext : carry R (i+1)=0 := by
    change (R i+carry R i)/10=0
    rw [hRNine,hRL]
  exact ⟨hUNine,hTNine,hRNine,hQNine,hEtaZero,hThetaZero,hPhiOne,
    hUNext,hTNext,hRNext⟩

theorem physical_mirrored_fourteen_advance
    (a e u : Nat → Nat) (A E L p : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ s, s<E → nextColumns a A s=e s)
    (heu : ∀ s, s<L → nextColumns e E s=u s)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : p+2<A)
    (hEP : e p=6) (hEBP : carry e (E-p)=0)
    (hELQ : carry e (p+1)=0)
    (hAP : a p=3+9*carry a (A-p))
    (hALQ : carry a (p+1)=carry a (A-p))
    (hUL : carry u (p+1)=1) (hUB : carry u (L-(p+1))=1)
    (hTL : carry (nextColumns u L) (p+1)=1)
    (hTB : carry (nextColumns u L) (L-(p+1))=0)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1)
    (hUQ : u (p+1)=14) :
    let q := p+1
    let r := q+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let alpha := carry a (A-p)
    let beta := carry a (A-q)
    let gamma := carry a (A-r)
    u q=14 ∧ T q=9 ∧ R q=9 ∧ Q q=9 ∧
    carry u (L-r)=0 ∧ carry T (L-r)=0 ∧ carry R (L-r)=1 ∧
    carry u r=1 ∧ carry T r=1 ∧ carry R r=0 ∧
    e q=8 ∧ carry e (E-q)=0 ∧ carry e r=0 ∧
    a q=5+9*beta ∧ carry a r=beta ∧ alpha≤1 ∧ beta≤1 ∧
    (a p=3 ∨ a p=12) ∧ (a q=5 ∨ a q=14) ∧
    u r=9 ∧ T r=9 ∧ R r=9 ∧ Q r=9 ∧
    carry u (L-(r+1))=0 ∧ carry T (L-(r+1))=0 ∧ carry R (L-(r+1))=1 ∧
    carry u (r+1)=1 ∧ carry T (r+1)=1 ∧ carry R (r+1)=0 ∧
    e r=10 ∧ carry e (E-r)=1 ∧ carry e (r+1)=1 ∧
    a r=5+9*gamma ∧ carry a (r+1)=gamma ∧ gamma≤1 ∧
    (a r=5 ∨ a r=14) ∧ carry u (L-q)=1 ∧
    carry e q=0 ∧ carry a q=alpha := by
  let q := p+1
  let r := q+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let alpha := carry a (A-p)
  let beta := carry a (A-q)
  let gamma := carry a (A-r)
  let eta := carry u (L-r)
  let theta := carry T (L-r)
  let phi := carry R (L-r)
  have hq0 : 0<q := Nat.zero_lt_succ p
  have hr0 : 0<r := Nat.zero_lt_succ q
  have hqA : q<A := by dsimp [q]; omega
  have hrA : r<A := by dsimp [r,q]; omega
  have hqE : q<E := by omega
  have hrE : r<E := by omega
  have hqL : q<L := by omega
  have hrL : r<L := by omega
  have hqPrevious : q-1=p := Nat.add_sub_cancel p 1
  have hrPrevious : r-1=q := Nat.add_sub_cancel q 1
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hTLow : carry T q=1 := hTL
  have hTBack : carry T (L-q)=0 := hTB
  have hRLow : carry R q=0 := hRL
  have hRBack : carry R (L-q)=1 := hRB
  have hQFourteen : u q=14 := hUQ
  have hEta : eta≤1 := carry_bounded u L hu.2.2.1 (L-r) (Nat.sub_le _ _)
  have hPhi : phi≤1 := carry_bounded R L hRAdm.2.2.1 (L-r) (Nat.sub_le _ _)
  have hTBq := back_equation T L q hTAdm hqL
  have hRBq := back_equation R L q hRAdm hqL
  rw [hTBack] at hTBq
  rw [hRBack] at hRBq
  change 0=(T q+theta)/10 at hTBq
  change 1=(R q+phi)/10 at hRBq
  have hind : L-1-q=L-r := by dsimp [r]; omega
  have hTF := folded_emission_no_overflow u L q hqL hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L q hqL hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L q hqL hRAdm.2.2.2.1 hRNG
  rw [hind] at hTF hRF hQF
  change T q=(u q+carry u q)%10+(u q+eta)%10 at hTF
  change R q=(T q+carry T q)%10+(T q+theta)%10 at hRF
  change Q q=(R q+carry R q)%10+(R q+phi)%10 at hQF
  rw [hQFourteen,hUL] at hTF
  change T q=5+(14+eta)%10 at hTF
  rw [hTLow] at hRF
  rw [hRLow,Nat.add_zero] at hQF
  have hSeed := fourteen_seed_scalar (T q) (R q) (Q q)
    eta theta phi hEta hPhi hTBq hRBq hTF hRF hQF
  obtain ⟨hTQ,hRQ,hQQ,hUBR,hTBR,hRBR⟩ := hSeed
  have hULR : carry u r=1 := by
    change (u q+carry u q)/10=1
    rw [hQFourteen,hUL]
  have hTLR : carry T r=1 := by
    change (T q+carry T q)/10=1
    rw [hTQ,hTLow]
  have hRLR : carry R r=0 := by
    change (R q+carry R q)/10=0
    rw [hRQ,hRLow]
  have hAlpha : alpha≤1 := carry_bounded a A ha.2.2.1 (A-p) (Nat.sub_le _ _)
  have hBeta : beta≤1 := carry_bounded a A ha.2.2.1 (A-q) (Nat.sub_le _ _)
  have hGamma : gamma≤1 := carry_bounded a A ha.2.2.1 (A-r) (Nat.sub_le _ _)
  have hEGrowthQ := growth_identity e E q he heg hq0 hqE
  rw [hqPrevious,heu q hqL,hEP,hEBP] at hEGrowthQ
  have hUIdentityQ : 14=output e q+6+carry e (E-q) := by
    rw [hQFourteen] at hEGrowthQ
    omega
  have hELowQ : carry e q=0 := hELQ
  have hEBackQ := back_equation e E q he hqE
  change carry e (E-q)=(e q+carry e (E-r))/10 at hEBackQ
  have hEInnerQ : carry e (E-r)≤1 :=
    carry_bounded e E he.2.2.1 (E-r) (Nat.sub_le _ _)
  have hEDigitQ : 8=e q%10+(e q+carry e (E-r))/10 := by
    change 14=(e q+carry e q)%10+6+carry e (E-q) at hUIdentityQ
    rw [hELowQ,Nat.add_zero,hEBackQ] at hUIdentityQ
    omega
  have hECasesQ := incoming_digit_cases (e q) (carry e (E-r)) 8
    (he.2.2.1 q hqE) hEInnerQ (by decide) hEDigitQ
  have hAGrowthQ := growth_identity a A q ha hag hq0 hqA
  rw [hqPrevious,hae q hqE,hAP] at hAGrowthQ
  have hAIdentityQ : e q+alpha=output a q+3+beta := by
    change e q+10*alpha=output a q+(3+9*alpha)+beta at hAGrowthQ
    omega
  have hAOutputQ := output_bounded a q
  have hEUpperQ : e q≤13 := by omega
  have hEQ : e q=8 := by rcases hECasesQ with h | h <;> omega
  have hEBQ : carry e (E-q)=0 := by
    rw [hEQ] at hEBackQ
    omega
  have hELR : carry e r=0 := by
    change (e q+carry e q)/10=0
    rw [hEQ,hELowQ]
  have hALowQ : carry a q=alpha := hALQ
  have hAColumnQ := column_equation a q
  rw [hALowQ] at hAColumnQ
  change output a q+10*carry a r=a q+alpha at hAColumnQ
  have hABalanceQ : a q+beta=5+10*carry a r := by omega
  have hABackQ := back_equation a A q ha hqA
  change beta=(a q+carry a (A-r))/10 at hABackQ
  have hAInnerQ : carry a (A-r)≤1 :=
    carry_bounded a A ha.2.2.1 (A-r) (Nat.sub_le _ _)
  have hALowRecurrenceQ : carry a r=(a q+alpha)/10 := by
    change (a q+carry a q)/10=(a q+alpha)/10
    rw [hALowQ]
  obtain ⟨hAQ,hALR⟩ := incoming_a_base (a q) alpha (carry a (A-r))
    beta (carry a r) 5 (ha.2.2.1 q hqA) hAlpha hAInnerQ
    (by decide) (by decide) hABackQ hALowRecurrenceQ hABalanceQ
  have hAPAt : a p=3+9*alpha := hAP
  have hOldA : a p=3 ∨ a p=12 := by omega
  have hAQCases : a q=5 ∨ a q=14 := by omega
  have hEGrowthR := growth_identity e E r he heg hr0 hrE
  rw [hrPrevious,heu r hrL,hEQ,hEBQ] at hEGrowthR
  have hUIdentityR : u r=output e r+8+carry e (E-r) := by omega
  have hLowerR : 8≤u r := by omega
  have hRPoint := physical_low_one_one_zero_lower_eight
    u L r hu hrL hU0 hT0 hR0 hULR hUBR hTLR hTBR hRLR hRBR hLowerR
  obtain ⟨hUR,hTR,hRR,hQR,hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext⟩ := hRPoint
  have hAGrowthR := growth_identity a A r ha hag hr0 hrA
  rw [hrPrevious,hae r hrE,hAQ] at hAGrowthR
  have hAIdentityR : e r+beta=output a r+5+gamma := by
    change e r+10*beta=output a r+(5+9*beta)+gamma at hAGrowthR
    omega
  have hELowerR : 4≤e r := by omega
  have hEBackR := back_equation e E r he hrE
  have hEInnerR : carry e (E-(r+1))≤1 :=
    carry_bounded e E he.2.2.1 (E-(r+1)) (Nat.sub_le _ _)
  have hEDigitR : 1=e r%10+(e r+carry e (E-(r+1)))/10 := by
    change u r=(e r+carry e r)%10+8+carry e (E-r) at hUIdentityR
    rw [hUR,hELR,Nat.add_zero,hEBackR] at hUIdentityR
    omega
  have hECasesR := incoming_digit_cases (e r) (carry e (E-(r+1))) 1
    (he.2.2.1 r hrE) hEInnerR (by decide) hEDigitR
  have hER : e r=10 := by rcases hECasesR with h | h <;> omega
  have hEBR : carry e (E-r)=1 := by
    rw [hER] at hEBackR
    omega
  have hELNext : carry e (r+1)=1 := by
    change (e r+carry e r)/10=1
    rw [hER,hELR]
  have hAColumnR := column_equation a r
  rw [hALR] at hAColumnR
  change output a r+10*carry a (r+1)=a r+beta at hAColumnR
  have hABalanceR : a r+gamma=5+10*carry a (r+1) := by omega
  have hABackR := back_equation a A r ha hrA
  have hAInnerR : carry a (A-(r+1))≤1 :=
    carry_bounded a A ha.2.2.1 (A-(r+1)) (Nat.sub_le _ _)
  have hALowRecurrenceR : carry a (r+1)=(a r+beta)/10 := by
    change (a r+carry a r)/10=(a r+beta)/10
    rw [hALR]
  obtain ⟨hAR,hALNext⟩ := incoming_a_base (a r) beta (carry a (A-(r+1)))
    gamma (carry a (r+1)) 5 (ha.2.2.1 r hrA) hBeta hAInnerR
    (by decide) (by decide) hABackR hALowRecurrenceR hABalanceR
  have hARCases : a r=5 ∨ a r=14 := by omega
  exact ⟨hQFourteen,hTQ,hRQ,hQQ,hUBR,hTBR,hRBR,hULR,hTLR,hRLR,
    hEQ,hEBQ,hELR,hAQ,hALR,hAlpha,hBeta,hOldA,hAQCases,
    hUR,hTR,hRR,hQR,hUBNext,hTBNext,hRBNext,hULNext,hTLNext,hRLNext,
    hER,hEBR,hELNext,hAR,hALNext,hGamma,hARCases,hUB,hELowQ,hALowQ⟩

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance.physical_low_one_one_zero_lower_eight
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance.physical_mirrored_fourteen_advance

end P196.Direct196Nongrowth.ElevenFiveFourMirroredFourteenAdvance
