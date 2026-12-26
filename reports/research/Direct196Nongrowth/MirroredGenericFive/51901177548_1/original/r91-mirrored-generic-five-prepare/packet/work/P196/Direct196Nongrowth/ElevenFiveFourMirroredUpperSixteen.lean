import P196.Foundations.LychrelDigitSums

/-! An actual three-NG inlet with low cuts (1,0,1), reflected cuts (1,1,1),
and upper bound sixteen forces a zero Q column. Both correlated profiles remain.
No orbit occurrence, center condition, or realized-word claim is made. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen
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


private theorem one_cut_lower (v b : Nat)
    (hb : b≤1) (hCut : 1=(v+b)/10) : 9≤v := by
  omega

private theorem one_cut_nine_bit (b : Nat)
    (hb : b≤1) (hCut : 1=(9+b)/10) : b=1 := by
  omega

private theorem div_one_of_bounds (v : Nat)
    (hLower : 10≤v) (hUpper : v<20) : v/10=1 := by
  omega

private theorem upper_sixteen_scalar
    (x y z q eta theta phi : Nat)
    (hUpper : x≤16) (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1)
    (hXBack : 1=(x+eta)/10) (hYBack : 1=(y+theta)/10)
    (hZBack : 1=(z+phi)/10)
    (hY : y=(x+1)%10+(x+eta)%10)
    (hZ : z=y%10+(y+theta)%10)
    (hQ : q=(z+1)%10+(z+phi)%10) :
    z=9 ∧ q=0 ∧ theta=1 ∧ phi=1 ∧
    ((x=14 ∧ y=9 ∧ eta=0) ∨ (x=16 ∧ y=14 ∧ eta=1)) := by
  have hXLower := one_cut_lower x eta hEta hXBack
  have hYLower := one_cut_lower y theta hTheta hYBack
  have hZLower := one_cut_lower z phi hPhi hZBack
  have hXLarge : 10≤x := by
    by_cases hNine : x=9
    · have hXCut := hXBack
      rw [hNine] at hXCut
      have hEtaOne := one_cut_nine_bit eta hEta hXCut
      have hYEquation := hY
      rw [hNine,hEtaOne] at hYEquation
      have hYZero : y=0 := hYEquation
      omega
    · omega
  have hXPlusDiv : (x+1)/10=1 :=
    div_one_of_bounds (x+1) (by omega) (by omega)
  have hXPlusRemainder := Nat.mod_add_div (x+1) 10
  have hXBackRemainder := Nat.mod_add_div (x+eta) 10
  rw [hXPlusDiv] at hXPlusRemainder
  rw [←hXBack] at hXBackRemainder
  have hLinear : y+20=2*x+1+eta := by omega
  have hYUpper : y≤14 := by omega
  have hProfile : z=9 ∧ theta=1 ∧
      ((x=14 ∧ y=9 ∧ eta=0) ∨ (x=16 ∧ y=14 ∧ eta=1)) := by
    by_cases hNine : y=9
    · have hYCut := hYBack
      rw [hNine] at hYCut
      have hThetaOne := one_cut_nine_bit theta hTheta hYCut
      have hZEquation := hZ
      rw [hNine,hThetaOne] at hZEquation
      have hZNine : z=9 := hZEquation
      have hXFourteen : x=14 := by omega
      have hEtaZero : eta=0 := by omega
      exact ⟨hZNine,hThetaOne,Or.inl ⟨hXFourteen,hNine,hEtaZero⟩⟩
    · have hYDiv : y/10=1 :=
        div_one_of_bounds y (by omega) (by omega)
      have hYLowRemainder := Nat.mod_add_div y 10
      have hYBackRemainder := Nat.mod_add_div (y+theta) 10
      rw [hYDiv] at hYLowRemainder
      rw [←hYBack] at hYBackRemainder
      have hZLinear : z+20=2*y+theta := by omega
      have hZNine : z=9 := by omega
      have hYFourteen : y=14 := by omega
      have hThetaOne : theta=1 := by omega
      have hXSixteen : x=16 := by omega
      have hEtaOne : eta=1 := by omega
      exact ⟨hZNine,hThetaOne,Or.inr ⟨hXSixteen,hYFourteen,hEtaOne⟩⟩
  rcases hProfile with ⟨hZNine,hThetaOne,hCases⟩
  have hZCut := hZBack
  rw [hZNine] at hZCut
  have hPhiOne := one_cut_nine_bit phi hPhi hZCut
  have hQZero : q=0 := by
    rw [hZNine,hPhiOne] at hQ
    exact hQ
  exact ⟨hZNine,hQZero,hThetaOne,hPhiOne,hCases⟩

theorem physical_all_back_one_upper_sixteen
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hULow : carry u i=1) (hUBack : carry u (L-i)=1)
    (hTLow : carry (nextColumns u L) i=0)
    (hTBack : carry (nextColumns u L) (L-i)=1)
    (hRLow : carry (nextColumns (nextColumns u L) L) i=1)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=1)
    (hUpper : u i≤16) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    R i=9 ∧ Q i=0 ∧
    carry T (L-(i+1))=1 ∧ carry R (L-(i+1))=1 ∧
    carry u (i+1)=1 ∧ carry R (i+1)=1 ∧
    ((u i=14 ∧ T i=9 ∧ carry u (L-(i+1))=0 ∧ carry T (i+1)=0) ∨
     (u i=16 ∧ T i=14 ∧ carry u (L-(i+1))=1 ∧ carry T (i+1)=1)) := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  let phi := carry R (L-(i+1))
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTL : carry T i=0 := hTLow
  have hTB : carry T (L-i)=1 := hTBack
  have hRL : carry R i=1 := hRLow
  have hRB : carry R (L-i)=1 := hRBack
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta≤1 := carry_bounded u L hu.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hTheta : theta≤1 := carry_bounded T L hTAdm.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hPhi : phi≤1 := carry_bounded R L hRAdm.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hUB := back_equation u L i hu hi
  have hTBq := back_equation T L i hTAdm hi
  have hRBq := back_equation R L i hRAdm hi
  rw [hUBack] at hUB
  rw [hTB] at hTBq
  rw [hRB] at hRBq
  change 1=(u i+eta)/10 at hUB
  change 1=(T i+theta)/10 at hTBq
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
  rw [hTL,Nat.add_zero] at hRF
  rw [hRL] at hQF
  have hProfile := upper_sixteen_scalar (u i) (T i) (R i) (Q i)
    eta theta phi hUpper hEta hTheta hPhi hUB hTBq hRBq hTF hRF hQF
  rcases hProfile with ⟨hRNine,hQZero,hThetaOne,hPhiOne,hCases⟩
  have hRNext : carry R (i+1)=1 := by
    change (R i+carry R i)/10=1
    rw [hRNine,hRL]
  rcases hCases with ⟨hUFourteen,hTNine,hEtaZero⟩ | ⟨hUSixteen,hTFourteen,hEtaOne⟩
  · have hUNext : carry u (i+1)=1 := by
      change (u i+carry u i)/10=1
      rw [hUFourteen,hULow]
    have hTNext : carry T (i+1)=0 := by
      change (T i+carry T i)/10=0
      rw [hTNine,hTL]
    exact ⟨hRNine,hQZero,hThetaOne,hPhiOne,hUNext,hRNext,
      Or.inl ⟨hUFourteen,hTNine,hEtaZero,hTNext⟩⟩
  · have hUNext : carry u (i+1)=1 := by
      change (u i+carry u i)/10=1
      rw [hUSixteen,hULow]
    have hTNext : carry T (i+1)=1 := by
      change (T i+carry T i)/10=1
      rw [hTFourteen,hTL]
    exact ⟨hRNine,hQZero,hThetaOne,hPhiOne,hUNext,hRNext,
      Or.inr ⟨hUSixteen,hTFourteen,hEtaOne,hTNext⟩⟩

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen.physical_all_back_one_upper_sixteen

end P196.Direct196Nongrowth.ElevenFiveFourMirroredUpperSixteen
