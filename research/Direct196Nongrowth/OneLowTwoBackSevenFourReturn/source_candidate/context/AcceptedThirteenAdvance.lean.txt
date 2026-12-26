import P196.Foundations.LychrelDigitSums

/-! Bounded p13 mirrored continuation on the SAME incoming rows. The low011,
back000, lower-two point has two correlated rows. Actual E growth removes its
U2 row at one further interior column. All incoming mismatch data remain;
the E_q12/A_q9 mismatch fixes the next A reflected carry and therefore A_r11. -/
namespace P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance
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

private theorem one_cut_lower (v b : Nat)
    (hb : b≤1) (hCut : 1=(v+b)/10) : 9≤v := by
  omega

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

private theorem lower_two_scalar (x y z q eta theta phi : Nat)
    (hLower : 2≤x) (hEta : eta≤1)
    (hXBack : 0=(x+eta)/10) (hYBack : 0=(y+theta)/10)
    (hZBack : 0=(z+phi)/10)
    (hY : y=x%10+(x+eta)%10)
    (hZ : z=(y+1)%10+(y+theta)%10)
    (hQ : q=(z+1)%10+(z+phi)%10) :
    z=9 ∧ q=9 ∧ theta=0 ∧ phi=0 ∧
    ((x=2 ∧ y=4 ∧ eta=0) ∨ (x=4 ∧ y=9 ∧ eta=1)) := by
  have hXUpper := zero_cut_upper x eta hXBack
  have hYUpper := zero_cut_upper y theta hYBack
  have hZUpper := zero_cut_upper z phi hZBack
  have hXMod : x%10=x := Nat.mod_eq_of_lt (by omega)
  have hXBMod : (x+eta)%10=x+eta := Nat.mod_eq_of_lt (by omega)
  rw [hXMod,hXBMod] at hY
  have hYLinear : y=2*x+eta := by omega
  have hYLower : 4≤y := by omega
  have hCore : z=9 ∧ theta=0 ∧
      ((x=2 ∧ y=4 ∧ eta=0) ∨ (x=4 ∧ y=9 ∧ eta=1)) := by
    by_cases hSmall : y≤8
    · have hYLMod : (y+1)%10=y+1 := Nat.mod_eq_of_lt (by omega)
      have hYBMod : (y+theta)%10=y+theta := Nat.mod_eq_of_lt (by omega)
      rw [hYLMod,hYBMod] at hZ
      have hYFour : y=4 := by omega
      have hThetaZero : theta=0 := by omega
      have hZNine : z=9 := by omega
      have hXTwo : x=2 := by omega
      have hEtaZero : eta=0 := by omega
      exact ⟨hZNine,hThetaZero,Or.inl ⟨hXTwo,hYFour,hEtaZero⟩⟩
    · have hYNine : y=9 := by omega
      have hYCut := hYBack
      rw [hYNine] at hYCut
      have hThetaZero := zero_cut_nine_bit theta hYCut
      have hZNine : z=9 := by
        rw [hYNine,hThetaZero] at hZ
        exact hZ
      have hXFour : x=4 := by omega
      have hEtaOne : eta=1 := by omega
      exact ⟨hZNine,hThetaZero,Or.inr ⟨hXFour,hYNine,hEtaOne⟩⟩
  obtain ⟨hZNine,hThetaZero,hCases⟩ := hCore
  have hZCut := hZBack
  rw [hZNine] at hZCut
  have hPhiZero := zero_cut_nine_bit phi hZCut
  have hQNine : q=9 := by
    rw [hZNine,hPhiZero] at hQ
    exact hQ
  exact ⟨hZNine,hQNine,hThetaZero,hPhiZero,hCases⟩

private theorem thirteen_seed_scalar (x y z eta theta phi : Nat)
    (hEta : eta≤1) (hTheta : theta≤1) (hPhi : phi≤1) (hZUpper : z≤18)
    (hXBack : 0=(x+eta)/10) (hYBack : 1=(y+theta)/10)
    (hZBack : 1=(z+phi)/10)
    (hY : y=(x+1)%10+(x+eta)%10)
    (hZ : z=y%10+(y+theta)%10)
    (hQ : 9=(z+1)%10+(z+phi)%10) :
    x=8 ∧ y=17 ∧ z=14 ∧ eta=0 ∧ theta=0 ∧ phi=0 := by
  have hZLower := one_cut_lower z phi hPhi hZBack
  have hZLarge : 10≤z := by
    by_cases hNine : z=9
    · have hZCut := hZBack
      rw [hNine] at hZCut
      have hPhiOne := one_cut_nine_bit phi hPhi hZCut
      rw [hNine,hPhiOne] at hQ
      omega
    · omega
  have hZDiv : (z+1)/10=1 := by omega
  have hZLowRem := Nat.mod_add_div (z+1) 10
  have hZBackRem := Nat.mod_add_div (z+phi) 10
  rw [hZDiv] at hZLowRem
  rw [←hZBack] at hZBackRem
  have hZFourteen : z=14 := by omega
  have hPhiZero : phi=0 := by omega
  have hYLower := one_cut_lower y theta hTheta hYBack
  have hYLarge : 10≤y := by
    by_cases hNine : y=9
    · have hYCut := hYBack
      rw [hNine] at hYCut
      have hThetaOne := one_cut_nine_bit theta hTheta hYCut
      rw [hNine,hThetaOne] at hZ
      omega
    · omega
  have hYDiv : y/10=1 := by omega
  have hYLowRem := Nat.mod_add_div y 10
  have hYBackRem := Nat.mod_add_div (y+theta) 10
  rw [hYDiv] at hYLowRem
  rw [←hYBack] at hYBackRem
  have hYSeventeen : y=17 := by omega
  have hThetaZero : theta=0 := by omega
  have hXUpper := zero_cut_upper x eta hXBack
  have hXSmall : x≤8 := by
    by_cases hNine : x=9
    · have hXCut := hXBack
      rw [hNine] at hXCut
      have hEtaZero := zero_cut_nine_bit eta hXCut
      rw [hNine,hEtaZero] at hY
      omega
    · omega
  have hXLowMod : (x+1)%10=x+1 := Nat.mod_eq_of_lt (by omega)
  have hXBackMod : (x+eta)%10=x+eta := Nat.mod_eq_of_lt (by omega)
  rw [hXLowMod,hXBackMod] at hY
  have hXEight : x=8 := by omega
  have hEtaZero : eta=0 := by omega
  exact ⟨hXEight,hYSeventeen,hZFourteen,hEtaZero,hThetaZero,hPhiZero⟩

private theorem zero_after_one (e epsilon : Nat)
    (hEquation : 0=(e+1)%10+(e+epsilon)/10) : e=9 := by
  have hDiv : (e+epsilon)/10=0 := by omega
  have hUpper : e≤9 := by omega
  by_cases hNine : e=9
  · exact hNine
  · have hMod : (e+1)%10=e+1 := Nat.mod_eq_of_lt (by omega)
    rw [hMod] at hEquation
    omega

private theorem zero_low_nine_scalar (x y eta theta : Nat)
    (hLower : 9≤x)
    (hXBack : 0=(x+eta)/10) (hYBack : 0=(y+theta)/10)
    (hY : y=x%10+(x+eta)%10) : False := by
  have hXUpper := zero_cut_upper x eta hXBack
  have hYUpper := zero_cut_upper y theta hYBack
  have hXNine : x=9 := by omega
  have hXCut := hXBack
  rw [hXNine] at hXCut
  have hEtaZero := zero_cut_nine_bit eta hXCut
  rw [hXNine,hEtaZero] at hY
  omega

private theorem incoming_a_twelve (a alpha delta back lowNext : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back+2=12+10*lowNext) :
    a=9 ∧ back=1 ∧ delta=1 ∧ lowNext=0 ∧ alpha=0 := by
  have hBackBound : back≤1 := by omega
  have hLowZero : lowNext=0 := by omega
  have hSum : a+back=10 := by omega
  have hUpper : a≤9 := by
    by_cases hLarge : 10≤a
    · have hDiv : (a+delta)/10=1 := by omega
      rw [hDiv] at hBack
      omega
    · omega
  have hANine : a=9 := by omega
  have hBackOne : back=1 := by omega
  have hDeltaOne : delta=1 := by omega
  have hAlphaZero : alpha=0 := by omega
  exact ⟨hANine,hBackOne,hDeltaOne,hLowZero,hAlphaZero⟩

private theorem incoming_plus_one_two_cases (e epsilon : Nat)
    (he : e≤18) (hEpsilon : epsilon≤1)
    (hTwo : 2=(e+1)%10+(e+epsilon)/10) : e=1 ∨ e=10 := by
  by_cases hSmall : e≤8
  · have hDiv : (e+epsilon)/10=0 := Nat.div_eq_of_lt (by omega)
    have hMod : (e+1)%10=e+1 := Nat.mod_eq_of_lt (by omega)
    rw [hDiv,hMod] at hTwo
    exact Or.inl (by omega)
  · by_cases hWrap : e=9
    · omega
    · have hDiv : (e+epsilon)/10=1 := by
        clear hTwo
        omega
      have hPlusDiv : (e+1)/10=1 := by
        clear hTwo
        omega
      have hRemainder := Nat.mod_add_div (e+1) 10
      rw [hPlusDiv] at hRemainder
      rw [hDiv] at hTwo
      exact Or.inr (by omega)

private theorem incoming_a_after_one (a e alpha delta back lowNext : Nat)
    (ha : a≤18) (hAlpha : alpha≤1) (hDelta : delta≤1)
    (hBack : back=(a+delta)/10) (hLow : lowNext=(a+alpha)/10)
    (hBalance : a+back+1=e+10*lowNext) :
    (e=1 →
      ((a=0 ∧ back=0 ∧ lowNext=0) ∨
       (a=9 ∧ back=1 ∧ delta=1 ∧ lowNext=1 ∧ alpha=1))) ∧
    (e=10 →
      ((a=9 ∧ back=0 ∧ delta=0 ∧ lowNext=0 ∧ alpha=0) ∨
       (a=18 ∧ back=1 ∧ lowNext=1))) := by
  have hCases :
      (a≤8 ∧ back=0 ∧ lowNext=0) ∨
      (a=9 ∧ back≤1 ∧ lowNext≤1) ∨
      (10≤a ∧ back=1 ∧ lowNext=1) := by
    by_cases hSmall : a≤8
    · have hBDiv : (a+delta)/10=0 := Nat.div_eq_of_lt (by omega)
      have hLDiv : (a+alpha)/10=0 := Nat.div_eq_of_lt (by omega)
      exact Or.inl ⟨hSmall,hBack.trans hBDiv,hLow.trans hLDiv⟩
    · by_cases hNine : a=9
      · exact Or.inr (Or.inl ⟨hNine,by omega,by omega⟩)
      · have hBDiv : (a+delta)/10=1 := by omega
        have hLDiv : (a+alpha)/10=1 := by omega
        exact Or.inr (Or.inr ⟨by omega,hBack.trans hBDiv,hLow.trans hLDiv⟩)
  constructor
  · intro hOne
    rcases hCases with ⟨_hSmall,hB0,hL0⟩ | ⟨hNine,hBB,hLB⟩ | ⟨hLarge,hB1,hL1⟩
    · exact Or.inl ⟨by omega,hB0,hL0⟩
    · have hB1 : back=1 := by omega
      have hL1 : lowNext=1 := by omega
      have hD1 : delta=1 := by omega
      have hA1 : alpha=1 := by omega
      exact Or.inr ⟨hNine,hB1,hD1,hL1,hA1⟩
    · omega
  · intro hTen
    rcases hCases with ⟨hSmall,hB0,hL0⟩ | ⟨hNine,hBB,hLB⟩ | ⟨_hLarge,hB1,hL1⟩
    · omega
    · have hB0 : back=0 := by omega
      have hL0 : lowNext=0 := by omega
      have hD0 : delta=0 := by omega
      have hA0 : alpha=0 := by omega
      exact Or.inl ⟨hNine,hB0,hD0,hL0,hA0⟩
    · exact Or.inr ⟨by omega,hB1,hL1⟩

private theorem exceptional_a_next (a e delta lowNext : Nat)
    (ha : a≤18) (hDelta : delta≤1)
    (hBack : 1=(a+delta)/10) (hLow : lowNext=a/10)
    (hBalance : a+1=e+1+10*lowNext) (hECases : e=1 ∨ e=10) :
    e=1 ∧ a=11 ∧ lowNext=1 := by
  have hLower := one_cut_lower a delta hDelta hBack
  have hLarge : 10≤a := by
    by_cases hNine : a=9
    · have hLowZero : lowNext=0 := by rw [hNine] at hLow; exact hLow
      rcases hECases with hOne | hTen <;> omega
    · omega
  have hDiv : a/10=1 := by omega
  have hLowOne : lowNext=1 := hLow.trans hDiv
  have hEOne : e=1 := by rcases hECases with hOne | hTen <;> omega
  have hAEleven : a=11 := by omega
  exact ⟨hEOne,hAEleven,hLowOne⟩

theorem physical_low_zero_one_one_lower_two
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hULow : carry u i=0) (hUBack : carry u (L-i)=0)
    (hTLow : carry (nextColumns u L) i=1)
    (hTBack : carry (nextColumns u L) (L-i)=0)
    (hRLow : carry (nextColumns (nextColumns u L) L) i=1)
    (hRBack : carry (nextColumns (nextColumns u L) L) (L-i)=0)
    (hLower : 2≤u i) :
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    R i=9 ∧ Q i=9 ∧
    carry T (L-(i+1))=0 ∧ carry R (L-(i+1))=0 ∧
    carry u (i+1)=0 ∧ carry R (i+1)=1 ∧
    ((u i=2 ∧ T i=4 ∧ carry u (L-(i+1))=0 ∧ carry T (i+1)=0) ∨
     (u i=4 ∧ T i=9 ∧ carry u (L-(i+1))=1 ∧ carry T (i+1)=1)) := by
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
  have hRL : carry R i=1 := hRLow
  have hRB : carry R (L-i)=0 := hRBack
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hEta : eta≤1 := carry_bounded u L hu.2.2.1
    (L-(i+1)) (Nat.sub_le L (i+1))
  have hUB := back_equation u L i hu hi
  have hTBq := back_equation T L i hTAdm hi
  have hRBq := back_equation R L i hRAdm hi
  rw [hUBack] at hUB
  rw [hTB] at hTBq
  rw [hRB] at hRBq
  change 0=(u i+eta)/10 at hUB
  change 0=(T i+theta)/10 at hTBq
  change 0=(R i+phi)/10 at hRBq
  have hind : L-1-i=L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L i hi hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L i hi hRAdm.2.2.2.1 hRNG
  rw [hind] at hTF hRF hQF
  change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF
  change R i=(T i+carry T i)%10+(T i+theta)%10 at hRF
  change Q i=(R i+carry R i)%10+(R i+phi)%10 at hQF
  rw [hULow,Nat.add_zero] at hTF
  rw [hTL] at hRF
  rw [hRL] at hQF
  have hProfile := lower_two_scalar (u i) (T i) (R i) (Q i)
    eta theta phi hLower hEta hUB hTBq hRBq hTF hRF hQF
  obtain ⟨hRNine,hQNine,hThetaZero,hPhiZero,hCases⟩ := hProfile
  have hRNext : carry R (i+1)=1 := by
    change (R i+carry R i)/10=1
    rw [hRNine,hRL]
  rcases hCases with ⟨hUTwo,hTFour,hEtaZero⟩ | ⟨hUFour,hTNine,hEtaOne⟩
  · have hUNext : carry u (i+1)=0 := by
      change (u i+carry u i)/10=0
      rw [hUTwo,hULow]
    have hTNext : carry T (i+1)=0 := by
      change (T i+carry T i)/10=0
      rw [hTFour,hTL]
    exact ⟨hRNine,hQNine,hThetaZero,hPhiZero,hUNext,hRNext,
      Or.inl ⟨hUTwo,hTFour,hEtaZero,hTNext⟩⟩
  · have hUNext : carry u (i+1)=0 := by
      change (u i+carry u i)/10=0
      rw [hUFour,hULow]
    have hTNext : carry T (i+1)=1 := by
      change (T i+carry T i)/10=1
      rw [hTNine,hTL]
    exact ⟨hRNine,hQNine,hThetaZero,hPhiZero,hUNext,hRNext,
      Or.inr ⟨hUFour,hTNine,hEtaOne,hTNext⟩⟩

private theorem physical_zero_low_nine_impossible
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i<L)
    (hU0 : carry u L=0)
    (hULow : carry u i=0) (hUBack : carry u (L-i)=0)
    (hTBack : carry (nextColumns u L) (L-i)=0)
    (hLower : 9≤u i) : False := by
  let T := nextColumns u L
  let eta := carry u (L-(i+1))
  let theta := carry T (L-(i+1))
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hTB : carry T (L-i)=0 := hTBack
  have hUBq := back_equation u L i hu hi
  have hTBq := back_equation T L i hTAdm hi
  rw [hUBack] at hUBq
  rw [hTB] at hTBq
  change 0=(u i+eta)/10 at hUBq
  change 0=(T i+theta)/10 at hTBq
  have hind : L-1-i=L-(i+1) := by omega
  have hTF := folded_emission_no_overflow u L i hi hu.2.2.2.1 hU0
  rw [hind] at hTF
  change T i=(u i+carry u i)%10+(u i+eta)%10 at hTF
  rw [hULow,Nat.add_zero] at hTF
  exact zero_low_nine_scalar (u i) (T i) eta theta hLower hUBq hTBq hTF

theorem physical_mirrored_thirteen_advance
    (a e u : Nat → Nat) (A E L p : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ b, b<E → nextColumns a A b=e b)
    (heu : ∀ b, b<L → nextColumns e E b=u b)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hRoom : p+3<A)
    (hEP : e p=5) (hEBP : carry e (E-p)=0)
    (hELQ : carry e (p+1)=0)
    (hAP : a p=2+9*carry a (A-p))
    (hALQ : carry a (p+1)=carry a (A-p))
    (hUL : carry u (p+1)=1) (hUB : carry u (L-(p+1))=0)
    (hTL : carry (nextColumns u L) (p+1)=0)
    (hTB : carry (nextColumns u L) (L-(p+1))=1)
    (hRL : carry (nextColumns (nextColumns u L) L) (p+1)=1)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-(p+1))=1)
    (hQQ : nextColumns (nextColumns (nextColumns u L) L) L (p+1)=9) :
    let q := p+1
    let r := q+1
    let s := r+1
    let T := nextColumns u L
    let R := nextColumns T L
    let Q := nextColumns R L
    let alpha := carry a (A-p)
    let beta := carry a (A-q)
    let gamma := carry a (A-r)
    let delta := carry a (A-s)
    u q=8 ∧ T q=17 ∧ R q=14 ∧ Q q=9 ∧
    carry u (L-r)=0 ∧ carry T (L-r)=0 ∧ carry R (L-r)=0 ∧
    carry u r=0 ∧ carry T r=1 ∧ carry R r=1 ∧
    u r=4 ∧ T r=9 ∧ R r=9 ∧ Q r=9 ∧
    carry u (L-s)=1 ∧ carry T (L-s)=0 ∧ carry R (L-s)=0 ∧
    carry u s=0 ∧ carry T s=1 ∧ carry R s=1 ∧
    alpha≤1 ∧ beta≤1 ∧ gamma≤1 ∧ delta≤1 ∧
    (a p=2 ∨ a p=11) ∧ carry e q=0 ∧ carry a q=alpha ∧
    ((e q=3 ∧ carry e (E-q)=0 ∧ carry e r=0 ∧
        a q=1+9*beta ∧ carry a r=beta ∧ (a q=1 ∨ a q=10) ∧
        ((e r=1 ∧ carry e (E-r)=0 ∧ carry e s=0 ∧
            ((a r=0 ∧ gamma=0 ∧ carry a s=0) ∨
             (a r=9 ∧ gamma=1 ∧ delta=1 ∧ carry a s=1 ∧ beta=1 ∧ a q=10))) ∨
         (e r=10 ∧ carry e (E-r)=1 ∧ carry e s=1 ∧
            ((a r=9 ∧ gamma=0 ∧ delta=0 ∧ carry a s=0 ∧ beta=0 ∧ a q=1) ∨
             (a r=18 ∧ gamma=1 ∧ carry a s=1))))) ∨
     (e q=12 ∧ carry e (E-q)=1 ∧ carry e r=1 ∧
        a q=9 ∧ beta=1 ∧ carry a r=0 ∧ gamma=1 ∧ alpha=0 ∧ a p=2 ∧
        e r=1 ∧ carry e (E-r)=0 ∧ carry e s=0 ∧
        a r=11 ∧ carry a s=1)) := by
  let q := p+1
  let r := q+1
  let s := r+1
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let alpha := carry a (A-p)
  let beta := carry a (A-q)
  let gamma := carry a (A-r)
  let delta := carry a (A-s)
  let eta := carry u (L-r)
  let theta := carry T (L-r)
  let phi := carry R (L-r)
  have hq0 : 0<q := Nat.zero_lt_succ p
  have hr0 : 0<r := Nat.zero_lt_succ q
  have hs0 : 0<s := Nat.zero_lt_succ r
  have hqA : q<A := by dsimp [q]; omega
  have hrA : r<A := by dsimp [r,q]; omega
  have hqE : q<E := by omega
  have hrE : r<E := by omega
  have hsE : s<E := by dsimp [s,r,q]; omega
  have hqL : q<L := by omega
  have hrL : r<L := by omega
  have hsL : s<L := by omega
  have hqPrevious : q-1=p := Nat.add_sub_cancel p 1
  have hrPrevious : r-1=q := Nat.add_sub_cancel q 1
  have hsPrevious : s-1=r := Nat.add_sub_cancel r 1
  have hTNG : carry T L=0 := hT0
  have hRNG : carry R L=0 := hR0
  have hTAdm : Admissible L T := by
    simpa [nextWidth,hU0] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa [nextWidth,hTNG] using NormalizationBridge.admissible_next T L hTAdm
  have hTLow : carry T q=0 := hTL
  have hTBack : carry T (L-q)=1 := hTB
  have hRLow : carry R q=1 := hRL
  have hRBack : carry R (L-q)=1 := hRB
  have hQQAt : Q q=9 := hQQ
  have hEta : eta≤1 := carry_bounded u L hu.2.2.1 (L-r) (Nat.sub_le _ _)
  have hTheta : theta≤1 := carry_bounded T L hTAdm.2.2.1 (L-r) (Nat.sub_le _ _)
  have hPhi : phi≤1 := carry_bounded R L hRAdm.2.2.1 (L-r) (Nat.sub_le _ _)
  have hUBq := back_equation u L q hu hqL
  have hTBq := back_equation T L q hTAdm hqL
  have hRBq := back_equation R L q hRAdm hqL
  rw [hUB] at hUBq
  rw [hTBack] at hTBq
  rw [hRBack] at hRBq
  change 0=(u q+eta)/10 at hUBq
  change 1=(T q+theta)/10 at hTBq
  change 1=(R q+phi)/10 at hRBq
  have hind : L-1-q=L-r := by dsimp [r]; omega
  have hTF := folded_emission_no_overflow u L q hqL hu.2.2.2.1 hU0
  have hRF := folded_emission_no_overflow T L q hqL hTAdm.2.2.2.1 hTNG
  have hQF := folded_emission_no_overflow R L q hqL hRAdm.2.2.2.1 hRNG
  rw [hind] at hTF hRF hQF
  change T q=(u q+carry u q)%10+(u q+eta)%10 at hTF
  change R q=(T q+carry T q)%10+(T q+theta)%10 at hRF
  change Q q=(R q+carry R q)%10+(R q+phi)%10 at hQF
  rw [hUL] at hTF
  rw [hTLow,Nat.add_zero] at hRF
  rw [hQQAt,hRLow] at hQF
  have hSeed := thirteen_seed_scalar (u q) (T q) (R q) eta theta phi
    hEta hTheta hPhi (hRAdm.2.2.1 q hqL) hUBq hTBq hRBq hTF hRF hQF
  obtain ⟨hUQ,hTQ,hRQ,hUBR,hTBR,hRBR⟩ := hSeed
  have hULR : carry u r=0 := by
    change (u q+carry u q)/10=0
    rw [hUQ,hUL]
  have hTLR : carry T r=1 := by
    change (T q+carry T q)/10=1
    rw [hTQ,hTLow]
  have hRLR : carry R r=1 := by
    change (R q+carry R q)/10=1
    rw [hRQ,hRLow]
  have hAlpha : alpha≤1 := carry_bounded a A ha.2.2.1 (A-p) (Nat.sub_le _ _)
  have hBeta : beta≤1 := carry_bounded a A ha.2.2.1 (A-q) (Nat.sub_le _ _)
  have hGamma : gamma≤1 := carry_bounded a A ha.2.2.1 (A-r) (Nat.sub_le _ _)
  have hDelta : delta≤1 := carry_bounded a A ha.2.2.1 (A-s) (Nat.sub_le _ _)
  have hELowQ : carry e q=0 := hELQ
  have hEGrowthQ := growth_identity e E q he heg hq0 hqE
  rw [hqPrevious,heu q hqL,hEP,hEBP] at hEGrowthQ
  have hUIdentityQ : 8=output e q+5+carry e (E-q) := by
    rw [hUQ] at hEGrowthQ
    omega
  have hEBackQ := back_equation e E q he hqE
  change carry e (E-q)=(e q+carry e (E-r))/10 at hEBackQ
  have hEInnerQ : carry e (E-r)≤1 :=
    carry_bounded e E he.2.2.1 (E-r) (Nat.sub_le _ _)
  have hEDigitQ : 3=e q%10+(e q+carry e (E-r))/10 := by
    change 8=(e q+carry e q)%10+5+carry e (E-q) at hUIdentityQ
    rw [hELowQ,Nat.add_zero,hEBackQ] at hUIdentityQ
    omega
  have hECasesQ := incoming_digit_cases (e q) (carry e (E-r)) 3
    (he.2.2.1 q hqE) hEInnerQ (by decide) hEDigitQ
  have hEInfoQ :
      (e q=3 ∧ carry e (E-q)=0 ∧ carry e r=0) ∨
      (e q=12 ∧ carry e (E-q)=1 ∧ carry e r=1) := by
    rcases hECasesQ with hThree | hTwelve
    · have hB0 : carry e (E-q)=0 := by rw [hThree] at hEBackQ; omega
      have hL0 : carry e r=0 := by
        change (e q+carry e q)/10=0
        rw [hThree,hELowQ]
      exact Or.inl ⟨hThree,hB0,hL0⟩
    · have hB1 : carry e (E-q)=1 := by rw [hTwelve] at hEBackQ; omega
      have hL1 : carry e r=1 := by
        change (e q+carry e q)/10=1
        rw [hTwelve,hELowQ]
      exact Or.inr ⟨hTwelve,hB1,hL1⟩
  have hAGrowthQ := growth_identity a A q ha hag hq0 hqA
  rw [hqPrevious,hae q hqE,hAP] at hAGrowthQ
  have hAIdentityQ : e q+alpha=output a q+2+beta := by
    change e q+10*alpha=output a q+(2+9*alpha)+beta at hAGrowthQ
    omega
  have hALowQ : carry a q=alpha := hALQ
  have hAColumnQ := column_equation a q
  rw [hALowQ] at hAColumnQ
  change output a q+10*carry a r=a q+alpha at hAColumnQ
  have hABalanceQ : a q+beta+2=e q+10*carry a r := by omega
  have hABackQ := back_equation a A q ha hqA
  change beta=(a q+gamma)/10 at hABackQ
  have hALowRecurrenceQ : carry a r=(a q+alpha)/10 := by
    change (a q+carry a q)/10=(a q+alpha)/10
    rw [hALowQ]
  have hAPAt : a p=2+9*alpha := hAP
  have hOldA : a p=2 ∨ a p=11 := by omega
  have hEGrowthR := growth_identity e E r he heg hr0 hrE
  rw [hrPrevious,heu r hrL] at hEGrowthR
  have hLowerR : 2≤u r := by
    rcases hEInfoQ with ⟨hThree,hB0,_hL0⟩ | ⟨hTwelve,hB1,_hL1⟩
    · rw [hThree,hB0] at hEGrowthR
      omega
    · rw [hTwelve,hB1] at hEGrowthR
      omega
  have hEBackR := back_equation e E r he hrE
  change carry e (E-r)=(e r+carry e (E-s))/10 at hEBackR
  have hEInnerR : carry e (E-s)≤1 :=
    carry_bounded e E he.2.2.1 (E-s) (Nat.sub_le _ _)
  have hRPoint := physical_low_zero_one_one_lower_two
    u L r hu hrL hU0 hT0 hR0 hULR hUBR hTLR hTBR hRLR hRBR hLowerR
  obtain ⟨hRR,hQR,hTBS,hRBS,hULS,hRLS,hRCases⟩ := hRPoint
  have hFourProfile : u r=4 ∧ T r=9 ∧ carry u (L-s)=1 ∧ carry T s=1 := by
    rcases hRCases with ⟨hTwo,_hTFour,hUBS0,_hTLS0⟩ | hFour
    · rcases hEInfoQ with ⟨hThree,hEBQ0,_hELR0⟩ | ⟨hTwelve,hEBQ1,hELR1⟩
      · rw [hTwo,hThree,hEBQ0] at hEGrowthR
        omega
      · have hGrowth := hEGrowthR
        rw [hTwo,hTwelve,hEBQ1] at hGrowth
        have hZeroSum : 0=output e r+carry e (E-r) := by omega
        have hEBR0 : carry e (E-r)=0 := by omega
        have hZeroDigit : 0=(e r+1)%10+(e r+carry e (E-s))/10 := by
          change 0=(e r+carry e r)%10+carry e (E-r) at hZeroSum
          rw [hELR1,hEBackR] at hZeroSum
          exact hZeroSum
        have hERNine := zero_after_one (e r) (carry e (E-s)) hZeroDigit
        have hEGrowthS := growth_identity e E s he heg hs0 hsE
        rw [hsPrevious,heu s hsL,hERNine,hEBR0] at hEGrowthS
        have hLowerS : 9≤u s := by omega
        exact False.elim (physical_zero_low_nine_impossible
          u L s hu hsL hU0 hULS hUBS0 hTBS hLowerS)
    · exact hFour
  obtain ⟨hUR,hTR,hUBS,hTLS⟩ := hFourProfile
  have hABackR := back_equation a A r ha hrA
  change gamma=(a r+delta)/10 at hABackR
  refine ⟨hUQ,hTQ,hRQ,hQQAt,hUBR,hTBR,hRBR,hULR,hTLR,hRLR,
    hUR,hTR,hRR,hQR,hUBS,hTBS,hRBS,hULS,hTLS,hRLS,
    hAlpha,hBeta,hGamma,hDelta,hOldA,hELowQ,hALowQ,?_⟩
  rcases hEInfoQ with ⟨hThree,hEBQ0,hELR0⟩ | ⟨hTwelve,hEBQ1,hELR1⟩
  · have hABalance : a q+beta=1+10*carry a r := by omega
    obtain ⟨hAQ,hALR⟩ := incoming_a_base (a q) alpha gamma beta (carry a r) 1
      (ha.2.2.1 q hqA) hAlpha hGamma (by decide) (by decide)
      hABackQ hALowRecurrenceQ hABalance
    have hAQCases : a q=1 ∨ a q=10 := by omega
    have hGrowth := hEGrowthR
    rw [hUR,hThree,hEBQ0] at hGrowth
    have hOne : 1=e r%10+(e r+carry e (E-s))/10 := by
      change 4+10*0=(e r+carry e r)%10+3+carry e (E-r) at hGrowth
      rw [hELR0,Nat.add_zero,hEBackR] at hGrowth
      omega
    have hECasesR := incoming_digit_cases (e r) (carry e (E-s)) 1
      (he.2.2.1 r hrE) hEInnerR (by decide) hOne
    have hAGrowthR := growth_identity a A r ha hag hr0 hrA
    rw [hrPrevious,hae r hrE,hAQ] at hAGrowthR
    have hAIdentityR : e r+beta=output a r+1+gamma := by
      change e r+10*beta=output a r+(1+9*beta)+gamma at hAGrowthR
      omega
    have hAColumnR := column_equation a r
    rw [hALR] at hAColumnR
    change output a r+10*carry a s=a r+beta at hAColumnR
    have hABalanceR : a r+gamma+1=e r+10*carry a s := by omega
    have hALowR : carry a s=(a r+beta)/10 := by
      change (a r+carry a r)/10=(a r+beta)/10
      rw [hALR]
    have hAProfileR := incoming_a_after_one (a r) (e r) beta delta
      gamma (carry a s) (ha.2.2.1 r hrA) hBeta hDelta hABackR hALowR hABalanceR
    refine Or.inl ⟨hThree,hEBQ0,hELR0,hAQ,hALR,hAQCases,?_⟩
    rcases hECasesR with hOneR | hTenR
    · have hEBR0 : carry e (E-r)=0 := by rw [hOneR] at hEBackR; omega
      have hELS0 : carry e s=0 := by
        change (e r+carry e r)/10=0
        rw [hOneR,hELR0]
      refine Or.inl ⟨hOneR,hEBR0,hELS0,?_⟩
      rcases hAProfileR.1 hOneR with hZero | ⟨hNine,hG1,hD1,hALS1,hB1⟩
      · exact Or.inl hZero
      · have hAQTen : a q=10 := by rw [hB1] at hAQ; exact hAQ
        exact Or.inr ⟨hNine,hG1,hD1,hALS1,hB1,hAQTen⟩
    · have hEBR1 : carry e (E-r)=1 := by rw [hTenR] at hEBackR; omega
      have hELS1 : carry e s=1 := by
        change (e r+carry e r)/10=1
        rw [hTenR,hELR0]
      refine Or.inr ⟨hTenR,hEBR1,hELS1,?_⟩
      rcases hAProfileR.2 hTenR with ⟨hNine,hG0,hD0,hALS0,hB0⟩ | hEighteen
      · have hAQOne : a q=1 := by rw [hB0] at hAQ; exact hAQ
        exact Or.inl ⟨hNine,hG0,hD0,hALS0,hB0,hAQOne⟩
      · exact Or.inr hEighteen
  · have hABalance : a q+beta+2=12+10*carry a r := by rw [hTwelve] at hABalanceQ; exact hABalanceQ
    obtain ⟨hAQNine,hBetaOne,hGammaOne,hALR0,hAlphaZero⟩ :=
      incoming_a_twelve (a q) alpha gamma beta (carry a r)
        (ha.2.2.1 q hqA) hAlpha hGamma hABackQ hALowRecurrenceQ hABalance
    have hAPTwo : a p=2 := by rw [hAlphaZero] at hAPAt; exact hAPAt
    have hGrowth := hEGrowthR
    rw [hUR,hTwelve,hEBQ1] at hGrowth
    have hTwo : 2=(e r+1)%10+(e r+carry e (E-s))/10 := by
      change 4+10*1=(e r+carry e r)%10+12+carry e (E-r) at hGrowth
      rw [hELR1,hEBackR] at hGrowth
      omega
    have hECasesR := incoming_plus_one_two_cases (e r) (carry e (E-s))
      (he.2.2.1 r hrE) hEInnerR hTwo
    have hAGrowthR := growth_identity a A r ha hag hr0 hrA
    rw [hrPrevious,hae r hrE,hAQNine] at hAGrowthR
    have hAIdentityR : e r+1=output a r+gamma := by
      change e r+10*beta=output a r+9+gamma at hAGrowthR
      rw [hBetaOne] at hAGrowthR
      omega
    have hAColumnR := column_equation a r
    rw [hALR0,Nat.add_zero] at hAColumnR
    change output a r+10*carry a s=a r at hAColumnR
    have hABalanceR : a r+1=e r+1+10*carry a s := by omega
    have hALowR : carry a s=a r/10 := by
      change (a r+carry a r)/10=a r/10
      rw [hALR0,Nat.add_zero]
    have hAReflected : 1=(a r+delta)/10 := by rw [hGammaOne] at hABackR; exact hABackR
    obtain ⟨hEROne,hAREleven,hALSOne⟩ := exceptional_a_next (a r) (e r) delta
      (carry a s) (ha.2.2.1 r hrA) hDelta hAReflected hALowR hABalanceR hECasesR
    have hEBR0 : carry e (E-r)=0 := by rw [hEROne] at hEBackR; omega
    have hELS0 : carry e s=0 := by
      change (e r+carry e r)/10=0
      rw [hEROne,hELR1]
    exact Or.inr ⟨hTwelve,hEBQ1,hELR1,hAQNine,hBetaOne,hALR0,hGammaOne,
      hAlphaZero,hAPTwo,hEROne,hEBR0,hELS0,hAREleven,hALSOne⟩

#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance.physical_low_zero_one_one_lower_two
#print axioms P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance.physical_mirrored_thirteen_advance

end P196.Direct196Nongrowth.ElevenFiveFourMirroredThirteenAdvance
