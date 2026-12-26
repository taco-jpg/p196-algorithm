import P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn
import P196.Direct196Nongrowth.Q1127161716FourTailStep
import P196.Direct196Nongrowth.Q1127161716OrdinaryTwoExitExclusion

/-! Preserve the complete modified-U5 return parent. The Q2 branch is excluded
using its next interior ordinary point. Q4 retains seven correlated SAME-row
outputs, the complete accepted four-tail profile and both actual A aliases. -/
namespace P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRNineRun
open P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveNineReturn
open P196.Direct196Nongrowth.Q1127161716OrdinaryNinePrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

private theorem back_equation (q : Nat → Nat) (N i : Nat)
    (hq : Admissible N q) (hi : i < N) :
    carry q (N-i) = (q i + carry q (N-(i+1))) / 10 := by
  have h := (folded_carry_transition q N i hi hq.2.2.2.1).2
  have he : N-1-i = N-(i+1) := by omega
  simpa only [he] using h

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
private theorem ordinary_exit_profile
    (q : Nat → Nat) (L i : Nat) (hq : Admissible L q)
    (hi0 : 1 ≤ i) (hi : i < L) (hg : carry q L = 1)
    (hs0 : carry (nextColumns q L) (L+1) = 0)
    (hprev : q (i-1) = 9) (hqLow : carry q i = 1)
    (hqBack : carry q (L-i) = 0)
    (hsLow : carry (nextColumns q L) i = 0)
    (hzLow : carry (nextColumns (nextColumns q L) (L+1)) i = 1)
    (hBound : q i ≤ 4) :
    let S := nextColumns q L
    let Z := nextColumns S (L+1)
    let beta := carry S (L+1-(i+1))
    carry q (i+1) = 0 ∧ carry S (i+1) = 1 ∧
    S i = q i+10 ∧ Z i = 2*q i+beta ∧
    carry Z (i+1) = (2*q i+beta+1)/10 ∧ beta ≤ 1 := by
  let S := nextColumns q L
  let Z := nextColumns S (L+1)
  let beta := carry S (L+1-(i+1))
  change carry S (L+1) = 0 at hs0
  change carry S i = 0 at hsLow
  change carry Z i = 1 at hzLow
  have hQL : carry q (i+1) = 0 := by
    change (q i+carry q i)/10 = 0
    rw [hqLow]
    omega
  have wQ : nextWidth q L = L+1 := by simp [nextWidth,hg]
  have hSAdm : Admissible (L+1) S := by
    simpa only [wQ] using NormalizationBridge.admissible_next q L hq
  have hBeta : beta ≤ 1 :=
    carry_bounded S (L+1) hSAdm.2.2.1 (L+1-(i+1)) (Nat.sub_le _ _)
  have hMirror : L-1-(i-1) = L-i := by omega
  have hPrevHigh : q (L-i) = 9 := by
    have h := hq.2.2.2.1 (i-1) (by omega)
    rw [hMirror,hprev] at h
    exact h.symm
  have hHigh : L-i < L := by omega
  have hExt : extended q L (L-i) = 9 := by
    simp [extended,hHigh,output,hPrevHigh,hqBack]
  have hMod : (q i+1)%10 = q i+1 := Nat.mod_eq_of_lt (by omega)
  have hS : S i = q i+10 := by
    have h := folded_emission_overflow q L i hi hg
    change S i = (q i+carry q i)%10+extended q L (L-i) at h
    rw [hqLow,hMod,hExt] at h
    omega
  have hSL : carry S (i+1) = 1 := by
    change (S i+carry S i)/10 = 1
    rw [hS,hsLow]
    omega
  have hIndex : (L+1)-1-i = L+1-(i+1) := by omega
  have hZ : Z i = 2*q i+beta := by
    have h := folded_emission_no_overflow S (L+1) i (by omega)
      hSAdm.2.2.2.1 hs0
    rw [hIndex] at h
    change Z i = (S i+carry S i)%10+(S i+beta)%10 at h
    rw [hS,hsLow] at h
    omega
  have hZL : carry Z (i+1) = (2*q i+beta+1)/10 := by
    change (Z i+carry Z i)/10 = (2*q i+beta+1)/10
    rw [hZ,hzLow]
  exact ⟨hQL,hSL,hS,hZ,hZL,hBeta⟩

def FourTailPoint (q : Nat → Nat) (L i : Nat) : Prop :=
    let s := nextColumns q L
    let t := nextColumns s (L+1)
    let r := nextColumns t (L+1)
    (q i=5 ∨ q i=6 ∨ q i=7 ∨ q i=9 ∨ q i=14 ∨ q i=15 ∨ q i=16) ∧
    (s i=9 ∨ s i=10 ∨ s i=11 ∨ s i=14) ∧ carry s (i+1)=1 ∧
    (q i=5 ∨ q i=14 → s i=9 ∧ carry s (L+1-(i+1))=1 ∧
      t i=0 ∧ r i=1+carry t (L+1-(i+1)) ∧ carry t (i+1)=0) ∧
    (q i=6 ∨ q i=15 → s i=10 ∧ t i=1+carry s (L+1-(i+1)) ∧
      r i=3+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry t (i+1)=0) ∧
    (q i=7 ∨ q i=16 → s i=11 ∧ t i=3+carry s (L+1-(i+1)) ∧
      r i=7+2*carry s (L+1-(i+1))+carry t (L+1-(i+1)) ∧
      carry s (L+1-(i+1))+carry t (L+1-(i+1))≤1 ∧ carry t (i+1)=0) ∧
    (q i=9 → carry q (L-(i+1))=1 ∧ carry q (L-i)=1 ∧
      carry q (i+1)=0 ∧ s i=14 ∧ carry s (L+1-(i+1))=0 ∧
      carry t (L+1-(i+1))=0 ∧ t i=9 ∧ r i=9 ∧ carry t (i+1)=1)

def FiveFourOutputProfile (u : Nat → Nat) (L m : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let eta := carry u (L-(m+1))
  let theta := carry T (L-(m+1))
  let phi := carry R (L-(m+1))
  ((u m=5 ∧ T m=11 ∧ R m=2 ∧ Q m=5 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
    (u m=5 ∧ T m=11 ∧ R m=3 ∧ Q m=6 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (u m=5 ∧ T m=11 ∧ R m=3 ∧ Q m=7 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (u m=5 ∧ T m=12 ∧ R m=4 ∧ Q m=9 ∧ eta=1 ∧ theta=0 ∧ phi=1) ∨
    (u m=6 ∧ T m=13 ∧ R m=7 ∧ Q m=14 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (u m=6 ∧ T m=13 ∧ R m=7 ∧ Q m=15 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (u m=6 ∧ T m=14 ∧ R m=8 ∧ Q m=16 ∧ eta=1 ∧ theta=0 ∧ phi=0)) ∧
  (u m=5 ∨ u m=6) ∧
  carry u (m+1)=0 ∧ carry T (m+1)=1 ∧ carry R (m+1)=0 ∧
  eta≤1 ∧ theta≤1 ∧ phi≤1

def FiveFourNextProfile (a e u : Nat → Nat) (A E L i : Nat) : Prop :=
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := (i+1)+1
  let m := j+1
  m<A ∧ m<L ∧ Q j=4 ∧
  carry u m=1 ∧ carry u (L-m)=0 ∧
  carry T m=0 ∧ carry T (L-m)=1 ∧
  carry R m=0 ∧ carry R (L-m)=0 ∧
  FourTailPoint Q L m ∧ FiveFourOutputProfile u L m ∧
  e m=u m+5 ∧ carry e m=0 ∧ carry e (E-m)=1 ∧ carry e (m+1)=1 ∧
  carry a m=1 ∧ a m=u m+9*carry a (A-m) ∧
  carry a (m+1)=carry a (A-m) ∧ carry a (A-m)≤1

private theorem seven_following_scalar
    (x t r q eta theta phi : Nat)
    (_hxLower : 4≤x) (he : eta≤1) (ht : theta≤1) (hp : phi≤1)
    (hxBack : 0=(x+eta)/10)
    (htBack : 1=(t+theta)/10)
    (hrBack : 0=(r+phi)/10)
    (hT : t=(x+1)%10+(x+eta)%10)
    (hR : r=t%10+(t+theta)%10)
    (hQ : q=r%10+(r+phi)%10)
    (hCover : q=5 ∨ q=6 ∨ q=7 ∨ q=9 ∨ q=14 ∨ q=15 ∨ q=16) :
    (x=5 ∧ t=11 ∧ r=2 ∧ q=5 ∧ eta=0 ∧ theta=0 ∧ phi=1) ∨
    (x=5 ∧ t=11 ∧ r=3 ∧ q=6 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (x=5 ∧ t=11 ∧ r=3 ∧ q=7 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (x=5 ∧ t=12 ∧ r=4 ∧ q=9 ∧ eta=1 ∧ theta=0 ∧ phi=1) ∨
    (x=6 ∧ t=13 ∧ r=7 ∧ q=14 ∧ eta=0 ∧ theta=1 ∧ phi=0) ∨
    (x=6 ∧ t=13 ∧ r=7 ∧ q=15 ∧ eta=0 ∧ theta=1 ∧ phi=1) ∨
    (x=6 ∧ t=14 ∧ r=8 ∧ q=16 ∧ eta=1 ∧ theta=0 ∧ phi=0) := by
  have hxLe : x≤9 := by omega
  have hrLe : r≤9 := by omega
  have hQBalance : q=2*r+phi := by omega
  have hxEight : x≤8 := by
    by_cases hNine : x=9
    · have heZero : eta=0 := by omega
      have htNine : t=9 := by omega
      have htOne : theta=1 := by omega
      have hrNine : r=9 := by omega
      have hpZero : phi=0 := by omega
      omega
    · omega
  have hTBalance : t=2*x+1+eta := by omega
  have htLower : 10≤t := by
    by_cases hNine : t=9
    · have htOne : theta=1 := by omega
      have hrNine : r=9 := by omega
      have hpZero : phi=0 := by omega
      omega
    · omega
  have htUpper : t≤18 := by omega
  have hRBalance : r+20=2*t+theta := by omega
  have hxCases : x=5 ∨ x=6 := by omega
  have heCases : eta=0 ∨ eta=1 := by omega
  rcases hxCases with hxFive | hxSix
  · rcases heCases with heZero | heOne
    · have htEleven : t=11 := by omega
      have htCases : theta=0 ∨ theta=1 := by omega
      rcases htCases with htZero | htOne
      · have hrTwo : r=2 := by omega
        have hpOne : phi=1 := by omega
        have hqFive : q=5 := by omega
        exact Or.inl ⟨hxFive,htEleven,hrTwo,hqFive,heZero,htZero,hpOne⟩
      · have hrThree : r=3 := by omega
        have hpCases : phi=0 ∨ phi=1 := by omega
        rcases hpCases with hpZero | hpOne
        · have hqSix : q=6 := by omega
          exact Or.inr (Or.inl ⟨hxFive,htEleven,hrThree,hqSix,heZero,htOne,hpZero⟩)
        · have hqSeven : q=7 := by omega
          exact Or.inr (Or.inr (Or.inl ⟨hxFive,htEleven,hrThree,hqSeven,heZero,htOne,hpOne⟩))
    · have htTwelve : t=12 := by omega
      have htZero : theta=0 := by omega
      have hrFour : r=4 := by omega
      have hpOne : phi=1 := by omega
      have hqNine : q=9 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hxFive,htTwelve,hrFour,hqNine,heOne,htZero,hpOne⟩)))
  · rcases heCases with heZero | heOne
    · have htThirteen : t=13 := by omega
      have htOne : theta=1 := by omega
      have hrSeven : r=7 := by omega
      have hpCases : phi=0 ∨ phi=1 := by omega
      rcases hpCases with hpZero | hpOne
      · have hqFourteen : q=14 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxSix,htThirteen,hrSeven,hqFourteen,heZero,htOne,hpZero⟩))))
      · have hqFifteen : q=15 := by omega
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hxSix,htThirteen,hrSeven,hqFifteen,heZero,htOne,hpOne⟩)))))
    · have htFourteen : t=14 := by omega
      have htZero : theta=0 := by omega
      have hrEight : r=8 := by omega
      have hpZero : phi=0 := by omega
      have hqSixteen : q=16 := by omega
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hxSix,htFourteen,hrEight,hqSixteen,heOne,htZero,hpZero⟩)))))

private theorem incoming_five_six_scalar
    (a e u ab ac eb ec : Nat)
    (ha : a≤18) (he : e≤18) (hac : ac≤1) (hec : ec≤1)
    (hAB : ab=(a+ac)/10) (hEB : eb=(e+ec)/10)
    (hAE : e=(a+1)%10+4+ab)
    (hEU : u=e%10+4+eb) (hu : u=5 ∨ u=6) :
    eb=1 ∧ e=u+5 ∧ a=u+9*ab ∧ (a+1)/10=ab := by
  have habBound : ab≤1 := by omega
  have hebBound : eb≤1 := by omega
  have heLower : 4≤e := by omega
  have hebOne : eb=1 := by
    by_cases hZero : eb=0
    · have heNine : e≤9 := by omega
      omega
    · omega
  have heTen : 10≤e := by
    have heNine : 9≤e := by omega
    by_cases hNine : e=9
    · omega
    · omega
  have hE : e=u+5 := by omega
  have habCases : ab=0 ∨ ab=1 := by omega
  rcases habCases with habZero | habOne
  · have haNine : a≤9 := by omega
    have haEight : a≤8 := by
      by_cases hNine : a=9
      · omega
      · omega
    have hA : a=u := by omega
    refine ⟨hebOne,hE,?_,?_⟩ <;> omega
  · have haNine : 9≤a := by omega
    have haTen : 10≤a := by
      by_cases hNine : a=9
      · omega
      · omega
    have hA : a=u+9 := by omega
    refine ⟨hebOne,hE,?_,?_⟩ <;> omega

private theorem ordinary_four_exit_next
    (q : Nat → Nat) (L j : Nat)
    (hq : Admissible L q) (hj0 : 1≤j) (hnext : j+1<L)
    (hg : carry q L=1)
    (hs0 : carry (nextColumns q L) (L+1)=0)
    (hz0 : carry (nextColumns (nextColumns q L) (L+1)) (L+1)=0)
    (hsmall : nextColumns (nextColumns (nextColumns q L) (L+1)) (L+1) (j+1)≤9)
    (hports : OrdinaryNinePorts q L j)
    (hpoint : OrdinaryNineStepProfile q L j)
    (hfour : q j=4) : FourTailPoint q L (j+1) := by
  let S := nextColumns q L
  let Z := nextColumns S (L+1)
  change carry S (L+1)=0 at hs0
  change carry Z (L+1)=0 at hz0
  change nextColumns Z (L+1) (j+1)≤9 at hsmall
  obtain ⟨hprev,hQL,_hQBprev,hQB,hSL,_hSB,hZL,_hZB⟩ := hports
  change carry S j=0 at hSL
  change carry Z j=1 at hZL
  have hNextBacks := hpoint.2.2.1 hfour
  change carry S (L+1-(j+1))=1 ∧ carry Z (L+1-(j+1))=0 at hNextBacks
  have hOld := ordinary_exit_profile q L j hq hj0 (by omega) hg hs0
    hprev hQL hQB hSL hZL (by omega)
  obtain ⟨hQLNext,hSLNext,_hSAt,_hZAt,hZLFormula,_hBeta⟩ := hOld
  change carry S (j+1)=1 at hSLNext
  have hZLNext : carry Z (j+1)=1 := by
    change carry Z (j+1)=(2*q j+carry S (L+1-(j+1))+1)/10 at hZLFormula
    rw [hfour,hNextBacks.1] at hZLFormula
    exact hZLFormula
  have hIndex : (j+1)-1=j := by omega
  have hPrevious : q ((j+1)-1)=4 := by simpa only [hIndex] using hfour
  have hPreviousBack : carry q (L-((j+1)-1))=0 := by
    simpa only [hIndex] using hQB
  exact Q1127161716FourTailStep.growth_two_nongrowths_four_tail_step
    q L (j+1) hq (by omega) hnext hg hs0 hz0 hPrevious hQLNext hPreviousBack
    hSLNext hNextBacks.1 hZLNext hNextBacks.2 hsmall

private theorem physical_five_four_next
    (u : Nat → Nat) (L m : Nat) (hu : Admissible L u) (hm : m<L)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hUL : carry u m=1) (hUB : carry u (L-m)=0)
    (hTL : carry (nextColumns u L) m=0)
    (hTB : carry (nextColumns u L) (L-m)=1)
    (hRL : carry (nextColumns (nextColumns u L) L) m=0)
    (hRB : carry (nextColumns (nextColumns u L) L) (L-m)=0)
    (hLower : 4≤u m)
    (hCover : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      Q m=5 ∨ Q m=6 ∨ Q m=7 ∨ Q m=9 ∨ Q m=14 ∨ Q m=15 ∨ Q m=16) :
    FiveFourOutputProfile u L m := by
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry T m=0 at hTL
  change carry T (L-m)=1 at hTB
  change carry R m=0 at hRL
  change carry R (L-m)=0 at hRB
  change Q m=5 ∨ Q m=6 ∨ Q m=7 ∨ Q m=9 ∨ Q m=14 ∨ Q m=15 ∨ Q m=16 at hCover
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have hT : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hR : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hT
  have hEta := carry_bounded u L hu.2.2.1 (L-(m+1)) (Nat.sub_le _ _)
  have hTheta := carry_bounded T L hT.2.2.1 (L-(m+1)) (Nat.sub_le _ _)
  have hPhi := carry_bounded R L hR.2.2.1 (L-(m+1)) (Nat.sub_le _ _)
  have hUBack := back_equation u L m hu hm
  have hTBack := back_equation T L m hT hm
  have hRBack := back_equation R L m hR hm
  rw [hUB] at hUBack
  rw [hTB] at hTBack
  rw [hRB] at hRBack
  have hIndex : L-1-m=L-(m+1) := by omega
  have hUOut := folded_emission_no_overflow u L m hm hu.2.2.2.1 hU0
  have hTOut := folded_emission_no_overflow T L m hm hT.2.2.2.1 hT0
  have hROut := folded_emission_no_overflow R L m hm hR.2.2.2.1 hR0
  rw [hIndex] at hUOut hTOut hROut
  change T m=(u m+carry u m)%10+(u m+carry u (L-(m+1)))%10 at hUOut
  change R m=(T m+carry T m)%10+(T m+carry T (L-(m+1)))%10 at hTOut
  change Q m=(R m+carry R m)%10+(R m+carry R (L-(m+1)))%10 at hROut
  rw [hUL] at hUOut
  simp only [hTL,Nat.add_zero] at hTOut
  simp only [hRL,Nat.add_zero] at hROut
  have hRows := seven_following_scalar (u m) (T m) (R m) (Q m)
    (carry u (L-(m+1))) (carry T (L-(m+1))) (carry R (L-(m+1)))
    hLower hEta hTheta hPhi hUBack hTBack hRBack hUOut hTOut hROut hCover
  have hUCover : u m=5 ∨ u m=6 := by
    rcases hRows with h1 | h2 | h3 | h4 | h5 | h6 | h7
    · exact Or.inl h1.1
    · exact Or.inl h2.1
    · exact Or.inl h3.1
    · exact Or.inl h4.1
    · exact Or.inr h5.1
    · exact Or.inr h6.1
    · exact Or.inr h7.1
  have hTBounds : 11≤T m ∧ T m≤14 := by
    rcases hRows with h1 | h2 | h3 | h4 | h5 | h6 | h7 <;> omega
  have hRBound : R m≤8 := by
    rcases hRows with h1 | h2 | h3 | h4 | h5 | h6 | h7 <;> omega
  have hULNext : carry u (m+1)=0 := by
    change (u m+carry u m)/10=0
    rw [hUL]
    omega
  have hTLNext : carry T (m+1)=1 := by
    change (T m+carry T m)/10=1
    rw [hTL,Nat.add_zero]
    omega
  have hRLNext : carry R (m+1)=0 := by
    change (R m+carry R m)/10=0
    rw [hRL,Nat.add_zero]
    omega
  exact ⟨hRows,hUCover,hULNext,hTLNext,hRLNext,hEta,hTheta,hPhi⟩

private theorem incoming_five_four_next
    (a e u : Nat → Nat) (A E L j : Nat)
    (ha : Admissible A a) (he : Admissible E e)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ n, n<E → nextColumns a A n=e n)
    (heu : ∀ n, n<L → nextColumns e E n=u n)
    (hroom : j+1<A)
    (hA14 : a j=14) (hAB : carry a (A-j)=1)
    (hAL : carry a (j+1)=1)
    (hE4 : e j=4) (hEB : carry e (E-j)=0)
    (hELow : carry e (j+1)=0)
    (hUCover : u (j+1)=5 ∨ u (j+1)=6) :
    e (j+1)=u (j+1)+5 ∧ carry e (E-(j+1))=1 ∧
    carry e ((j+1)+1)=1 ∧
    a (j+1)=u (j+1)+9*carry a (A-(j+1)) ∧
    carry a ((j+1)+1)=carry a (A-(j+1)) ∧ carry a (A-(j+1))≤1 := by
  have hmE : j+1<E := by omega
  have hmL : j+1<L := by omega
  have hIndex : (j+1)-1=j := by omega
  have hAGrow := growth_identity a A (j+1) ha hag (by omega) hroom
  rw [hIndex,hae (j+1) hmE,hA14,hAB] at hAGrow
  have hEGrow := growth_identity e E (j+1) he heg (by omega) hmE
  rw [hIndex,heu (j+1) hmL,hE4,hEB] at hEGrow
  have hAOut : output a (j+1)=(a (j+1)+1)%10 := by
    simp only [output,hAL]
  have hEOut : output e (j+1)=e (j+1)%10 := by
    simp only [output,hELow,Nat.add_zero]
  rw [hAOut] at hAGrow
  rw [hEOut] at hEGrow
  have hAEq : e (j+1)=(a (j+1)+1)%10+4+carry a (A-(j+1)) := by omega
  have hEUq : u (j+1)=e (j+1)%10+4+carry e (E-(j+1)) := by omega
  have hABack := back_equation a A (j+1) ha hroom
  have hEBack := back_equation e E (j+1) he hmE
  have hANext := carry_bounded a A ha.2.2.1 (A-((j+1)+1)) (Nat.sub_le _ _)
  have hENext := carry_bounded e E he.2.2.1 (E-((j+1)+1)) (Nat.sub_le _ _)
  have hABound := carry_bounded a A ha.2.2.1 (A-(j+1)) (Nat.sub_le _ _)
  obtain ⟨hEBOne,hEValue,hAValue,hALValue⟩ := incoming_five_six_scalar
    (a (j+1)) (e (j+1)) (u (j+1))
    (carry a (A-(j+1))) (carry a (A-((j+1)+1)))
    (carry e (E-(j+1))) (carry e (E-((j+1)+1)))
    (ha.2.2.1 (j+1) hroom) (he.2.2.1 (j+1) hmE) hANext hENext
    hABack hEBack hAEq hEUq hUCover
  have hELNext : carry e ((j+1)+1)=1 := by
    change (e (j+1)+carry e (j+1))/10=1
    rw [hELow,Nat.add_zero]
    omega
  have hALNext : carry a ((j+1)+1)=carry a (A-(j+1)) := by
    change (a (j+1)+carry a (j+1))/10=carry a (A-(j+1))
    rw [hAL]
    exact hALValue
  exact ⟨hEValue,hEBOne,hELNext,hAValue,hALNext,hABound⟩

private theorem next_room (A i : Nat) (h : i+1<A/2) :
    ((i+1)+1)+1<A := by omega

theorem same_rows_five_following_four_or_nine
    (a e u : Nat → Nat) (A E L i : Nat)
    (ha : Admissible A a) (he : Admissible E e) (hu : Admissible L u)
    (hAE : E=A+1) (hEL : L=E+1)
    (hag : carry a A=1) (heg : carry e E=1)
    (hae : ∀ m, m<E → nextColumns a A m=e m)
    (heu : ∀ m, m<L → nextColumns e E m=u m)
    (hU0 : carry u L=0)
    (hT0 : carry (nextColumns u L) L=0)
    (hR0 : carry (nextColumns (nextColumns u L) L) L=0)
    (hQg : carry (nextColumns (nextColumns (nextColumns u L) L) L) L=1)
    (hS0 : carry (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)=0)
    (hZ0 : carry (nextColumns (nextColumns (nextColumns (nextColumns (nextColumns u L) L) L) L) (L+1)) (L+1)=0)
    (hSmall : let Q := nextColumns (nextColumns (nextColumns u L) L) L
      ∀ m, m<L+1 → nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) m≤9)
    (hBefore : i+1<A/2)
    (hProfile : FiveFollowingProfile a e u A E L i) :
    (FiveFollowingProfile a e u A E L i ∧
    (nextColumns (nextColumns (nextColumns u L) L) L ((i+1)+1)=9 →
      FiveNineReturnProfile a e u A E L i)) ∧
    (let Q := nextColumns (nextColumns (nextColumns u L) L) L
     let j := (i+1)+1
     (Q j=4 ∨ Q j=9) ∧ (Q j=4 → FiveFourNextProfile a e u A E L i)) := by
  have hParent := same_rows_five_nine_returns_original_state a e u A E L i
    ha he hu hAE hEL hag heg hae heu hU0 hT0 hR0 hQg hS0 hZ0 hSmall hBefore hProfile
  let T := nextColumns u L
  let R := nextColumns T L
  let Q := nextColumns R L
  let j := (i+1)+1
  change carry T L=0 at hT0
  change carry R L=0 at hR0
  change carry Q L=1 at hQg
  change carry (nextColumns Q L) (L+1)=0 at hS0
  change carry (nextColumns (nextColumns Q L) (L+1)) (L+1)=0 at hZ0
  change (∀ n, n<L+1 → nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) n≤9) at hSmall
  obtain ⟨hA14,hE4,_hU10,_hAL,hAB,hALNext,hELNext,hEB,
    hPorts,hPoint,hCover,hUL,hTL,hRL,hOutputs⟩ := hProfile
  change a j=14 at hA14
  change e j=4 at hE4
  change carry a (A-j)=1 at hAB
  change carry a (j+1)=1 at hALNext
  change carry e (j+1)=0 at hELNext
  change carry e (E-j)=0 at hEB
  change OrdinaryNinePorts Q L j at hPorts
  change OrdinaryNineStepProfile Q L j at hPoint
  change Q j=2 ∨ Q j=4 ∨ Q j=9 at hCover
  change carry u (j+1)=1 at hUL
  change carry T (j+1)=0 at hTL
  change carry R (j+1)=0 at hRL
  have hmA : j+1<A := next_room A i hBefore
  have hmE : j+1<E := by omega
  have hmL : j+1<L := by omega
  have hj0 : 1≤j := by dsimp [j]; omega
  have wU : nextWidth u L=L := by simp [nextWidth,hU0]
  have wT : nextWidth T L=L := by simp [nextWidth,hT0]
  have wR : nextWidth R L=L := by simp [nextWidth,hR0]
  have hTAdm : Admissible L T := by
    simpa only [wU] using NormalizationBridge.admissible_next u L hu
  have hRAdm : Admissible L R := by
    simpa only [wT] using NormalizationBridge.admissible_next T L hTAdm
  have hQAdm : Admissible L Q := by
    simpa only [wR] using NormalizationBridge.admissible_next R L hRAdm
  have hNextSmall : nextColumns (nextColumns (nextColumns Q L) (L+1)) (L+1) (j+1)≤9 :=
    hSmall (j+1) (by omega)
  have hNotTwo : Q j≠2 := by
    intro hTwo
    exact Q1127161716OrdinaryTwoExitExclusion.ordinary_two_exit_impossible
      Q L j hQAdm hj0 hmL hQg hS0 hZ0 hNextSmall hPorts hPoint hTwo
  have hFourOrNine : Q j=4 ∨ Q j=9 := by omega
  refine ⟨hParent,hFourOrNine,?_⟩
  intro hQFour
  change Q j=4 at hQFour
  have hBacks : carry u (L-(j+1))=0 ∧ carry T (L-(j+1))=1 ∧
      carry R (L-(j+1))=0 := by
    rcases hOutputs with hSmallArm | hNineArm
    · obtain ⟨hEta,_hT,hPhi,_hR,hBalance,_hCases⟩ := hSmallArm
      change Q j=2+2*carry T (L-(j+1)) at hBalance
      have hTheta : carry T (L-(j+1))=1 := by omega
      exact ⟨hEta,hTheta,hPhi⟩
    · obtain ⟨_hEta,_hTheta,_hPhi,_hT,_hR,hNine⟩ := hNineArm
      change Q j=9 at hNine
      exact False.elim (by omega)
  have hFour := ordinary_four_exit_next Q L j hQAdm hj0 hmL hQg hS0 hZ0
    hNextSmall hPorts hPoint hQFour
  have hPrevious : (j+1)-1=j := by omega
  have hEGrow := growth_identity e E (j+1) he heg (by omega) hmE
  rw [hPrevious,heu (j+1) hmL,hE4,hEB] at hEGrow
  have hLower : 4≤u (j+1) := by omega
  have hNext := physical_five_four_next u L (j+1) hu hmL hU0 hT0 hR0
    hUL hBacks.1 hTL hBacks.2.1 hRL hBacks.2.2 hLower hFour.1
  obtain ⟨hEValue,hEBOne,hELNextNext,hAValue,hALNextNext,hABound⟩ :=
    incoming_five_four_next a e u A E L j ha he hAE hEL hag heg hae heu hmA
      hA14 hAB hALNext hE4 hEB hELNext hNext.2.1
  exact ⟨hmA,hmL,hQFour,hUL,hBacks.1,hTL,hBacks.2.1,hRL,hBacks.2.2,
    hFour,hNext,hEValue,hELNext,hEBOne,hELNextNext,hALNext,hAValue,hALNextNext,hABound⟩

#print axioms P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing.same_rows_five_following_four_or_nine

end P196.Direct196Nongrowth.ElevenSixFourteenSwappedRFiveFourFollowing
