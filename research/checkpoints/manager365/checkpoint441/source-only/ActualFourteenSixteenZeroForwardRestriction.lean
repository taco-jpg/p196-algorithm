import P196.Direct196Nongrowth.ActualFourteenSixteenReducedModes

/- SOURCE_ONLY_UNCOMPILED.
SAME enclosing beta0/third3/fourth9 actual history excludes lambda0 and
zeta1/xi1. Three profiles and C0 remain. No F3 value is assumed.
No earlier row, raw clock or range premise is introduced. -/
namespace Direct196Nongrowth.ActualFourteenSixteenZeroForwardRestriction

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open Direct196Nongrowth.ActualFourteenSixteenReducedModes

set_option autoImplicit false
set_option Elab.async false

/- Two literal private actual-state donors from3c389. -/
private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_admissible (t : Nat) :
    Admissible (ActualWidth t) (ActualColumns t) := by
  exact CarryHistory.iterPairs_admissible (columnSum SeedDigits 3) 3 t
    (NormalizationBridge.canonical_admissible 196 SeedDigits 3 seed_canonical)

def ZeroFourthForwardAt (u : Nat) : Prop :=
  let r := u-17
  let R := ActualColumns r
  let S := ActualColumns (r-1)
  let T := ActualColumns (r-2)
  let A := ActualColumns (r-3)
  let N := ActualWidth (r-1)
  let K := ActualWidth (r-3)
  let beta := carry S (N-2)
  let zeta := carry A (K-3)
  let kappa := carry A (K-4)
  let xi := carry T (N-4)
  let lambda := carry (ActualColumns (u-15)) (ActualWidth (u-15)-3)
  EightZeroFourFourteenPortsAt u ∧ ActualColumns (u-16) 1=14 ∧
  beta=0 ∧ A 2=3 ∧ A 3=9 ∧ lambda=1 ∧
  ((zeta=0 ∧ kappa=0 ∧ xi=0 ∧ T 3=12 ∧ S 3=5 ∧ R 3=7) ∨
   (zeta=0 ∧ kappa=0 ∧ xi=1 ∧ T 3=12 ∧ S 3=6 ∧ R 3=8) ∨
   (zeta=1 ∧ kappa=1 ∧ xi=0 ∧ T 3=13 ∧ S 3=7 ∧ R 3=9))

theorem same_beta_zero_three_nine_forward
    (u : Nat) (held : EightZeroFourFourteenPortsAt u)
    (qFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1))
      (ActualWidth ((u-17)-1)-2)=0)
    (third : ActualColumns ((u-17)-3) 2=3)
    (fourth : ActualColumns ((u-17)-3) 3=9) :
    ZeroFourthForwardAt u := by
  let r := u-17
  let R := ActualColumns r
  let S := ActualColumns (r-1)
  let T := ActualColumns (r-2)
  let A := ActualColumns (r-3)
  let N := ActualWidth (r-1)
  let K := ActualWidth (r-3)
  let beta := carry S (N-2)
  let eta := carry S (N-3)
  let delta := carry A (K-2)
  let zeta := carry A (K-3)
  let kappa := carry A (K-4)
  let xi := carry T (N-4)
  let P := ActualColumns (u-15)
  let M := ActualWidth (u-15)
  let lambda := carry P (M-3)
  change beta=0 at zero
  change A 2=3 at third
  change A 3=9 at fourth
  have selected := held.2 qFourteen
  have data := selected.2.1
  change ElevenFiveFourteenPortsAt (r-1) at data
  dsimp only [ElevenFiveFourteenPortsAt] at data
  have tIndex : (r-1)-1=r-2 := by omega
  have aIndex : (r-1)-2=r-3 := by omega
  rw [tIndex,aIndex] at data
  obtain ⟨_pRoom,_tWidth,_aRoom,_aWidth,_tAd,_tFlat,_tMap,
    _tHead,_tOrdOne,_tRefOne,_tSecond,_tOrdTwo,_tRefTwo,
    _tThird,_tOrdThree,_tRefThree,_aAd,_aGrow,_aMap,_aHead,_aOrdOne,
    _epsilonBound,_deltaBound,zetaBound,kappaBound,xiBound,
    _aSecond,_aOrdTwo,_aDelayOne,_aDelayTwo,aThird,_aOrdThree,
    aDelayThree,_tFourth,_tOrdFour,_tRefFour,aFourth,_aOrdFour,
    aRefFour,_aDelayFour⟩ := data
  change zeta≤1 at zetaBound
  change kappa≤1 at kappaBound
  change xi≤1 at xiBound
  change A 2=3+5*beta+9*delta at aThird
  change extended A K (K-3)+delta=3+5*beta+zeta at aDelayThree
  change T 3=(A 3+delta)%10+extended A K (K-3) at aFourth
  change zeta=(A 3+kappa)/10 at aRefFour
  have deltaZero : delta=0 := by omega
  have equalBits : zeta=kappa := by omega
  have tFourth : T 3=12+zeta := by omega
  have fourthData := selected.2.2.1
  change GrowingFourteenFourthAt r at fourthData
  dsimp only [GrowingFourteenFourthAt] at fourthData
  have etaEq : eta=beta := fourthData.1
  have coupled : S 3+19=2*T 3+xi+20*beta := fourthData.2.2.1
  have sFourth : S 3=5+2*zeta+xi := by omega
  have before := selected.1.1
  change TwoSevenSevenGrowingAt r at before
  dsimp only [TwoSevenSevenGrowingAt] at before
  obtain ⟨_rRoom,_sRoom,_sWidth,_sAd,_sGrow,_sMap,_sHead,_sOrdOne,
    _alphaBound,_betaBound,_etaBound,_oldSecond,_sOrdTwo,_sOrdThree,
    _sOrdFour,_delayOne,_delayTwo,_refFour,_delayFour,modes⟩ := before
  have sToR : S 3+2=R 3+9*eta := by
    rcases modes with zeroMode | firstMode | secondMode <;> omega
  have rFourth : R 3=7+2*zeta+xi := by omega
  have ranges : 5≤R 3 ∧ R 3≤9 ∧ (lambda=0 → R 3≤6) := by
    have history := held.1.1
    dsimp only [EightZeroFourHistoryPortsAt] at history
    obtain ⟨_rAd,_rMap,_qRanges,routes⟩ := history
    rcases routes with flat | growing
    · obtain ⟨_flat,_width,_head,_ordinary,_reflected,alternatives⟩ := flat
      rcases alternatives with nine | fourteen
      · have qNine : ActualColumns (u-16) 1=9 := nine.1
        omega
      · obtain ⟨_qFourteen,_second,_third,_ordinaryTwo,_ordinaryThree,
          _reflectedTwo,_reflectedThree,lower,upper,_ordinaryFour,
          _fourth,_joint,lambdaZero,_lambdaOne,_actualEarlier⟩ := fourteen
        change 5≤R 3 at lower
        change R 3≤9 at upper
        change (lambda=0 → R 3≤6) at lambdaZero
        exact ⟨lower,upper,lambdaZero⟩
    · have qNine : ActualColumns (u-16) 1=9 := growing.2.2.2.1
      omega
  have pAd := actual_admissible (u-15)
  change Admissible M P at pAd
  have lambdaBound : lambda≤1 :=
    carry_bounded P M pAd.2.2.1 (M-3) (by omega)
  have lambdaOne : lambda=1 := by
    by_cases isZero : lambda=0
    · have cap := ranges.2.2 isZero
      omega
    · omega
  change EightZeroFourFourteenPortsAt u ∧ ActualColumns (u-16) 1=14 ∧
    beta=0 ∧ A 2=3 ∧ A 3=9 ∧ lambda=1 ∧
    ((zeta=0 ∧ kappa=0 ∧ xi=0 ∧ T 3=12 ∧ S 3=5 ∧ R 3=7) ∨
     (zeta=0 ∧ kappa=0 ∧ xi=1 ∧ T 3=12 ∧ S 3=6 ∧ R 3=8) ∨
     (zeta=1 ∧ kappa=1 ∧ xi=0 ∧ T 3=13 ∧ S 3=7 ∧ R 3=9))
  refine ⟨held,qFourteen,zero,third,fourth,lambdaOne,?_⟩
  omega

end Direct196Nongrowth.ActualFourteenSixteenZeroForwardRestriction
