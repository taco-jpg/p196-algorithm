import P196.Direct196Nongrowth.ActualFourteenSixteenReducedModes

/- SOURCE_ONLY_UNCOMPILED.
SAME original beta0 fourth selector. No C0/C14 exclusion is claimed.
The entire immediate original17 result stays first, with no new raw premise.
F fourth remains variable; no fixed-nine assumption is used.
-/
namespace Direct196Nongrowth.ActualBetaZeroSixteenFourthPorts

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst
open Direct196Nongrowth.TwoEntry1191ZeroFourteenTen
open Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor
open Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven
open Direct196Nongrowth.TwoEntry1191ZeroEightAncestor
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
open Direct196Nongrowth.ActualFourteenSevenSixteenAncestry
open Direct196Nongrowth.TwoEntry1191ZeroNinePredecessor
open Direct196Nongrowth.TwoEntry1191ZeroTenOrigins
open Direct196Nongrowth.TwoEntry1191ZeroTenFourth
open Direct196Nongrowth.TwoEntry1191ZeroTenReturn
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196History100
open Direct196Nongrowth.TwoEntry1191Deviation
open Direct196Nongrowth.TwoEntry1191ZeroEarlier
open Direct196Nongrowth.TwoEntry1191ZeroFlatReturn
open Direct196Nongrowth.TwoEntry1191ZeroFlatOneExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFlatSeven
open Direct196Nongrowth.TwoEntry1191ZeroTenLate
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

open Direct196Nongrowth.ActualThreeElevenThirdBound

open Direct196Nongrowth.ActualThreeTwoExcluded

open Direct196Nongrowth.ActualThreeFourThirdModes


open Direct196Nongrowth.ActualThreeElevenFifteenFourthExcluded
open Direct196Nongrowth.ActualSixteenTenFiveExcluded


open Direct196Nongrowth.ActualFourteenSixteenReducedModes

theorem reduced_three_fourth_eq_nine
    (s K : Nat) (v : Nat → Nat)
    (third : columnSum v K 2=3)
    (fourth : columnSum v K 3=8 ∨ columnSum v K 3=9 ∨
      columnSum v K 3=17 ∨ columnSum v K 3=18)
    (held : FourteenSixteenReducedHistory s K v) :
    columnSum v K 3=9 := by
  obtain ⟨w,u,J,wCan,wMap,wFlat,_wHead,_wSecond,cCan,cMap,_cImage,
    width,cGrow,_cHead,_cSecond,cRoom,wLowThree,_wRefTwo,
    _cLowOne,_cLowTwo,_cRefOne,modes⟩ := held
  rcases modes with ⟨_aThree,_wOne,wRefThree,cZero,cLowThree,_cRefTwo⟩ |
    ⟨aTwelve,_wSix,_wRefThree,_cFourteen,_cLowThree,_cRefTwo⟩
  · let A := columnSum v K
    let W := columnSum w K
    let C := columnSum u J
    have wAd : Admissible K W :=
      NormalizationBridge.canonical_admissible _ _ _ wCan
    have cAd : Admissible J C :=
      NormalizationBridge.canonical_admissible _ _ _ cCan
    have cRefThreeBound := cMap.carry_bounds (J-3) (by omega)
    have delay := folded_delay_update C J 2 (by omega) cAd.2.2.2.1
    change extended C J (J-3)=(C 2+carry C (J-3))%10 at delay
    rw [cZero] at delay
    have exactDelay : extended C J (J-3)=carry C (J-3) := by omega
    have cFourthMap : nextColumns C J 3=W 3 := cMap.columns 3 (by omega)
    have cFourthEmission := folded_emission_overflow C J 3 (by omega) cGrow
    rw [cFourthMap,cLowThree,exactDelay] at cFourthEmission
    have wFourthLeTen : W 3≤10 := by omega
    have wRefFourBound := wMap.carry_bounds (K-4) (by omega)
    have wCells := folded_carry_transition W K 3 (by omega) wAd.2.2.2.1
    have wOrdinary := wCells.1
    have wReflected := wCells.2
    rw [wLowThree] at wOrdinary
    rw [show K-1-3=K-4 by omega,wRefThree] at wReflected
    have wFourthMap : nextColumns W K 3=A 3 := wMap.columns 3 (by omega)
    have wFourthEmission := next_column_no_overflow W K 3 (by omega)
      wAd.2.2.2.1 wFlat
    rw [show K-1-3=K-4 by omega,wFourthMap,wLowThree,wRefThree]
      at wFourthEmission
    rcases fourth with eight | nine | seventeen | eighteen <;> omega
  · omega

def BetaZeroSixteenFourthAt (r : Nat) : Prop :=
  BetaZeroSixteenReducedAt r ∧
  (carry (ActualColumns (r-1)) (ActualWidth (r-1)-2)=0 →
    ((ActualColumns (r-3) 2=3 ∧ ActualColumns (r-3) 3=9 ∧
      carry (ActualColumns (r-3)) (ActualWidth (r-3)-2)=0) ∨
     (ActualColumns (r-3) 2=12 ∧
      carry (ActualColumns (r-3)) (ActualWidth (r-3)-2)=1 ∧
      (ActualColumns (r-3) 3=8 ∨ ActualColumns (r-3) 3=17 ∨
        ActualColumns (r-3) 3=18))))

theorem same_beta_zero_sixteen_fourth_ports
    (r : Nat) (held : BetaZeroSixteenReducedAt r) :
    BetaZeroSixteenFourthAt r := by
  refine ⟨held,?_⟩
  intro zero
  obtain ⟨_sixteen,v,vCan,columns,reduced⟩ := held.2 zero
  have base := held.1.1.1
  let S := ActualColumns (r-1)
  let T := ActualColumns (r-2)
  let A := ActualColumns (r-3)
  let N := ActualWidth (r-1)
  let K := ActualWidth (r-3)
  let beta := carry S (N-2)
  let delta := carry A (K-2)
  let zeta := carry A (K-3)
  let kappa := carry A (K-4)
  change beta=0 at zero
  have data := base.2.1
  dsimp only [ElevenFiveFourteenPortsAt] at data
  rw [show (r-1)-1=r-2 by omega,show (r-1)-2=r-3 by omega] at data
  obtain ⟨_pRoom,_tWidth,aRoom,_aWidth,_tAd,_tFlat,_tMap,
    _tHead,_tOrdOne,_tRefOne,_tSecond,_tOrdTwo,_tRefTwo,
    _tThird,_tOrdThree,_tRefThree,aAd,_aGrow,_aMap,_aHead,_aOrdOne,
    _epsilonBound,deltaBound,zetaBound,kappaBound,_xiBound,
    _aSecond,_aOrdTwo,_aDelayOne,_aDelayTwo,aThird,_aOrdThree,
    aDelayThree,_tFourth,_tOrdFour,_tRefFour,aFourth,_aOrdFour,
    aRefFour,_aDelayFour⟩ := data
  change 4≤K at aRoom
  change Admissible K A at aAd
  change delta≤1 at deltaBound
  change zeta≤1 at zetaBound
  change kappa≤1 at kappaBound
  change A 2=3+5*beta+9*delta at aThird
  change extended A K (K-3)+delta=3+5*beta+zeta at aDelayThree
  change T 3=(A 3+delta)%10+extended A K (K-3) at aFourth
  change zeta=(A 3+kappa)/10 at aRefFour
  have fourthData := base.2.2.1
  dsimp only [GrowingFourteenFourthAt] at fourthData
  have tBounds : 11≤T 3 ∧ T 3≤13 := fourthData.2.2.2.1 zero
  have aBound := aAd.2.2.1 3 (by omega)
  have deltaCases : delta=0 ∨ delta=1 := by omega
  rcases deltaCases with deltaZero | deltaOne
  · have aThree : A 2=3 := by omega
    have aModes : A 3=8 ∨ A 3=9 ∨ A 3=17 ∨ A 3=18 := by omega
    have sourceThree : columnSum v K 2=3 :=
      (columns 2 (by omega)).trans aThree
    have sourceModes : columnSum v K 3=8 ∨ columnSum v K 3=9 ∨
        columnSum v K 3=17 ∨ columnSum v K 3=18 := by
      rw [columns 3 (by omega)]
      exact aModes
    have sourceNine := reduced_three_fourth_eq_nine (r-3) K v
      sourceThree sourceModes reduced
    rw [columns 3 (by omega)] at sourceNine
    exact Or.inl ⟨aThree,sourceNine,deltaZero⟩
  · have aTwelve : A 2=12 := by omega
    have aModes : A 3=8 ∨ A 3=17 ∨ A 3=18 := by omega
    exact Or.inr ⟨aTwelve,deltaOne,aModes⟩

def FourteenBetaZeroSixteenFourthAt (u : Nat) : Prop :=
  FourteenBetaZeroSixteenReducedAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    ActualColumns (u-16) 1=14 → BetaZeroSixteenFourthAt (u-17))

theorem same_growing_beta_zero_sixteen_fourth_ports
    (u : Nat) (held : FourteenBetaZeroSixteenReducedAt u) :
    FourteenBetaZeroSixteenFourthAt u := by
  refine ⟨held,?_⟩
  intro secondOne supplied epsilonZero alphaFourteen
  exact same_beta_zero_sixteen_fourth_ports (u-17)
    (held.2 secondOne supplied epsilonZero alphaFourteen)

def SuppliedBetaZeroSixteenFourthAt (t : Nat) : Prop :=
  SuppliedBetaZeroSixteenReducedAt t ∧
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenBetaZeroSixteenFourthAt (b-3))

theorem same_supplied_beta_zero_sixteen_fourth_ports
    (t : Nat) (previous : SuppliedBetaZeroSixteenReducedAt t) :
    SuppliedBetaZeroSixteenFourthAt t := by
  refine ⟨previous,?_⟩
  intro r count s b clock zero origin earlier held
  have joined := previous.2 r count s b clock zero origin earlier held
  refine ⟨joined.1,joined.2.1,?_⟩
  intro growing
  exact same_growing_beta_zero_sixteen_fourth_ports (b-3)
    (joined.2.2 growing)

theorem same_supplied_k2_1191_beta_zero_sixteen_fourth_ports
    (t L : Nat) (d : Nat → Nat)
    (time : 110≤t) (canonical : Canonical (orbit 196 t) d L)
    (minimal : ∀ u, u≤t → ¬ Palindrome (orbit 196 u))
    (palindrome : Palindrome (orbit 196 (t+1)))
    (W : Nat) (e g : Nat → Nat)
    (flat : carry (columnSum d L) L=0)
    (low : ∀ i, i<L → columnSum d L i≤9)
    (incoming : Canonical (orbit 196 (t-2)) g W)
    (growing : carry (columnSum g W) W=1)
    (later : ∀ u, t-2<u → u≤t → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 u) f K → carry (columnSum f K) K=0)
    (profile : IncomingEntryProfiledRun t L 2 W d e g)
    (prefix1191 : columnSum g W 0=11 ∧ columnSum g W 1=9 ∧
      columnSum g W 2=1) :
    ((((((((((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
    6≤W ∧ W+1=L ∧ SourceGuard (columnSum g W) W ∧
    ∃ w : Nat → Nat,
      Canonical (orbit 196 (t-3)) w W ∧
      SameIncomingDigits w g W W ∧ carry (columnSum w W) W=0 ∧
      Predecessor1191Ports (columnSum w W) W ∧
      (∀ i, 3≤i → i<W →
        AlternatingBefore (columnSum g W) i →
        columnSum g W i≠(if i%2=0 then 1 else 8) →
        DeviationPorts (columnSum w W) (columnSum g W) W i) ∧
      (columnSum g W 3=0 →
        columnSum w W 1=9 ∧ columnSum w W 3=9 ∧
        carry (columnSum w W) 4=1 ∧
        carry (columnSum w W) (W-4)=1 ∧
        carry (columnSum w W) (W-3)=1) ∧
      (∀ c, W=2*c →
        (∀ j, 2≤j → 2*j<W →
          columnSum g W j=(if j%2=0 then 1 else 8)) →
        EvenCenterPorts (columnSum w W) (columnSum g W) W c ∧
        columnSum e L c=2 ∧ columnSum d L c=6) ∧
      (columnSum g W 3=0 → ActualEarlierFiveNineTenNineAt t W w) ∧
      (columnSum g W 3=0 → ActualEarlierFlatReturnAt t W w g) ∧
      (columnSum g W 3=0 → ActualEarlierFlatNoFourAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenLateAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenReturnAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenNoPositiveAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFlatSevenOriginsAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierNinePredecessorAt t W w g)
      ∧ (columnSum g W 3=0 → ActualEarlierFiveStepAt t W w g)
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t) ∧ SuppliedEightZeroFlatFourAt t) ∧ SuppliedEightZeroFourHistoryAt t) ∧ SuppliedEightZeroFourFiveAt t) ∧ SuppliedEightZeroFourFourteenAt t) ∧ SuppliedBetaZeroSevenAt t) ∧ SuppliedBetaZeroSevenExcludedAt t) ∧ SuppliedBetaZeroSixteenReducedAt t) ∧ SuppliedBetaZeroSixteenFourthAt t := by
  have whole := same_supplied_k2_1191_beta_zero_sixteen_reduced
    t L d time canonical minimal palindrome W e g flat low incoming growing later profile prefix1191
  exact ⟨whole,same_supplied_beta_zero_sixteen_fourth_ports t whole.2⟩

end Direct196Nongrowth.ActualBetaZeroSixteenFourthPorts
