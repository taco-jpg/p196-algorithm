import P196.Direct196Nongrowth.ActualThreeElevenFifteenFourthExcluded
import P196.Direct196Nongrowth.ActualSixteenTenFiveExcluded

/- SOURCE_ONLY_UNCOMPILED.
Actual16/10/9 fourth bound and SAME original beta0 reduction to Cthird0/14.
Whole immediate parent result stays first; neither remaining arm is excluded.
All guards derive from the original caller. No new representative or raw premise.
-/
namespace Direct196Nongrowth.ActualFourteenSixteenReducedModes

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

theorem actual_sixteen_ten_nine_fourth_le_seventeen
    (s K : Nat) (v : Nat → Nat) (time : 1≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 4≤K) (head : columnSum v K 0=16)
    (second : columnSum v K 1=10) (third : columnSum v K 2=9) :
    columnSum v K 3≤17 := by
  obtain ⟨d,dCan,dMap,dFlat,dHead,dLowOne,dRefOne,dLowTwo,dSecond⟩ :=
    actual_even_half_predecessor s K 8 10 v time canonical (by omega)
      head second (Or.inr (Or.inr rfl)) (by intro impossible; omega)
  let D := columnSum d K
  have dAd : Admissible K D :=
    NormalizationBridge.canonical_admissible _ _ _ dCan
  have dRefTwoBound := dMap.carry_bounds (K-2) (by omega)
  have dSecondFive : D 1=5 := by omega
  have dRefTwo : carry D (K-2)=0 := by omega
  have thirdCells := folded_carry_transition D K 2 (by omega) dAd.2.2.2.1
  have thirdOrdinary := thirdCells.1
  have thirdReflected := thirdCells.2
  rw [dLowTwo] at thirdOrdinary
  rw [show K-1-2=K-3 by omega,dRefTwo] at thirdReflected
  have dThirdBound := dAd.2.2.1 2 (by omega)
  have dRefThreeBound := dMap.carry_bounds (K-3) (by omega)
  have thirdMap : nextColumns D K 2=9 :=
    (dMap.columns 2 (by omega)).trans third
  have thirdEmission := next_column_no_overflow D K 2 (by omega)
    dAd.2.2.2.1 dFlat
  rw [show K-1-2=K-3 by omega,thirdMap,dLowTwo,dRefTwo] at thirdEmission
  have dThirdFour : D 2=4 := by omega
  have dLowThree : carry D 3=0 := by omega
  have dRefThree : carry D (K-3)=1 := by omega
  have fourthCells := folded_carry_transition D K 3 (by omega) dAd.2.2.2.1
  have fourthOrdinary := fourthCells.1
  have fourthReflected := fourthCells.2
  rw [dLowThree] at fourthOrdinary
  rw [show K-1-3=K-4 by omega,dRefThree] at fourthReflected
  have dFourthBound := dAd.2.2.1 3 (by omega)
  have dRefFourBound := dMap.carry_bounds (K-4) (by omega)
  have fourthMap := dMap.columns 3 (by omega)
  have fourthEmission := next_column_no_overflow D K 3 (by omega)
    dAd.2.2.2.1 dFlat
  rw [show K-1-3=K-4 by omega,fourthMap,dLowThree,dRefThree] at fourthEmission
  omega

def FourteenSixteenReducedHistory
    (s K : Nat) (v : Nat → Nat) : Prop :=
  ∃ (w u : Nat → Nat) (J : Nat),
    Canonical (orbit 196 (s-1)) w K ∧ SameIncomingDigits w v K K ∧
    carry (columnSum w K) K=0 ∧
    columnSum w K 0=7 ∧ columnSum w K 1=8 ∧
    Canonical (orbit 196 (s-2)) u J ∧ SameIncomingDigits u w J K ∧
    SevenImageModes J K u w ∧ J+1=K ∧
    carry (columnSum u J) J=1 ∧
    columnSum u J 0=16 ∧ columnSum u J 1=10 ∧ 4≤J ∧
    carry (columnSum w K) 3=0 ∧ carry (columnSum w K) (K-2)=0 ∧
    carry (columnSum u J) 1=1 ∧ carry (columnSum u J) 2=1 ∧
    carry (columnSum u J) (J-1)=1 ∧
    ((columnSum v K 2=3 ∧ columnSum w K 2=1 ∧
      carry (columnSum w K) (K-3)=1 ∧ columnSum u J 2=0 ∧
      carry (columnSum u J) 3=0 ∧ carry (columnSum u J) (J-2)=0) ∨
     (columnSum v K 2=12 ∧ columnSum w K 2=6 ∧
      carry (columnSum w K) (K-3)=0 ∧ columnSum u J 2=14 ∧
      carry (columnSum u J) 3=1 ∧ carry (columnSum u J) (J-2)=1))

theorem actual_fourteen_sixteen_reduced_modes
    (s K : Nat) (v : Nat → Nat) (time : 7≤s)
    (canonical : Canonical (orbit 196 s) v K)
    (room : 4≤K) (head : columnSum v K 0=14)
    (second : columnSum v K 1=16)
    (thirdModes : columnSum v K 2=3 ∨ columnSum v K 2=12) :
    FourteenSixteenReducedHistory s K v := by
  obtain ⟨w,u,J,wCan,wMap,wFlat,wHead,wSecond,cCan,cMap,cImage,
    width,cGrow,cHead,cSecond⟩ :=
    actual_fourteen_sixteen_growing_flat s K v (by omega)
      canonical room head second
  let A := columnSum v K
  let W := columnSum w K
  let C := columnSum u J
  have wAd : Admissible K W :=
    NormalizationBridge.canonical_admissible _ _ _ wCan
  have cAd : Admissible J C :=
    NormalizationBridge.canonical_admissible _ _ _ cCan
  have cThirdRoom : 2<J := by omega
  have wLowOne : carry W 1=0 := by
    change (W 0+0)/10=0
    rw [wHead]
    decide
  have wLowTwo : carry W 2=0 := by
    change (W 1+carry W 1)/10=0
    rw [wSecond,wLowOne]
    decide
  have wRefTwoBound := wMap.carry_bounds (K-2) (by omega)
  have wSecondRef := (folded_carry_transition W K 1 (by omega)
    wAd.2.2.2.1).2
  rw [show K-1-1=K-2 by omega,wSecond] at wSecondRef
  have wRefOne : carry W (K-1)=0 := by omega
  have wSecondMap : nextColumns W K 1=16 :=
    (wMap.columns 1 (by omega)).trans second
  have wSecondEmission := next_column_no_overflow W K 1 (by omega)
    wAd.2.2.2.1 wFlat
  rw [show K-1-1=K-2 by omega,wSecondMap,wSecond,wLowOne,wLowTwo,wRefOne]
    at wSecondEmission
  have wRefTwo : carry W (K-2)=0 := by omega
  have wThirdCells := folded_carry_transition W K 2 (by omega) wAd.2.2.2.1
  have wThirdOrdinary := wThirdCells.1
  have wThirdReflected := wThirdCells.2
  rw [wLowTwo] at wThirdOrdinary
  rw [show K-1-2=K-3 by omega,wRefTwo] at wThirdReflected
  have wThirdBound := wAd.2.2.1 2 (by omega)
  have wRefThreeBound := wMap.carry_bounds (K-3) (by omega)
  have wThirdMap : nextColumns W K 2=A 2 := wMap.columns 2 (by omega)
  have wThirdEmission := next_column_no_overflow W K 2 (by omega)
    wAd.2.2.2.1 wFlat
  rw [show K-1-2=K-3 by omega,wThirdMap,wLowTwo,wRefTwo] at wThirdEmission
  have wThirdCases :
      (A 2=3 ∧ W 2=1 ∧ carry W 3=0 ∧ carry W (K-3)=1) ∨
      (A 2=12 ∧ W 2=6 ∧ carry W 3=0 ∧ carry W (K-3)=0) := by
    rcases thirdModes with three | twelve <;> omega
  have wLowThree : carry W 3=0 := by
    rcases wThirdCases with small | large <;> omega
  have cLowOne : carry C 1=1 := by
    change (C 0+0)/10=1
    rw [cHead]
    decide
  have cLowTwo : carry C 2=1 := by
    change (C 1+carry C 1)/10=1
    rw [cSecond,cLowOne]
    decide
  have cRefTwoBound := cMap.carry_bounds (J-2) (by omega)
  have cSecondRef := (folded_carry_transition C J 1 (by omega)
    cAd.2.2.2.1).2
  rw [show J-1-1=J-2 by omega,cSecond] at cSecondRef
  have cRefOne : carry C (J-1)=1 := by omega
  have cDelayTwo := folded_delay_update C J 1 (by omega) cAd.2.2.2.1
  change extended C J (J-2)=(C 1+carry C (J-2))%10 at cDelayTwo
  rw [cSecond] at cDelayTwo
  have cExactDelayTwo : extended C J (J-2)=carry C (J-2) := by omega
  have cThirdCells := folded_carry_transition C J 2 cThirdRoom cAd.2.2.2.1
  have cThirdOrdinary := cThirdCells.1
  have cThirdReflected := cThirdCells.2
  rw [cLowTwo] at cThirdOrdinary
  rw [show J-1-2=J-3 by omega] at cThirdReflected
  have cThirdBound := cAd.2.2.1 2 cThirdRoom
  have cRefThreeBound := cMap.carry_bounds (J-3) (by omega)
  have cThirdMap : nextColumns C J 2=W 2 := cMap.columns 2 (by omega)
  have cThirdEmission := folded_emission_overflow C J 2 cThirdRoom cGrow
  rw [cThirdMap,cLowTwo,cExactDelayTwo] at cThirdEmission
  have cModes : C 2=0 ∨ C 2=5 ∨ C 2=9 ∨ C 2=14 := by
    rcases wThirdCases with small | large <;> omega
  have cRoom : 4≤J := by
    by_contra small
    have three : J=3 := by omega
    have symmetric := cAd.2.2.2.1 2 cThirdRoom
    rw [show J-1-2=0 by omega,cHead] at symmetric
    rcases cModes with zero | five | nine | fourteen <;> omega
  have notNine : C 2≠9 := by
    intro cNine
    have wOne : W 2=1 := by
      rcases wThirdCases with small | large <;> omega
    have wHighThree : carry W (K-3)=1 := by
      rcases wThirdCases with small | large <;> omega
    have cHighTwo : carry C (J-2)=1 := by omega
    have cLowThree : carry C 3=1 := by omega
    have cHighThree : carry C (J-3)=1 := by omega
    have delay := folded_delay_update C J 2 cThirdRoom cAd.2.2.2.1
    change extended C J (J-3)=(C 2+carry C (J-3))%10 at delay
    rw [cNine,cHighThree] at delay
    have delayZero : extended C J (J-3)=0 := by omega
    have cFourthRef := (folded_carry_transition C J 3 (by omega)
      cAd.2.2.2.1).2
    rw [show J-1-3=J-4 by omega,cHighThree] at cFourthRef
    have cFourthBound := cAd.2.2.1 3 (by omega)
    have cRefFourBound := cMap.carry_bounds (J-4) (by omega)
    have wFourthRef := (folded_carry_transition W K 3 (by omega)
      wAd.2.2.2.1).2
    rw [show K-1-3=K-4 by omega,wHighThree] at wFourthRef
    have wRefFourBound := wMap.carry_bounds (K-4) (by omega)
    have cFourthMap : nextColumns C J 3=W 3 := cMap.columns 3 (by omega)
    have cFourthEmission := folded_emission_overflow C J 3 (by omega) cGrow
    rw [cFourthMap,cLowThree,delayZero] at cFourthEmission
    have cFourthEighteen : C 3=18 := by omega
    have actualBound := actual_sixteen_ten_nine_fourth_le_seventeen
      (s-2) J u (by omega) cCan cRoom cHead cSecond cNine
    change C 3≤17 at actualBound
    omega
  have notFive : C 2≠5 := by
    intro cFive
    exact Direct196Nongrowth.ActualSixteenTenFiveExcluded.actual_sixteen_ten_five_excluded
      (s-2) J u (by omega) cCan cRoom cHead cSecond cFive
  refine ⟨w,u,J,wCan,wMap,wFlat,wHead,wSecond,cCan,cMap,cImage,width,
    cGrow,cHead,cSecond,cRoom,wLowThree,wRefTwo,cLowOne,cLowTwo,cRefOne,?_⟩
  rcases wThirdCases with ⟨aThree,wOne,_low,wRef⟩ |
    ⟨aTwelve,wSix,_low,wRef⟩
  · left
    have cZero : C 2=0 := by
      rcases cModes with zero | five | nine | fourteen <;> omega
    refine ⟨aThree,wOne,wRef,cZero,?_,?_⟩ <;> omega
  · right
    have cFourteen : C 2=14 := by
      rcases cModes with zero | five | nine | fourteen <;> omega
    refine ⟨aTwelve,wSix,wRef,cFourteen,?_,?_⟩ <;> omega

def BetaZeroSixteenReducedAt (r : Nat) : Prop :=
  BetaZeroSevenExcludedAt r ∧
  (carry (ActualColumns (r-1)) (ActualWidth (r-1)-2)=0 →
    ActualColumns (r-3) 1=16 ∧
    ∃ v : Nat → Nat,
      Canonical (orbit 196 (r-3)) v (ActualWidth (r-3)) ∧
      (∀ i, i<ActualWidth (r-3) →
        columnSum v (ActualWidth (r-3)) i=ActualColumns (r-3) i) ∧
      FourteenSixteenReducedHistory (r-3) (ActualWidth (r-3)) v)

theorem same_beta_zero_sixteen_reduced
    (r : Nat) (time : 15≤r) (held : BetaZeroSevenExcludedAt r) :
    BetaZeroSixteenReducedAt r := by
  refine ⟨held,?_⟩
  intro zero
  have notSeven := held.2 zero
  have base := held.1.1
  let S := ActualColumns (r-1)
  let T := ActualColumns (r-2)
  let A := ActualColumns (r-3)
  let N := ActualWidth (r-1)
  let K := ActualWidth (r-3)
  let beta := carry S (N-2)
  let epsilon := carry A (K-1)
  let delta := carry A (K-2)
  change beta=0 at zero
  change A 1≠7 at notSeven
  have data := base.2.1
  dsimp only [ElevenFiveFourteenPortsAt] at data
  have tIndex : (r-1)-1=r-2 := by omega
  have aIndex : (r-1)-2=r-3 := by omega
  rw [tIndex,aIndex] at data
  obtain ⟨_pRoom,_tWidth,aRoom,_aWidth,_tAd,_tFlat,_tMap,
    _tHead,_tOrdOne,_tRefOne,_tSecond,_tOrdTwo,_tRefTwo,
    _tThird,_tOrdThree,_tRefThree,aAd,_aGrow,_aMap,aHead,_aOrdOne,
    epsilonBound,deltaBound,_zetaBound,_kappaBound,_xiBound,
    aSecond,_aOrdTwo,_aDelayOne,_aDelayTwo,aThird,_aOrdThree,
    _aDelayThree,_tFourth,_tOrdFour,_tRefFour,_aFourth,_aOrdFour,
    _aRefFour,_aDelayFour⟩ := data
  change 4≤K at aRoom
  change Admissible K A at aAd
  change A 0=14 at aHead
  change epsilon≤1 at epsilonBound
  change delta≤1 at deltaBound
  change A 1=7+9*epsilon at aSecond
  change A 2=3+5*beta+9*delta at aThird
  have sixteen : A 1=16 := by omega
  have modes : A 2=3 ∨ A 2=12 := by omega
  obtain ⟨v,vCan,columns,_sevenHistory,_sixteenHistory⟩ := base.2.2.2
  have sourceHead : columnSum v K 0=14 :=
    (columns 0 (by omega)).trans aHead
  have sourceSecond : columnSum v K 1=16 :=
    (columns 1 (by omega)).trans sixteen
  have sourceThird : columnSum v K 2=3 ∨ columnSum v K 2=12 := by
    rw [columns 2 (by omega)]
    exact modes
  refine ⟨sixteen,v,vCan,columns,?_⟩
  exact actual_fourteen_sixteen_reduced_modes (r-3) K v (by omega)
    vCan aRoom sourceHead sourceSecond sourceThird

def FourteenBetaZeroSixteenReducedAt (u : Nat) : Prop :=
  FourteenBetaZeroSevenExcludedAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    ActualColumns (u-16) 1=14 → BetaZeroSixteenReducedAt (u-17))

theorem same_growing_beta_zero_sixteen_reduced
    (u : Nat) (time : 32≤u) (held : FourteenBetaZeroSevenExcludedAt u) :
    FourteenBetaZeroSixteenReducedAt u := by
  refine ⟨held,?_⟩
  intro secondOne supplied epsilonZero alphaFourteen
  exact same_beta_zero_sixteen_reduced (u-17) (by omega)
    (held.2 secondOne supplied epsilonZero alphaFourteen)

def SuppliedBetaZeroSixteenReducedAt (t : Nat) : Prop :=
  SuppliedBetaZeroSevenExcludedAt t ∧
  ∀ (r count s b : Nat),
    t-6=r+4*count → count=0 → r=s+1 → b+1=s →
    FiveStepPreviousAt b s →
    FiveStepPreviousAt b s ∧ b-3=t-11 ∧
      (UGrowingFourteenAt (b-3) → FourteenBetaZeroSixteenReducedAt (b-3))

theorem same_supplied_beta_zero_sixteen_reduced
    (t : Nat) (time : 110≤t) (previous : SuppliedBetaZeroSevenExcludedAt t) :
    SuppliedBetaZeroSixteenReducedAt t := by
  refine ⟨previous,?_⟩
  intro r count s b clock zero origin earlier held
  have joined := previous.2 r count s b clock zero origin earlier held
  have actualClock : b-3=t-11 := joined.2.1
  have earlierRoom : 32≤b-3 := by omega
  refine ⟨joined.1,actualClock,?_⟩
  intro growing
  exact same_growing_beta_zero_sixteen_reduced (b-3) earlierRoom
    (joined.2.2 growing)

theorem same_supplied_k2_1191_beta_zero_sixteen_reduced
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
    (((((((((((((((((IncomingEntryProfiledRun t L 2 W d e g ∧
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
      ∧ (columnSum g W 3=0 → ActualUPreviousAt t W w g)) ∧ SuppliedFourteenFirstAt t) ∧ SuppliedFourteenTenAt t) ∧ SuppliedFourteenOneSurvivorAt t) ∧ SuppliedFourteenSevenExcludedAt t) ∧ SuppliedFourteenSixteenImageAt t) ∧ SuppliedSixteenAncestorAt t) ∧ SuppliedFifteenElevenAt t) ∧ SuppliedEightAncestorAt t) ∧ SuppliedEightZeroAt t) ∧ SuppliedEightZeroNineAt t) ∧ SuppliedEightZeroFlatFourAt t) ∧ SuppliedEightZeroFourHistoryAt t) ∧ SuppliedEightZeroFourFiveAt t) ∧ SuppliedEightZeroFourFourteenAt t) ∧ SuppliedBetaZeroSevenAt t) ∧ SuppliedBetaZeroSevenExcludedAt t) ∧ SuppliedBetaZeroSixteenReducedAt t := by
  have whole := same_supplied_k2_1191_beta_zero_seven_excluded
    t L d time canonical minimal palindrome W e g flat low incoming growing later profile prefix1191
  exact ⟨whole,same_supplied_beta_zero_sixteen_reduced t time whole.2⟩

end Direct196Nongrowth.ActualFourteenSixteenReducedModes
