import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroLowCallback

/- SOURCE_ONLY_UNCOMPILED.
Whole e4e/original15 remains first. Under A4=0 and the low canonical C
reflected6 cut, the low W reflected7 cut is excluded through the SAME
actual older-row range and original callback. This is a new actual-history
join; the earlier detached low-W-cut calculation remains withdrawn.
Both H6=9 reflected aliases are retained. HighP6=15, lowWcut1 and guarded
A4=9 remain open. No whole A17, G_K2 or P196 closure is asserted.
-/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroLowMiddleExcluded
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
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
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenZero
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenOlderOne
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenNextCut
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenOlderOne
open Direct196Nongrowth.ActualFourteenSixteenC14OlderFifth
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
open Direct196Nongrowth.ActualFourteenSixteenC14OlderSixth
open Direct196Nongrowth.ActualFourteenSixteenC14Ports
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenD8
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenEighteenExcluded
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000


open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenFifthExcluded



open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenHighRange

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenEarlierOneExcluded

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroWindow
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneExcluded

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroThreeExcluded

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroHighExcluded

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNineTarget

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroOneExcluded

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroZeroTarget

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNeutralTarget

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNext

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroLowMiddle

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroLowCallback

private structure FlatCell
    (a lo hi loNext hiNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  emitted : out = (a+lo)%10+(a+hiNext)%10

private theorem actual_flat_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (flat : carry q K=0) (map : nextColumns q K j=out) :
    FlatCell (q j) (carry q j) (carry q (K-j))
      (carry q (j+1)) (carry q (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have emitted := folded_emission_no_overflow q K j room
    admissible.2.2.2.1 flat
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts emitted
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,emitted⟩

private structure GrowCell
    (a lo hi delay loNext hiNext delayNext out : Nat) : Prop where
  aBound : a ≤ 18
  loBound : lo ≤ 1
  hiBound : hi ≤ 1
  loNextBound : loNext ≤ 1
  hiNextBound : hiNext ≤ 1
  ordinary : loNext = (a+lo)/10
  reflected : hi = (a+hiNext)/10
  delayed : delayNext = (a+hiNext)%10
  emitted : out = (a+lo)%10+delay

private theorem actual_grow_cell
    (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (growing : carry q K=1) (map : nextColumns q K j=out) :
    GrowCell (q j) (carry q j) (carry q (K-j)) (extended q K (K-j))
      (carry q (j+1)) (carry q (K-(j+1)))
      (extended q K (K-(j+1))) out := by
  have bits := carry_bounded q K admissible.2.2.1
  have cuts := folded_carry_transition q K j room admissible.2.2.2.1
  have delayed := folded_delay_update q K j room admissible.2.2.2.1
  have emitted := folded_emission_overflow q K j room growing
  have index : K-1-j=K-(j+1) := by omega
  rw [index] at cuts delayed
  rw [map] at emitted
  exact ⟨admissible.2.2.1 j room,bits j (by omega),
    bits (K-j) (by omega),bits (j+1) (by omega),
    bits (K-(j+1)) (by omega),cuts.1,cuts.2,delayed,emitted⟩

private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_admissible (t : Nat) :
    Admissible (ActualWidth t) (ActualColumns t) := by
  exact CarryHistory.iterPairs_admissible (columnSum SeedDigits 3) 3 t
    (NormalizationBridge.canonical_admissible 196 SeedDigits 3 seed_canonical)

private theorem actual_previous (u : Nat) (positive : 0<u) :
    u=(u-1)+1 ∧
    Admissible (ActualWidth (u-1)) (ActualColumns (u-1)) ∧
    (∀ j : Nat,
      nextColumns (ActualColumns (u-1)) (ActualWidth (u-1)) j=
        ActualColumns u j) ∧
    ActualWidth u=
      nextWidth (ActualColumns (u-1)) (ActualWidth (u-1)) := by
  have clock : u=(u-1)+1 := by omega
  refine ⟨clock,actual_admissible (u-1),?_,?_⟩
  · intro j
    have actual :
        nextColumns (ActualColumns (u-1)) (ActualWidth (u-1)) j=
          ActualColumns ((u-1)+1) j := rfl
    exact actual.trans (congrArg (fun v => ActualColumns v j) clock.symm)
  · have actual :
        ActualWidth ((u-1)+1)=
          nextWidth (ActualColumns (u-1)) (ActualWidth (u-1)) := rfl
    exact (congrArg ActualWidth clock).trans actual


private theorem same_actual_older_three_seventh_range
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fFour : ActualColumns (u-13) 3=4)
    (oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)
    (lambdaZero : carry (ActualColumns (u-15)) (ActualWidth (u-15)-3)=0)
    (pTen : ActualColumns (u-15) 4=10) :
    ActualColumns (u-15) 5=17 →
    ActualColumns (u-15) 6=3 →
    (ActualColumns (u-15) 7=9 ∨ ActualColumns (u-15) 7=10) →
    8≤ActualColumns (u-7) 6 ∧ ActualColumns (u-7) 6≤11 := by
  have whole := same_actual_older_four_fifth u held secondOne previous
    epsilonZero fFour oldOne
  let H := ActualColumns (u-7)
  let Aold := ActualColumns (u-8)
  let Bold := ActualColumns (u-9)
  let Cold := ActualColumns (u-10)
  let Dold := ActualColumns (u-11)
  let Eold := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let V := ActualWidth (u-7)
  let Z := ActualWidth (u-9)
  let oldBeta := carry H (V-2)
  let oldGamma := carry H (V-3)
  change F 3=4 at fFour
  change oldBeta=1 at oldOne
  change carry Bold (Z-1)=0 at epsilonZero
  have hAd : Admissible V H := previous.2.1
  have betaOne : oldBeta=1 := oldOne
  have earlier := (same_original_earlier_fourth_ports u held secondOne
    previous epsilonZero).2
  dsimp only [EarlierFourthPortsAt] at earlier
  have gammaOne : oldGamma=1 := by
    rcases earlier with low | middle | high <;> omega
  have fRefFourth : carry F (Z-4)=0 := by
    rcases earlier with low | middle | high <;> omega

  have zeroData := held.1.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroPortsAt] at zeroData
  obtain ⟨room,zetaZero,dWidth,dAd,dFlat,dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,_dOrdThree,dRefThree,
    eWidth,eAd,eFlat,eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,_eOrdThree,eRefThree,
    fWidth,fAd,fFlat,fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,_fRefThree,
    gRoom,gWidth,gAd,gGrow,gMap,gHead,_gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,_gThird,_gOrdThree,_gDelayThree,
    _fFourth,_fFourthUpper,dCell,eCell,fCell,
    _oldBetaZero,_oldGammaZero⟩ := zeroData
  change 6≤Z at room
  change carry Bold (Z-2)=0 at zetaZero
  change Admissible Z Dold at dAd
  change carry Dold Z=0 at dFlat
  change (∀ j, nextColumns Dold Z j=Cold j) at dMap
  change carry Dold (Z-3)=1 at dRefThree
  change Admissible Z Eold at eAd
  change carry Eold Z=0 at eFlat
  change (∀ j, nextColumns Eold Z j=Dold j) at eMap
  change carry Eold (Z-3)=oldBeta at eRefThree
  change Admissible Z F at fAd
  change carry F Z=0 at fFlat
  change (∀ j, nextColumns F Z j=Eold j) at fMap
  have eightData := held.1.1.1.1.1.1.2 secondOne previous
  dsimp only [EightPredecessorPortsAt] at eightData
  obtain ⟨_cWidth,cAd,cFlat,cMap,_cHead,_cOrdOne,_cRefOne,
    _cSecond,_cOrdTwo,_cRefTwo,_bThird,_bOrdThree,_bDelayThree,
    _cThird,_cOrdThree,cRefThree,cCell,_cFifth,bModes,_zeroZero⟩ :=
    eightData
  change Admissible Z Cold at cAd
  change carry Cold Z=0 at cFlat
  change (∀ j, nextColumns Cold Z j=Bold j) at cMap
  change carry Cold (Z-3)+carry Bold (Z-2)=1 at cRefThree
  have bPorts : Bold 3=9 ∧ carry Bold 4=0 ∧
      carry Bold (Z-4)=1 ∧ extended Bold Z (Z-4)=0 := by
    rcases bModes with first | second | third | fourth <;> omega
  have eleven : FourteenSixteenSecondElevenAt u :=
    held.1.1.1.1.1.1.1
  have growing := eleven.1.2 previous
  dsimp only [GrowingSixteenIntoSevenAt] at growing
  obtain ⟨_bRoom,_bWidth,bAd,bGrow,bMap,_bHead,_bOrdOne,
    _bSecond,_bOrdTwo,_bDelayOne,_bDelayTwo,_bThirdCell,_notZero⟩ := growing
  change Admissible Z Bold at bAd
  change carry Bold Z=1 at bGrow
  change (∀ j, nextColumns Bold Z j=Aold j) at bMap

  obtain ⟨cEmission,cOrdinary,cReflected⟩ := cCell
  obtain ⟨dEmission,dOrdinary,dReflected⟩ := dCell
  obtain ⟨eEmission,eOrdinary,eReflected⟩ := eCell
  obtain ⟨fEmission,fOrdinary,_fReflected⟩ := fCell
  change Bold 3=(Cold 3+carry Bold (Z-1))%10+
    (Cold 3+carry Cold (Z-4))%10 at cEmission
  change carry Cold 4=(Cold 3+carry Bold (Z-1))/10 at cOrdinary
  change carry Cold (Z-3)=(Cold 3+carry Cold (Z-4))/10 at cReflected
  change Cold 3=Dold 3%10+(Dold 3+carry Dold (Z-4))%10 at dEmission
  change carry Dold 4=Dold 3/10 at dOrdinary
  change carry Dold (Z-3)=(Dold 3+carry Dold (Z-4))/10 at dReflected
  change Dold 3=Eold 3%10+(Eold 3+carry Eold (Z-4))%10 at eEmission
  change carry Eold 4=Eold 3/10 at eOrdinary
  change carry Eold (Z-3)=(Eold 3+carry Eold (Z-4))/10 at eReflected
  change Eold 3=(F 3+1)%10+(F 3+carry F (Z-4))%10 at fEmission
  change carry F 4=(F 3+1)/10 at fOrdinary
  have cCut := carry_bounded Cold Z cAd.2.2.1 (Z-4) (by omega)
  have dCut := carry_bounded Dold Z dAd.2.2.1 (Z-4) (by omega)
  have eCut := carry_bounded Eold Z eAd.2.2.1 (Z-4) (by omega)
  have ePorts : Eold 3=9 ∧ carry Eold 4=0 ∧ carry Eold (Z-4)=1 := by omega
  have dPorts : Dold 3=9 ∧ carry Dold 4=0 ∧ carry Dold (Z-4)=1 := by omega
  have cPorts : Cold 3=9 ∧ carry Cold 4=0 ∧ carry Cold (Z-4)=1 := by omega


  have bFifth : Bold 4=9 := by
    have ports := whole.2
    dsimp only [OlderFourFifthAt] at ports
    exact ports.2.2.2.2.2.2.1
  have cFive := actual_flat_cell Cold Z 4 (Bold 4) cAd
    (by omega) cFlat (cMap 4)
  have dFive := actual_flat_cell Dold Z 4 (Cold 4) dAd
    (by omega) dFlat (dMap 4)
  have eFive := actual_flat_cell Eold Z 4 (Dold 4) eAd
    (by omega) eFlat (eMap 4)
  have fFive := actual_flat_cell F Z 4 (Eold 4) fAd
    (by omega) fFlat (fMap 4)
  rcases cFive with ⟨_cFiveBound,_cFiveLo,_cFiveHi,_cFiveLoNext,cFiveHiNext,
    cFiveOrd,cFiveRef,cFiveEmit⟩
  rcases dFive with ⟨_dFiveBound,_dFiveLo,_dFiveHi,_dFiveLoNext,dFiveHiNext,
    dFiveOrd,dFiveRef,dFiveEmit⟩
  rcases eFive with ⟨_eFiveBound,_eFiveLo,_eFiveHi,_eFiveLoNext,eFiveHiNext,
    eFiveOrd,eFiveRef,eFiveEmit⟩
  rcases fFive with ⟨_fFiveBound,_fFiveLo,_fFiveHi,_fFiveLoNext,fFiveHiNext,
    fFiveOrd,fFiveRef,fFiveEmit⟩
  have fOrdFour : carry F 4=0 := by omega
  have cModes : Cold 4=9 ∨ Cold 4=14 := by omega
  let Gold := ActualColumns (u-14)
  let Polder := ActualColumns (u-15)
  let J := ActualWidth (u-14)
  let N := ActualWidth (u-15)
  let lambda := carry Polder (N-3)
  let rho := carry Polder (N-4)
  let theta := carry Polder (N-5)
  let zeta := carry Gold (J-5)
  change ActualWidth (u-11)=Z at dWidth
  change ActualWidth (u-12)=Z at eWidth
  change ActualWidth (u-13)=Z at fWidth
  change 5≤J at gRoom
  change J+1=Z at gWidth
  change Admissible J Gold at gAd
  change carry Gold J=1 at gGrow
  change (∀ j, nextColumns Gold J j=F j) at gMap
  change Gold 0=10 at gHead
  have nineData := held.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroNinePortsAt] at nineData
  obtain ⟨nRoom,nWidth,pAd,pGrow,pMap,pHead,pSecond,pThird,
    _pOrdOne,_pOrdTwo,_pOrdThree,_pRefOne,_pRefTwo,
    _pDelayOne,_pDelayTwo,_pDelayThree,_gFourthEquation,
    _pOrdFourRaw,_pRefThird,pDelayFour,_fLower,_fUpper,
    gFourth,gOrdFour,_gRefThree,_gLowFourth,pOrdFour,pFourthEquation⟩ := nineData
  change 4≤N at nRoom
  change N+1=J at nWidth
  change Admissible N Polder at pAd
  change carry Polder N=1 at pGrow
  change (∀ j, nextColumns Polder N j=Gold j) at pMap
  change Polder 0=9 at pHead
  change Polder 1=9 at pSecond
  change Polder 2=10 at pThird
  change Gold 3=F 3 at gFourth
  change carry Gold 4=0 at gOrdFour
  change carry Polder 4=lambda at pOrdFour
  change Polder 3+1=F 3+9*lambda at pFourthEquation
  change extended Polder N (N-4)=
    (Polder 3+carry Polder (N-4))%10 at pDelayFour
  have pFourth : Polder 3=3+9*lambda := by omega
  have lambdaBound := carry_bounded Polder N pAd.2.2.1 (N-3) (by omega)
  change lambda≤1 at lambdaBound

  change lambda=0 at lambdaZero
  have nRoomFive : 5≤N := by
    by_cases wide : 5≤N
    · exact wide
    · have narrow : N=4 := by omega
      have mirror := pAd.2.2.2.1 3 (by omega)
      rw [show N-1-3=0 by omega] at mirror
      omega
  have fFifthModes : F 4=4 ∨ F 4=7 ∨ F 4=8 ∨ F 4=9 := by
    rcases cModes with nine | fourteen <;> omega
  have pFive := actual_grow_cell Polder N 4 (Gold 4) pAd
    (by omega) pGrow (pMap 4)
  have gFive := actual_grow_cell Gold J 4 (F 4) gAd
    (by omega) gGrow (gMap 4)
  rcases pFive with ⟨pFiveBound,_pFiveLo,pFiveHi,_pFiveLoNext,pFiveHiNext,
    _pFiveOrd,pFiveRef,_pFiveDelay,pFiveEmit⟩
  rcases gFive with ⟨gFiveBound,_gFiveLo,gFiveHi,_gFiveLoNext,gFiveHiNext,
    _gFiveOrd,gFiveRef,_gFiveDelay,gFiveEmit⟩
  have gDelayFour := folded_delay_update Gold J 3 (by omega) gAd.2.2.2.1
  rw [show J-1-3=J-4 by omega] at gDelayFour
  have pDelayExact : extended Polder N (N-4)=3+rho := by omega
  have gDelayExact : extended Gold J (J-4)=4+carry Gold (J-4) := by omega
  have pBoundary : Polder 4=0 ∨ Polder 4=1 ∨ Polder 4=2 ∨
      Polder 4=9 ∨ Polder 4=10 ∨ Polder 4=11 ∨ Polder 4=18 := by
    rcases fFifthModes with four | seven | eight | nine <;> omega
  have nRoomSix : 6≤N := by
    by_cases wide : 6≤N
    · exact wide
    · have narrow : N=5 := by omega
      have mirror := pAd.2.2.2.1 3 (by omega)
      rw [show N-1-3=1 by omega] at mirror
      omega
  have pSix := actual_grow_cell Polder N 5 (Gold 5) pAd
    (by omega) pGrow (pMap 5)
  have gSix := actual_grow_cell Gold J 5 (F 5) gAd
    (by omega) gGrow (gMap 5)
  have bSix := actual_grow_cell Bold Z 5 (Aold 5) bAd
    (by omega) bGrow (bMap 5)
  have cSix := actual_flat_cell Cold Z 5 (Bold 5) cAd
    (by omega) cFlat (cMap 5)
  have dSix := actual_flat_cell Dold Z 5 (Cold 5) dAd
    (by omega) dFlat (dMap 5)
  have eSix := actual_flat_cell Eold Z 5 (Dold 5) eAd
    (by omega) eFlat (eMap 5)
  have fSix := actual_flat_cell F Z 5 (Eold 5) fAd
    (by omega) fFlat (fMap 5)
  rcases pSix with ⟨p6Bound,_p6Lo,p6Hi,_p6LoNext,p6HiNext,
    _p6Ord,p6Ref,_p6Delay,p6Emit⟩
  rcases gSix with ⟨g6Bound,_g6Lo,g6Hi,_g6LoNext,g6HiNext,
    _g6Ord,g6Ref,_g6Delay,g6Emit⟩
  rcases bSix with ⟨b6Bound,_b6Lo,b6Hi,_b6LoNext,b6HiNext,
    _b6Ord,b6Ref,_b6Delay,_b6Emit⟩
  rcases cSix with ⟨c6Bound,_c6Lo,c6Hi,_c6LoNext,c6HiNext,
    _c6Ord,c6Ref,c6Emit⟩
  rcases dSix with ⟨d6Bound,_d6Lo,d6Hi,_d6LoNext,d6HiNext,
    _d6Ord,d6Ref,d6Emit⟩
  rcases eSix with ⟨e6Bound,_e6Lo,e6Hi,_e6LoNext,e6HiNext,
    _e6Ord,e6Ref,e6Emit⟩
  rcases fSix with ⟨f6Bound,_f6Lo,f6Hi,_f6LoNext,f6HiNext,
    _f6Ord,f6Ref,f6Emit⟩
  have oldFifth := whole.2
  dsimp only [OlderFourFifthAt] at oldFifth
  have bRefFive : carry Bold (Z-5)=1 := by omega
  have bDelayFive := folded_delay_update Bold Z 4 (by omega) bAd.2.2.2.1
  rw [show Z-1-4=Z-5 by omega] at bDelayFive
  have bDelayFiveZero : extended Bold Z (Z-5)=0 := by omega
  change Polder 4=10 at pTen
  have gFifth : Gold 4=4 ∧ carry Gold 5=0 ∧
      extended Gold J (J-5)=4+carry Gold (J-5) := by omega
  have fFifth : F 4=8 := by omega
  have oldPorts :
      Eold 4=17 ∧ carry Eold 5=1 ∧ carry Eold (Z-5)=0 ∧
      Dold 4=14 ∧ carry Dold 5=1 ∧ carry Dold (Z-5)=1 ∧
      Cold 4=9 ∧ carry Cold 5=0 ∧ carry Cold (Z-5)=1 ∧
      carry F 5=0 ∧ carry F (Z-5)=1 := by
    rcases cModes with nine | fourteen <;> omega
  have cLower : 9≤Cold 5 := by omega
  have dLower : 14≤Dold 5 := by omega
  have eRange : 6≤Eold 5 ∧ Eold 5≤8 := by omega
  have fRange : F 5=13 ∨ F 5=14 := by omega
  have gUpper : Gold 5≤10 := by omega
  have gNeutral : Gold 5=9 := by omega
  intro pSeventeen pThree pNext
  change Polder 5=17 at pSeventeen
  change Polder 6=3 at pThree
  change Polder 7=9 ∨ Polder 7=10 at pNext
  have nRoomSeven : 7≤N := by
    by_cases wide : 7≤N
    · exact wide
    · have narrow : N=6 := by omega
      have mirror := pAd.2.2.2.1 5 (by omega)
      rw [show N-1-5=0 by omega] at mirror
      omega
  have nRoomEight : 8≤N := by
    by_cases wide : 8≤N
    · exact wide
    · have narrow : N=7 := by omega
      have mirror := pAd.2.2.2.1 6 (by omega)
      rw [show N-1-6=0 by omega] at mirror
      omega
  have bWidth : Z+1=V := _bWidth
  have previousRows := previous
  dsimp only [GrowingFifteenPreviousAt] at previousRows
  obtain ⟨_hRoom,_hAd,_hWidth,_hGrow,_hMap,_hHead,_hSecond,
    _hOrdTwo,_hThird,_hOrdThree,_hFourth,_hOrdFour,_hFifth,
    _aWidth,aAd,aFlat,aMap,_aHead,_aOrdOne,_aRefOne,_aSecond,
    _aOrdTwo,_aRefTwo,_aThird,_aOrdThree,_aRefThree,_aOrdFour,
    _aFourthModes⟩ := previousRows
  change Admissible V Aold at aAd
  change carry Aold V=0 at aFlat
  change (∀ j, nextColumns Aold V j=H j) at aMap
  /- Polder/Gold have widths N/J with N+1=J.
     F/Eold/Dold/Cold/Bold have width Z=J+1.
     Bold grows to Aold at width V=Z+1; Aold is flat into H.
     The Polder width7 reflection is excluded before index7. -/
  have pSeven := actual_grow_cell Polder N 6 (Gold 6) pAd
    (by omega) pGrow (pMap 6)
  have gSeven := actual_grow_cell Gold J 6 (F 6) gAd
    (by omega) gGrow (gMap 6)
  have fSeven := actual_flat_cell F Z 6 (Eold 6) fAd
    (by omega) fFlat (fMap 6)
  have eSeven := actual_flat_cell Eold Z 6 (Dold 6) eAd
    (by omega) eFlat (eMap 6)
  have dSeven := actual_flat_cell Dold Z 6 (Cold 6) dAd
    (by omega) dFlat (dMap 6)
  have cSeven := actual_flat_cell Cold Z 6 (Bold 6) cAd
    (by omega) cFlat (cMap 6)
  have bSeven := actual_grow_cell Bold Z 6 (Aold 6) bAd
    (by omega) bGrow (bMap 6)
  have aSix := actual_flat_cell Aold V 5 (H 5) aAd
    (by omega) aFlat (aMap 5)
  have aSeven := actual_flat_cell Aold V 6 (H 6) aAd
    (by omega) aFlat (aMap 6)
  rcases pSeven with ⟨p7Bound,_p7Lo,p7Hi,_p7LoNext,p7HiNext,
    p7Ord,p7Ref,p7Delay,p7Emit⟩
  rcases gSeven with ⟨g7Bound,_g7Lo,g7Hi,_g7LoNext,g7HiNext,
    g7Ord,g7Ref,g7Delay,g7Emit⟩
  rcases fSeven with ⟨f7Bound,_f7Lo,f7Hi,_f7LoNext,f7HiNext,
    f7Ord,f7Ref,f7Emit⟩
  rcases eSeven with ⟨e7Bound,_e7Lo,e7Hi,_e7LoNext,e7HiNext,
    e7Ord,e7Ref,e7Emit⟩
  rcases dSeven with ⟨d7Bound,_d7Lo,d7Hi,_d7LoNext,d7HiNext,
    d7Ord,d7Ref,d7Emit⟩
  rcases cSeven with ⟨c7Bound,_c7Lo,c7Hi,_c7LoNext,c7HiNext,
    c7Ord,c7Ref,c7Emit⟩
  rcases bSeven with ⟨b7Bound,_b7Lo,b7Hi,_b7LoNext,b7HiNext,
    b7Ord,b7Ref,b7Delay,b7Emit⟩
  rcases aSix with ⟨a6Bound,_a6Lo,a6Hi,_a6LoNext,a6HiNext,
    a6Ord,a6Ref,a6Emit⟩
  rcases aSeven with ⟨a7Bound,_a7Lo,a7Hi,_a7LoNext,a7HiNext,
    a7Ord,a7Ref,a7Emit⟩
  have pEight := actual_grow_cell Polder N 7 (Gold 7) pAd
    (by omega) pGrow (pMap 7)
  have gEight := actual_grow_cell Gold J 7 (F 7) gAd
    (by omega) gGrow (gMap 7)
  have fEight := actual_flat_cell F Z 7 (Eold 7) fAd
    (by omega) fFlat (fMap 7)
  have eEight := actual_flat_cell Eold Z 7 (Dold 7) eAd
    (by omega) eFlat (eMap 7)
  have dEight := actual_flat_cell Dold Z 7 (Cold 7) dAd
    (by omega) dFlat (dMap 7)
  rcases pEight with ⟨p8Bound,_p8Lo,p8Hi,_p8LoNext,p8HiNext,
    p8Ord,p8Ref,p8Delay,p8Emit⟩
  rcases gEight with ⟨g8Bound,_g8Lo,g8Hi,_g8LoNext,g8HiNext,
    g8Ord,g8Ref,g8Delay,g8Emit⟩
  rcases fEight with ⟨f8Bound,_f8Lo,f8Hi,_f8LoNext,f8HiNext,
    f8Ord,f8Ref,f8Emit⟩
  rcases eEight with ⟨e8Bound,_e8Lo,e8Hi,_e8LoNext,e8HiNext,
    e8Ord,e8Ref,e8Emit⟩
  rcases dEight with ⟨d8Bound,_d8Lo,d8Hi,_d8LoNext,d8HiNext,
    d8Ord,d8Ref,d8Emit⟩
  have pSixPorts :
      carry Polder 6=1 ∧ carry Polder (N-5)=1 ∧
      carry Polder (N-6)=0 ∧ extended Polder N (N-6)=7 ∧
      carry Polder 7=0 := by omega
  have gSixPorts :
      Gold 6=11 ∧ carry Gold (J-6)=1 ∧ carry Gold (J-5)=1 ∧
      carry Gold 6=0 ∧ extended Gold J (J-6)=0 ∧ carry Gold 7=1 := by omega
  have fSixPorts :
      F 5=14 ∧ F 6=1 ∧ carry F 6=1 ∧ carry F 7=0 := by omega
  have pDelaySeven :
      extended Polder N (N-7)=3+carry Polder (N-7) := by omega
  have sevenths :
      (Polder 7=9 ∧ Gold 7=12+carry Polder (N-7) ∧
        carry Gold (J-7)=1 ∧ F 7=5+carry Polder (N-7)) ∨
      (Polder 7=10 ∧ carry Polder (N-7)=1 ∧ Gold 7=4 ∧
        carry Gold (J-7)=0 ∧ F 7=6) := by
    rcases pNext with nine | ten
    · left
      have goldHigh : carry Gold (J-7)=1 := by omega
      exact ⟨nine,by omega,goldHigh,by omega⟩
    · right
      exact ⟨ten,by omega,by omega,by omega,by omega⟩
  have fSevenRange : 5≤F 7 ∧ F 7≤6 := by
    rcases sevenths with nine | ten <;> omega
  have fNextRef : carry F (Z-7)=0 := by omega
  have eSixPorts :
      Eold 5=8 ∧ carry Eold 6=0 ∧ Eold 6=3 ∧
      carry Eold (Z-6)=0 ∧ carry Eold 7=0 := by omega
  have eSevenRange : 10≤Eold 7 ∧ Eold 7≤13 := by omega
  have eNextRef : carry Eold (Z-7)=1 := by omega
  have dSixPorts :
      Dold 5=17 ∧ carry Dold 6=1 ∧ Dold 6=7 ∧
      carry Dold (Z-6)=0 ∧ carry Dold 7=0 := by omega
  have dSevenUpper : Dold 7≤7 := by omega
  have dNextRef : carry Dold (Z-7)=0 := by omega
  have cSixPorts :
      Cold 5=15 ∧ carry Cold 6=1 ∧ Cold 6=15 ∧
      carry Cold (Z-6)=1 := by omega
  have bSixPorts :
      Bold 5=11 ∧ carry Bold 6=1 ∧
      Bold 6=11+carry Cold (Z-7) ∧ carry Bold (Z-6)=1 ∧
      extended Bold Z (Z-6)=2 := by omega
  have aSixPorts :
      Aold 5=1 ∧ carry Aold 5=1 ∧
      Aold 6=4+carry Cold (Z-7) ∧ carry Aold (V-6)=0 := by omega
  have aOrdSix : carry Aold 6=0 := by omega
  change 8≤H 6 ∧ H 6≤11
  constructor <;> omega

private theorem same_actual_low_middle_callback_impossible
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (lowMiddle : C14XiZeroLowMiddleAt u)
    (callback : C14XiZeroLowCallbackAt u)
    (hRange : 8≤ActualColumns (u-7) 6 ∧ ActualColumns (u-7) 6≤11) :
    False := by
  let H := ActualColumns (u-7)
  let Qold := ActualColumns (u-6)
  let Pold := ActualColumns (u-5)
  let T := ActualColumns (u-4)
  let V := ActualWidth (u-7)
  let J := ActualWidth (u-5)
  let K := ActualWidth (u-2)
  have hRoom : 7≤V := previous.1
  have hAd : Admissible V H := previous.2.1
  have hWidth : V+1=J := previous.2.2.1
  have hGrow : carry H V=1 := previous.2.2.2.1
  have hMap : ∀ j, nextColumns H V j=Qold j := previous.2.2.2.2.1
  have image : FourteenSixteenImageAt u :=
    held.1.1.1.1.1.1.1.1.1
  have history := image.2 secondOne
  dsimp only [TwelveSixteenHistoryAt] at history
  have qAd : Admissible J Qold := history.2.2.1
  have qFlat : carry Qold J=0 := history.2.2.2.1
  have qMap : ∀ j, nextColumns Qold J j=Pold j := history.2.2.2.2.1
  have original : FourteenOneSixteenAt u := image.1
  have survivor : FourteenOneSurvivorAt u := original.1
  have ports : TwelveOneEarlierAt u := survivor.2 secondOne
  have pAd : Admissible J Pold := ports.source_admissible
  have pGrow : carry Pold J=1 := ports.source_growing
  have pMap : ∀ j, nextColumns Pold J j=T j := ports.source_map
  have pWidth : J+1=K := ports.source_width
  have pHead : Pold 0=12 := ports.source_head
  have time : 6≤u := by
    by_cases later : 6≤u
    · exact later
    · have seedIndex : u-5=0 := by omega
      have seedHead : ActualColumns 0 0=7 := by rfl
      change ActualColumns (u-5) 0=12 at pHead
      rw [seedIndex] at pHead
      omega
  obtain ⟨_pClock,_pAd,_pMap,tWidthRaw⟩ := actual_previous (u-4) (by omega)
  have pIndex : (u-4)-1=u-5 := by omega
  rw [pIndex] at tWidthRaw
  change ActualWidth (u-4)=nextWidth Pold J at tWidthRaw
  have tWidth : ActualWidth (u-4)=K := by
    simp only [nextWidth,pGrow,Nat.one_ne_zero,if_false] at tWidthRaw
    omega
  have tAdRaw := actual_admissible (u-4)
  change Admissible (ActualWidth (u-4)) T at tAdRaw
  have tAd : Admissible K T := by simpa only [tWidth] using tAdRaw
  have low := lowMiddle
  have cb := callback
  dsimp only [C14XiZeroLowMiddleAt] at low
  dsimp only [C14XiZeroLowCallbackAt] at cb
  change 8≤H 6 ∧ H 6≤11 at hRange
  have hFive : H 5=3 := by omega
  have hOrdSix : carry H 6=0 := by omega
  have qOrdSix : carry Qold 6=1 := by omega
  have qRefSix : carry Qold (J-6)=1 := by omega
  have pFive : Pold 5=7 := by omega
  have tRefSix : carry T (K-6)=0 := by omega
  /- Actual widths are V>=7, J=V+1, K=J+1. The H, Qold and Pold
     index6 cells each use their own source width. H is the row at u-7,
     not the distinct canonical ancestry row at u-27. -/
  have hSix := actual_grow_cell H V 5 (Qold 5) hAd
    (by omega) hGrow (hMap 5)
  have hSeven := actual_grow_cell H V 6 (Qold 6) hAd
    (by omega) hGrow (hMap 6)
  have qSeven := actual_flat_cell Qold J 6 (Pold 6) qAd
    (by omega) qFlat (qMap 6)
  have pSix := actual_grow_cell Pold J 5 (T 5) pAd
    (by omega) pGrow (pMap 5)
  have pSeven := actual_grow_cell Pold J 6 (T 6) pAd
    (by omega) pGrow (pMap 6)
  rcases hSix with ⟨h6Bound,h6Lo,h6Hi,h6LoNext,h6HiNext,
    h6Ord,h6Ref,h6Delay,h6Emit⟩
  rcases hSeven with ⟨h7Bound,h7Lo,h7Hi,h7LoNext,h7HiNext,
    h7Ord,h7Ref,h7Delay,h7Emit⟩
  rcases qSeven with ⟨q7Bound,q7Lo,q7Hi,q7LoNext,q7HiNext,
    q7Ord,q7Ref,q7Emit⟩
  rcases pSix with ⟨p6Bound,p6Lo,p6Hi,p6LoNext,p6HiNext,
    p6Ord,p6Ref,p6Delay,p6Emit⟩
  rcases pSeven with ⟨p7Bound,p7Lo,p7Hi,p7LoNext,p7HiNext,
    p7Ord,p7Ref,p7Delay,p7Emit⟩
  have hDelay : extended H V (V-6)=3+carry H (V-6) := by omega
  have qLower : 9≤Qold 6 := by omega
  /- If H6 is10/11, its genuine reflected6 cut is1 and its growing
     emission is4/5. The supplied Qold reflected6=1 excludes those.
     H6=9 retains both reflected aliases throughout this calculation. -/
  have hBelowTen : H 6≤9 := by omega
  have qRange : 11≤Qold 6 ∧ Qold 6≤13 := by omega
  have pRange : 3≤Pold 6 ∧ Pold 6≤8 := by omega
  have pRefSix : carry Pold (J-6)=0 := by omega
  have pOrdSix : carry Pold 6=0 := by omega
  have pDelay : extended Pold J (J-6)=7 := by omega
  have tLower : 10≤T 6 := by omega
  have tCuts := folded_carry_transition T K 6 (by omega) tAd.2.2.2.1
  rw [show K-1-6=K-7 by omega] at tCuts
  have tUpper : T 6≤9 := by omega
  omega

theorem same_supplied_c14_seventeen_zero_low_middle_excluded(u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (K J : Nat) (v w c : Nat → Nat)
    (rows : C14SuppliedRows (u-20) K J v w c) :
    (((((((((((((((((((((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
    C14HighForwardCutsAt u ∧
    (ActualColumns ((u-17)-3) 3=17 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=0 ∧
      (carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
        carry (ActualColumns (u-17)) (ActualWidth (u-17)-4)=1 ∧
        ActualColumns (u-13) 3=4)) ∧
    (ActualColumns ((u-17)-3) 3=18 →
      carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0 →
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-4)=1 ∧
      ActualColumns (u-13) 3=4)) ∧
    (ActualColumns ((u-17)-3) 3=17 →
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)) ∧ OlderFourFifthAt u) ∧ OlderSixthAt u) ∧
    (ActualColumns (u-7) 5=18 →
      carry (ActualColumns (u-14)) (ActualWidth (u-14)-5)=0 →
      SeventeenD8LowAt u)) ∧
    ((C14SuppliedRows (u-20) K J v w c ∧
      C14FourthFifthAt K J (columnSum v K) (columnSum w K) (columnSum c J)) ∧
      (ActualColumns (u-7) 5=18 →
        carry (ActualColumns (u-14)) (ActualWidth (u-14)-5)=1))) ∧
    (ActualColumns (u-7) 5=18 →
      carry (ActualColumns (u-14)) (ActualWidth (u-14)-5)=1 ∧
      (carry (ActualColumns (u-15)) (ActualWidth (u-15)-4)=1 →
        carry (ActualColumns (u-15)) (ActualWidth (u-15)-5)=1 ∧
        carry (ActualColumns (u-15)) 5=1 ∧
        carry (ActualColumns (u-15)) 6=1 ∧
        SeventeenElevenSeventeenAt u ∧
        C14SeventeenOneZeroAt K J
          (columnSum v K) (columnSum w K) (columnSum c J)))) ∧ ActualColumns (u-7) 5≠18) ∧ OlderSeventeenBoundsAt u) ∧ ActualColumns (u-7) 5≤16) ∧ ActualColumns (u-7) 5≤14) ∧ ActualColumns (u-15) 4≠1) ∧
    C14XiZeroSourcePortsAt K J (columnSum v K) (columnSum w K) (columnSum c J)) ∧ columnSum c J 3=12) ∧ (columnSum c J 4=6 ∨ columnSum c J 4=7) ∧
      carry (columnSum c J) (J-4)=0 ∧ carry (columnSum c J) 5=0) ∧
      (columnSum v K 4=9 → C14XiZeroNineTargetAt u K J v c)) ∧ columnSum v K 4≠1) ∧
      (columnSum v K 4=0 → C14XiZeroZeroTargetAt u K J v c)) ∧
      (columnSum v K 4=0 → C14XiZeroZeroNeutralAt u K J v w c)) ∧
      (columnSum v K 4=0 → C14XiZeroZeroNextAt u K J v w c)) ∧
      (columnSum v K 4=0 → ActualColumns (u-15) 6≠9)) ∧
      (columnSum v K 4=0 →
        carry (columnSum c J) (J-6)=0 →
        carry (columnSum w K) (K-7)=0 →
        C14XiZeroLowMiddleAt u)) ∧
      (columnSum v K 4=0 →
        carry (columnSum c J) (J-6)=0 →
        carry (columnSum w K) (K-7)=0 →
        C14XiZeroLowCallbackAt u)) ∧
      (columnSum v K 4=0 →
        carry (columnSum c J) (J-6)=0 →
        carry (columnSum w K) (K-7)≠0) := by
  have whole := same_supplied_c14_seventeen_zero_low_callback u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero K J v w c rows
  refine ⟨whole,?_⟩
  intro targetZero sourceCut middleCut
  have lowMiddle := whole.1.2 targetZero sourceCut middleCut
  have callback := whole.2 targetZero sourceCut middleCut
  have zeroTarget := whole.1.1.1.1.1.2 targetZero
  dsimp only [C14XiZeroZeroTargetAt] at zeroTarget
  obtain ⟨pTen,pSeventeen,_pNextNot,_aNine,_sourceFifth,_cEleven,_cSeventh⟩ :=
    zeroTarget
  have low := lowMiddle
  dsimp only [C14XiZeroLowMiddleAt] at low
  have pThree : ActualColumns (u-15) 6=3 := by omega
  have fourData := held.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroFlatFourPortsAt] at fourData
  have qAd : Admissible (ActualWidth (u-15)) (ActualColumns (u-16)) :=
    fourData.2.2.1
  have qNextBit := carry_bounded (ActualColumns (u-16)) (ActualWidth (u-15))
    qAd.2.2.1 (ActualWidth (u-15)-8) (by omega)
  have pNext : ActualColumns (u-15) 7=9 ∨ ActualColumns (u-15) 7=10 := by omega
  have lowWhole := same_original_c14_seventeen_zero_d8_low u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero
  have old := lowWhole.1.1.1
  have selectedCuts := old.1.2.2.2.1 seventeen
  have fFour : ActualColumns (u-13) 3=4 := (selectedCuts.2 xiZero).2
  have oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1 :=
    old.2 seventeen
  have forward := old.1.2.2.1
  dsimp only [C14HighForwardCutsAt] at forward
  simp only [Nat.sub_sub] at forward
  have sameSeventeen : ActualColumns (u-20) 3=17 := by
    simpa only [Nat.sub_sub] using seventeen
  have lambdaZero : carry (ActualColumns (u-15)) (ActualWidth (u-15)-3)=0 :=
    (forward.1 sameSeventeen).1
  have hRange := same_actual_older_three_seventh_range u held secondOne previous
    epsilonZero fFour oldOne lambdaZero pTen pSeventeen pThree pNext
  exact same_actual_low_middle_callback_impossible u held secondOne previous
    lowMiddle callback hRange

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroLowMiddleExcluded
