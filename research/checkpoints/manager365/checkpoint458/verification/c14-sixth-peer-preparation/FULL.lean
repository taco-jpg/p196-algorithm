import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNext

/- SOURCE_ONLY_UNCOMPILED.
The entire selected97cc original15 result remains first.
Only the A4=0 conditional gains SAME P(u-15)6!=9.
Both reflected interpretations of P6=9 are retained through the actual
P/Gold/F/E/D/C/B equations before their common contradiction.
The low W-cut0/P6=3 branch and high C-cut1/P6=15 remain open.
The withdrawn W-cut1/P6<=8 proposal is not a theorem of this source.
-/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded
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

private theorem same_actual_older_ten_nine_excluded
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fFour : ActualColumns (u-13) 3=4)
    (oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)
    (lambdaZero : carry (ActualColumns (u-15)) (ActualWidth (u-15)-3)=0)
    (pTen : ActualColumns (u-15) 4=10) :
    ActualColumns (u-15) 5=17 → ActualColumns (u-15) 6≠9 := by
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
  intro pSeventeen pNine
  change Polder 5=17 at pSeventeen
  change Polder 6=9 at pNine
  have nRoomSeven : 7≤N := by
    by_cases wide : 7≤N
    · exact wide
    · have narrow : N=6 := by omega
      have mirror := pAd.2.2.2.1 5 (by omega)
      rw [show N-1-5=0 by omega] at mirror
      omega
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
  /- Both P6=9 reflected cuts are retained: the actual growing outputs
     are Gold6=7+rP6 and F6=16+rP6. No ordinary/reflected alias is merged. -/
  have trueGrowing :
      Gold 6=7+carry Polder (N-6) ∧ carry Gold (J-6)=0 ∧
      extended Gold J (J-6)=9 ∧ F 5=13 ∧
      F 6=16+carry Polder (N-6) ∧ carry F (Z-6)=1 := by omega
  have trueFlat :
      Eold 5=7 ∧ carry Eold 6=0 ∧ carry Eold (Z-6)=1 ∧
      Dold 5=16 ∧ carry Dold 6=1 ∧ carry Dold (Z-6)=1 ∧
      Cold 5=14 ∧ carry Cold 6=1 ∧ carry Cold (Z-6)=1 := by omega
  have eUpper : Eold 6≤16 := by omega
  have dUpper : Dold 6≤13 := by omega
  have cUpper : Cold 6≤8 := by omega
  have cLowerNext : 9≤Cold 6 := by omega
  omega

theorem same_supplied_c14_seventeen_zero_sixth_nine_excluded(u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (K J : Nat) (v w c : Nat → Nat)
    (rows : C14SuppliedRows (u-20) K J v w c) :
    ((((((((((((((((((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
      (columnSum v K 4=0 → ActualColumns (u-15) 6≠9) := by
  have whole := same_supplied_c14_seventeen_zero_next u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero K J v w c rows
  refine ⟨whole,?_⟩
  intro targetZero
  have zeroTarget := whole.1.1.2 targetZero
  dsimp only [C14XiZeroZeroTargetAt] at zeroTarget
  obtain ⟨pTen,pSeventeen,_pNextNot,_aNine,_cFourth,_cFifth,_cSixth⟩ :=
    zeroTarget
  have lowWhole := same_original_c14_seventeen_zero_d8_low u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero
  have original := lowWhole.1.1.1
  have selectedCuts := original.1.2.2.2.1 seventeen
  have fFour : ActualColumns (u-13) 3=4 := (selectedCuts.2 xiZero).2
  have oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1 :=
    original.2 seventeen
  have forward := original.1.2.2.1
  dsimp only [C14HighForwardCutsAt] at forward
  simp only [Nat.sub_sub] at forward
  have sameSeventeen : ActualColumns (u-20) 3=17 := by
    simpa only [Nat.sub_sub] using seventeen
  have lambdaZero :
      carry (ActualColumns (u-15)) (ActualWidth (u-15)-3)=0 :=
    (forward.1 sameSeventeen).1
  exact same_actual_older_ten_nine_excluded u held secondOne previous
    epsilonZero fFour oldOne lambdaZero pTen pSeventeen

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded

namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded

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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (a lo hi loNext hiNext out : Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.FlatCell

example : ∀ (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (flat : carry q K=0) (map : nextColumns q K j=out),
  FlatCell (q j) (carry q j) (carry q (K-j))
      (carry q (j+1)) (carry q (K-(j+1))) out := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.actual_flat_cell

example : ∀ (a lo hi delay loNext hiNext delayNext out : Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.GrowCell

example : ∀ (q : Nat → Nat) (K j out : Nat) (admissible : Admissible K q)
    (room : j<K) (growing : carry q K=1) (map : nextColumns q K j=out),
  GrowCell (q j) (carry q j) (carry q (K-j)) (extended q K (K-j))
      (carry q (j+1)) (carry q (K-(j+1)))
      (extended q K (K-(j+1))) out := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.actual_grow_cell

example : ∀ (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fFour : ActualColumns (u-13) 3=4)
    (oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)
    (lambdaZero : carry (ActualColumns (u-15)) (ActualWidth (u-15)-3)=0)
    (pTen : ActualColumns (u-15) 4=10),
  ActualColumns (u-15) 5=17 → ActualColumns (u-15) 6≠9 := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.same_actual_older_ten_nine_excluded

example : ∀ (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (K J : Nat) (v w c : Nat → Nat)
    (rows : C14SuppliedRows (u-20) K J v w c),
  ((((((((((((((((((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
      (columnSum v K 4=0 → ActualColumns (u-15) 6≠9) := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.same_supplied_c14_seventeen_zero_sixth_nine_excluded

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.FlatCell
#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.actual_flat_cell
#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.GrowCell
#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.actual_grow_cell
#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.same_actual_older_ten_nine_excluded
#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.same_supplied_c14_seventeen_zero_sixth_nine_excluded
end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded

namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne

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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne.SeventeenElevenSeventeenAt

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne.SeventeenElevenSeventeenAt

example : ∀ (K J : Nat) (A W C : Nat → Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne.C14SeventeenOneZeroAt

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne.C14SeventeenOneZeroAt

example (u : Nat) : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne.SeventeenElevenSeventeenAt u =
  (let A := ActualColumns (u-20)
  let T := ActualColumns (u-19)
  let S := ActualColumns (u-18)
  let R := ActualColumns (u-17)
  let Q := ActualColumns (u-16)
  let P := ActualColumns (u-15)
  let L := ActualWidth (u-20)
  let M := ActualWidth (u-18)
  let N := ActualWidth (u-15)
  6≤L ∧ L+1=M ∧ M+1=N ∧
  A 4=1 ∧ A 5=0 ∧ carry A 5=0 ∧ carry A 6=0 ∧
  carry A (L-4)=0 ∧ carry A (L-5)=0 ∧ carry A (L-6)≤1 ∧
  T 4=9 ∧ T 5=1 ∧ S 4=9 ∧ S 5=4 ∧
  R 4=12 ∧ R 5=13 ∧ Q 4=5 ∧ Q 5=8 ∧
  carry Q (N-6)=1 ∧ P 4=11 ∧ P 5=17) := rfl

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne

namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes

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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes.OlderSeventeenBoundsAt

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes.OlderSeventeenBoundsAt


end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes

namespace Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine.FourteenEightZeroNineAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine.FourteenEightZeroNineAt

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine.EightZeroNinePortsAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine.EightZeroNinePortsAt

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine.FourteenEightZeroNineAt u =
  (FourteenEightZeroAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    EightZeroNinePortsAt u)) := rfl

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine.EightZeroNinePortsAt u =
  (let F := ActualColumns (u-13)
  let G := ActualColumns (u-14)
  let P := ActualColumns (u-15)
  let J := ActualWidth (u-14)
  let N := ActualWidth (u-15)
  4≤N ∧ N+1=J ∧ Admissible N P ∧ carry P N=1 ∧
  (∀ j, nextColumns P N j=G j) ∧
  P 0=9 ∧ P 1=9 ∧ P 2=10 ∧
  carry P 1=0 ∧ carry P 2=0 ∧ carry P 3=1 ∧
  carry P (N-1)=1 ∧ carry P (N-2)=1 ∧
  extended P N (N-1)=0 ∧ extended P N (N-2)=0 ∧
  extended P N (N-3)=carry P (N-3) ∧
  G 3=(P 3+1)%10+carry P (N-3) ∧
  carry P 4=(P 3+1)/10 ∧
  carry P (N-3)=(P 3+carry P (N-4))/10 ∧
  extended P N (N-4)=(P 3+carry P (N-4))%10 ∧
  3≤F 3 ∧ F 3≤9 ∧ G 3=F 3 ∧
  carry G 4=0 ∧ carry G (J-3)=0 ∧
  F 3+carry G (J-4)≤9 ∧
  carry P 4=carry P (N-3) ∧
  P 3+1=F 3+9*carry P (N-3)) := rfl

end Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine

namespace Direct196Nongrowth.TwoEntry1191ZeroEightZero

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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZero.FourteenEightZeroAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZero.FourteenEightZeroAt

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZero.EightZeroPortsAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZero.EightZeroPortsAt

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZero.FourteenEightZeroAt u =
  (FourteenEightAncestorAt u ∧
    (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
      carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
        EightZeroPortsAt u)) := rfl

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZero.EightZeroPortsAt u =
  (let H := ActualColumns (u-7)
  let B := ActualColumns (u-9)
  let C := ActualColumns (u-10)
  let D := ActualColumns (u-11)
  let E := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let G := ActualColumns (u-14)
  let K := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let J := ActualWidth (u-14)
  let beta := carry H (K-2)
  let gamma := carry H (K-3)
  let xi := carry B (M-3)
  6≤M ∧ carry B (M-2)=0 ∧
  ActualWidth (u-11)=M ∧ Admissible M D ∧ carry D M=0 ∧
  (∀ j, nextColumns D M j=C j) ∧
  D 0=4 ∧ D 1=2 ∧ carry D 1=0 ∧ carry D 2=0 ∧
  carry D (M-1)=0 ∧ carry D (M-2)=0 ∧
  D 2=beta ∧ carry D 3=0 ∧ carry D (M-3)=1 ∧
  ActualWidth (u-12)=M ∧ Admissible M E ∧ carry E M=0 ∧
  (∀ j, nextColumns E M j=D j) ∧
  E 0=2 ∧ E 1=1 ∧ carry E 1=0 ∧ carry E 2=0 ∧
  carry E (M-1)=0 ∧ carry E (M-2)=0 ∧
  E 2=0 ∧ carry E 3=0 ∧ carry E (M-3)=beta ∧
  ActualWidth (u-13)=M ∧ Admissible M F ∧ carry F M=0 ∧
  (∀ j, nextColumns F M j=E j) ∧
  F 0=1 ∧ F 1=0 ∧ carry F 1=0 ∧ carry F 2=0 ∧
  carry F (M-1)=0 ∧ carry F (M-2)=1 ∧
  F 2=10 ∧ carry F 3=1 ∧ carry F (M-3)=0 ∧
  5≤J ∧ J+1=M ∧ Admissible J G ∧ carry G J=1 ∧
  (∀ j, nextColumns G J j=F j) ∧
  G 0=10 ∧ G 1=9 ∧ carry G 1=1 ∧ carry G 2=1 ∧
  carry G (J-1)=0 ∧ carry G (J-2)=0 ∧
  G 2=0 ∧ carry G 3=0 ∧
  extended G J (J-3)=carry G (J-3) ∧
  F 3=G 3%10+carry G (J-3) ∧ F 3≤10 ∧
  (C 3=D 3%10+(D 3+carry D (M-4))%10 ∧
    carry D 4=D 3/10 ∧
    carry D (M-3)=(D 3+carry D (M-4))/10) ∧
  (D 3=E 3%10+(E 3+carry E (M-4))%10 ∧
    carry E 4=E 3/10 ∧
    carry E (M-3)=(E 3+carry E (M-4))/10) ∧
  (E 3=(F 3+1)%10+(F 3+carry F (M-4))%10 ∧
    carry F 4=(F 3+1)/10 ∧
    carry F (M-3)=(F 3+carry F (M-4))/10) ∧
  (beta=0 → gamma=1 ∧ C 3=12+4*xi ∧ D 3=16+2*xi ∧
    E 3=8+xi ∧
    ((xi=0 ∧ F 3=3 ∧ carry F 4=0 ∧ carry F (M-4)=1) ∨
     (xi=1 ∧ (F 3=4 ∨ F 3=9) ∧ carry F (M-4)=0))) ∧
  (gamma=0 → beta=1 ∧ xi=0 ∧ C 3=12 ∧ D 3=16 ∧
    E 3=18 ∧ F 3=8 ∧ carry F 4=0 ∧ carry F (M-4)=1)) := rfl

end Direct196Nongrowth.TwoEntry1191ZeroEightZero

namespace Direct196Nongrowth.TwoEntry1191ZeroEightAncestor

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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightAncestor.FourteenEightAncestorAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightAncestor.FourteenEightAncestorAt

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightAncestor.EightPredecessorPortsAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightAncestor.EightPredecessorPortsAt

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightAncestor.FourteenEightAncestorAt u =
  (FourteenSixteenSecondElevenAt u ∧
    (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
      EightPredecessorPortsAt u)) := rfl

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightAncestor.EightPredecessorPortsAt u =
  (let H := ActualColumns (u-7)
  let A := ActualColumns (u-8)
  let B := ActualColumns (u-9)
  let C := ActualColumns (u-10)
  let K := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let beta := carry H (K-2)
  let gamma := carry H (K-3)
  let epsilon := carry B (M-1)
  let zeta := carry B (M-2)
  let xi := carry B (M-3)
  let eta := carry B (M-4)
  ActualWidth (u-10)=M ∧ Admissible M C ∧ carry C M=0 ∧
  (∀ j, nextColumns C M j=B j) ∧
  C 0=8 ∧ carry C 1=0 ∧ carry C (M-1)=0 ∧
  C 1=4+4*epsilon ∧ carry C 2=0 ∧ carry C (M-2)=epsilon ∧
  B 2=3+4*beta+9*zeta ∧ carry B 3=zeta ∧
  extended B M (M-3)+zeta=3+4*beta+xi ∧
  C 2=1+10*epsilon+2*beta+5*zeta ∧ carry C 3=epsilon ∧
  carry C (M-3)+zeta=1 ∧
  (B 3=(C 3+epsilon)%10+(C 3+carry C (M-4))%10 ∧
    carry C 4=(C 3+epsilon)/10 ∧
    carry C (M-3)=(C 3+carry C (M-4))/10) ∧
  (B 4=(C 4+carry C 4)%10+(C 4+carry C (M-5))%10 ∧
    carry C 5=(C 4+carry C 4)/10 ∧
    carry C (M-4)=(C 4+carry C (M-5))/10) ∧
  ((beta=0 ∧ gamma=0 ∧ zeta=1 ∧ xi=0 ∧ eta=0 ∧
      B 3=9 ∧ carry B 4=1 ∧ extended B M (M-4)=9) ∨
   (beta=0 ∧ gamma=1 ∧ B 3=4+9*xi ∧ carry B 4=xi ∧
      extended B M (M-4)+xi=4+eta) ∨
   (beta=1 ∧ gamma=0 ∧ B 3=5+9*xi ∧ carry B 4=xi ∧
      extended B M (M-4)+xi=5+eta) ∨
   (beta=1 ∧ gamma=1 ∧ zeta=0 ∧ xi=1 ∧ eta=1 ∧
      B 3=9 ∧ carry B 4=0 ∧ extended B M (M-4)=0)) ∧
  (beta=0 → gamma=0 →
    B 4≤8 ∧ carry B 5=0 ∧ A 4=B 4+10 ∧ carry A 5=1 ∧
      H 4=2*B 4+carry A (K-5))) := rfl

end Direct196Nongrowth.TwoEntry1191ZeroEightAncestor

namespace Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven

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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven.FourteenSixteenSecondElevenAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven.FourteenSixteenSecondElevenAt

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven.FourteenSixteenSecondElevenAt u =
  (FourteenSixteenAncestorAt u ∧
    (GrowingFifteenPreviousAt u →
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-1)=1)) := rfl

end Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven

namespace Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst
open Direct196Nongrowth.TwoEntry1191ZeroFourteenTen
open Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor.FourteenSixteenAncestorAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor.FourteenSixteenAncestorAt

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor.GrowingSixteenIntoSevenAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor.GrowingSixteenIntoSevenAt

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor.FourteenSixteenAncestorAt u =
  (FourteenSixteenImageAt u ∧
    (GrowingFifteenPreviousAt u → GrowingSixteenIntoSevenAt u)) := rfl

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor.GrowingSixteenIntoSevenAt u =
  (let H := ActualColumns (u-7)
  let A := ActualColumns (u-8)
  let B := ActualColumns (u-9)
  let K := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let alpha := carry H (K-1)
  let beta := carry H (K-2)
  let epsilon := carry B (M-1)
  6≤M ∧ M+1=K ∧ Admissible M B ∧ carry B M=1 ∧
  (∀ j, nextColumns B M j=A j) ∧
  B 0=16 ∧ carry B 1=1 ∧
  B 1=4+4*alpha+9*epsilon ∧ carry B 2=epsilon ∧
  extended B M (M-1)=6+epsilon ∧
  extended B M (M-2)+epsilon=4+4*alpha+carry B (M-2) ∧
  (A 2=(B 2+epsilon)%10+extended B M (M-2) ∧
    carry B 3=(B 2+epsilon)/10 ∧
    carry B (M-2)=(B 2+carry B (M-3))/10 ∧
    extended B M (M-3)=(B 2+carry B (M-3))%10) ∧
  1≤alpha+beta) := rfl

end Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor

namespace Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst
open Direct196Nongrowth.TwoEntry1191ZeroFourteenTen
open Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage.FourteenSixteenImageAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage.FourteenSixteenImageAt

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage.TwelveSixteenHistoryAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage.TwelveSixteenHistoryAt

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage.GrowingFifteenPreviousAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage.GrowingFifteenPreviousAt

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage.FourteenSixteenImageAt u =
  (FourteenOneSixteenAt u ∧
  (ActualColumns (u-2) 1=1 → TwelveSixteenHistoryAt u)) := rfl

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage.TwelveSixteenHistoryAt u =
  (let P := ActualColumns (u-5)
  let Q := ActualColumns (u-6)
  let H := ActualColumns (u-7)
  let J := ActualWidth (u-5)
  let K := ActualWidth (u-7)
  6≤J ∧ ActualWidth (u-6)=J ∧ Admissible J Q ∧ carry Q J=0 ∧
  (∀ j, nextColumns Q J j=P j) ∧
  Q 0=6 ∧ Q 1=8 ∧ Q 2=5 ∧ Q 3=9 ∧
  carry Q 1=0 ∧ carry Q 2=0 ∧ carry Q 3=0 ∧ carry Q 4=0 ∧
  carry Q (J-1)=0 ∧ carry Q (J-2)=0 ∧
  carry Q (J-3)=0 ∧ carry Q (J-4)=0 ∧
  Q 4≤9 ∧ carry Q 5=0 ∧ P 4=2*Q 4+carry Q (J-5) ∧
  ((K=J ∧ Admissible K H ∧ carry H K=0 ∧
      (∀ j, nextColumns H K j=Q j) ∧
      H 0=3 ∧ H 1=4 ∧ H 2=2 ∧
      carry H 1=0 ∧ carry H 2=0 ∧ carry H 3=0 ∧
      carry H (K-1)=0 ∧ carry H (K-2)=0 ∧
      carry H (K-3)=1 ∧ carry H (K-4)=1 ∧
      ((H 3=9 ∧ carry H 4=0) ∨ (H 3=14 ∧ carry H 4=1))) ∨
    GrowingFifteenPreviousAt u)) := rfl

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage.GrowingFifteenPreviousAt u =
  (let H := ActualColumns (u-7)
  let A := ActualColumns (u-8)
  let K := ActualWidth (u-7)
  let alpha := carry H (K-1)
  let beta := carry H (K-2)
  let gamma := carry H (K-3)
  let delta := carry H (K-4)
  7≤K ∧ Admissible K H ∧
  K+1=ActualWidth (u-5) ∧ carry H K=1 ∧
  (∀ j, nextColumns H K j=ActualColumns (u-6) j) ∧
  H 0=15 ∧ H 1=2+9*alpha ∧ carry H 2=alpha ∧
  H 2=3+9*beta ∧ carry H 3=beta ∧
  H 3=6+9*gamma ∧ carry H 4=gamma ∧
  (ActualColumns (u-6) 4+gamma=(H 4+gamma)%10+6+delta ∧
    delta=(H 4+carry H (K-5))/10 ∧
    carry H 5=(H 4+gamma)/10) ∧
  ActualWidth (u-8)=K ∧ Admissible K A ∧ carry A K=0 ∧
  (∀ j, nextColumns A K j=H j) ∧
  A 0=7 ∧ carry A 1=0 ∧ carry A (K-1)=1 ∧
  A 1=11+4*alpha ∧ carry A 2=1 ∧ carry A (K-2)=alpha ∧
  A 2=1+10*alpha+4*beta ∧ carry A 3=alpha ∧
  carry A (K-3)=beta ∧ carry A 4=beta ∧
  ((alpha=0 ∧ A 3=3+10*beta+4*gamma ∧ carry A (K-4)=gamma) ∨
   (alpha=1 ∧ A 3=2+10*beta+5*gamma ∧ carry A (K-4)+gamma=1))) := rfl

end Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage

namespace Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStep
open Direct196Nongrowth.TwoEntry1191ZeroNineFiveStepPrevious
open Direct196Nongrowth.ThreeEntryElevenCountZeroCanonicalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenFirst
open Direct196Nongrowth.TwoEntry1191ZeroFourteenTen
open Direct196Nongrowth.TwoEntry1191ZeroFourteenOneSurvivor

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded.FourteenOneSixteenAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded.FourteenOneSixteenAt

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded.FourteenOneSixteenAt u =
  (FourteenOneSurvivorAt u ∧
  (ActualColumns (u-2) 1=1 →
    ActualColumns (u-5) 1=16 ∧
    carry (ActualColumns (u-5)) (ActualWidth (u-5)-2)=1 ∧
    carry (ActualColumns (u-5)) (ActualWidth (u-5)-3)=1 ∧
    ActualColumns (u-5) 2=10 ∧ ActualColumns (u-5) 3=18 ∧
    carry (ActualColumns (u-5)) 4=1 ∧
    (ActualColumns (u-2) 3=2 ∨ ActualColumns (u-2) 3=3))) := rfl

end Direct196Nongrowth.TwoEntry1191ZeroFourteenSevenExcluded

namespace Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroEightAncestor
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open Direct196Nongrowth.ActualFourteenSixteenC14Ports

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0),
  FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u := @Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts.same_original_earlier_fourth_ports

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts.same_original_earlier_fourth_ports

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts.EarlierFourthPortsAt

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts.EarlierFourthPortsAt

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts.C14HighForwardCutsAt

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts.C14HighForwardCutsAt

example (u : Nat) : Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts.EarlierFourthPortsAt u =
  (let H := ActualColumns (u-7)
  let F := ActualColumns (u-13)
  let K := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let oldBeta := carry H (K-2)
  let oldGamma := carry H (K-3)
  let fRefFourth := carry F (M-4)
  ((oldBeta=0 ∧ oldGamma=1 ∧
      ((F 3=3 ∧ fRefFourth=1) ∨
       ((F 3=4 ∨ F 3=9) ∧ fRefFourth=0))) ∨
   (oldBeta=1 ∧ oldGamma=0 ∧ F 3=8 ∧ fRefFourth=1) ∨
   (oldBeta=1 ∧ oldGamma=1 ∧
      (((F 3=4 ∨ F 3=9) ∧ fRefFourth=0) ∨
       (F 3=6 ∧ fRefFourth=1) ∨ F 3=8)))) := rfl

example (u : Nat) : Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts.C14HighForwardCutsAt u =
  (let r := u-17
  let A := ActualColumns (r-3)
  let T := ActualColumns (r-2)
  let R := ActualColumns r
  let Q := ActualColumns (u-16)
  let P := ActualColumns (u-15)
  let F := ActualColumns (u-13)
  let H := ActualColumns (u-7)
  let M := ActualWidth (r-1)
  let K := ActualWidth r
  let N := ActualWidth (u-15)
  let xi := carry T (M-4)
  let rho := carry R (K-4)
  let sigma := carry Q (N-4)
  let lambda := carry P (N-3)
  let oldBeta := carry H (ActualWidth (u-7)-2)
  (A 3=17 → lambda=0 ∧ R 3=5+xi ∧
    ((xi=0 ∧ rho+sigma=1 ∧ F 3=3+rho) ∨
     (xi=1 ∧ sigma=0 ∧ F 3=6+2*rho ∧ oldBeta=1))) ∧
  (A 3=18 → lambda=1 ∧ R 3=7+xi ∧
    ((xi=0 ∧ rho=1 ∧ F 3=3+sigma) ∨
     (xi=1 ∧ sigma=1 ∧ F 3=6+2*rho ∧ oldBeta=1)))) := rfl

end Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts

namespace Direct196Nongrowth.ActualFourteenSixteenC14OlderFifth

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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fFour : ActualColumns (u-13) 3=4)
    (oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1),
  FourteenEightZeroFourFourteenAt u ∧ OlderFourFifthAt u := @Direct196Nongrowth.ActualFourteenSixteenC14OlderFifth.same_actual_older_four_fifth

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14OlderFifth.same_actual_older_four_fifth

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14OlderFifth.OlderFourFifthAt

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14OlderFifth.OlderFourFifthAt

example (u : Nat) : Direct196Nongrowth.ActualFourteenSixteenC14OlderFifth.OlderFourFifthAt u =
  (let H := ActualColumns (u-7)
  let Aold := ActualColumns (u-8)
  let Bold := ActualColumns (u-9)
  let Qold := ActualColumns (u-6)
  let Pold := ActualColumns (u-5)
  let V := ActualWidth (u-7)
  let Z := ActualWidth (u-9)
  let Jold := ActualWidth (u-5)
  carry H (V-2)=1 ∧ carry H (V-3)=1 ∧
  Bold 3=9 ∧ carry Bold 4=0 ∧ carry Bold (Z-4)=1 ∧
  extended Bold Z (Z-4)=0 ∧
  Bold 4=9 ∧ carry Bold 5=0 ∧ carry Bold (Z-5)=1 ∧
  Aold 4=9 ∧ carry Aold 5=1 ∧ carry Aold (V-5)=0 ∧
  H 4=9 ∧ carry H 5=1 ∧ carry H (V-4)≤1 ∧
  Qold 4=5+carry H (V-4) ∧
  Pold 4=2*Qold 4+carry Qold (Jold-5) ∧ Pold 4≤13) := rfl

end Direct196Nongrowth.ActualFourteenSixteenC14OlderFifth

namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenD8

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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0),
  ((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
      SeventeenD8LowAt u) := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenD8.same_original_c14_seventeen_zero_d8_low

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenD8.same_original_c14_seventeen_zero_d8_low

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenD8.SeventeenD8LowAt

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenD8.SeventeenD8LowAt

example : ∀ (s K J : Nat) (v w c : Nat → Nat)
    (held : C14SuppliedRows s K J v w c)
    (seventeen : ActualColumns s 3=17),
  (C14SuppliedRows s K J v w c ∧
      C14FourthFifthAt K J (columnSum v K) (columnSum w K) (columnSum c J)) ∧
    K=ActualWidth s ∧ ActualColumns s 4≤9 := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenD8.same_actual_c14_seventeen_fifth_le_nine

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenD8.same_actual_c14_seventeen_fifth_le_nine

example (u : Nat) : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenD8.SeventeenD8LowAt u =
  (let A := ActualColumns (u-20)
  let T := ActualColumns (u-19)
  let S := ActualColumns (u-18)
  let R := ActualColumns (u-17)
  let Q := ActualColumns (u-16)
  let P := ActualColumns (u-15)
  let L := ActualWidth (u-20)
  let M := ActualWidth (u-18)
  let N := ActualWidth (u-15)
  6≤L ∧ L+1=M ∧ M+1=N ∧
  A 4=10 ∧ A 5=9 ∧ carry A 5=1 ∧ carry A 6=1 ∧
  carry A (L-4)=1 ∧ carry A (L-5)=0 ∧ carry A (L-6)=0 ∧
  T 4=9 ∧ T 5=0 ∧ S 4=9 ∧ S 5=2 ∧
  R 4=12 ∧ R 5=11 ∧ Q 4=5 ∧ Q 5=4 ∧ P 4=11 ∧ P 5=9) := rfl

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenD8

namespace Direct196Nongrowth.KFourUnitFourPreviousImageCore

open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnKernel.PalindromeBridge

set_option autoImplicit false
set_option Elab.async false

example : ∀ (w z : Nat → Nat) (K R : Nat),
  Prop := @Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits

#print axioms Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits


end Direct196Nongrowth.KFourUnitFourPreviousImageCore

namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroWindow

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
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenFifthExcluded
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenHighRange
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenEarlierOneExcluded

set_option autoImplicit false
set_option Elab.async false

example : ∀ (K J : Nat) (A W C : Nat → Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroWindow.C14XiZeroSourcePortsAt

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroWindow.C14XiZeroSourcePortsAt

example (K J : Nat) (A W C : Nat → Nat) : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroWindow.C14XiZeroSourcePortsAt K J A W C =
  (let epsilon := carry C (J-4)
  let eta := carry C (J-5)
  let zeta := carry C (J-6)
  let tau := carry W (K-6)
  7≤J ∧ (C 3=3 ∨ C 3=12) ∧ (A 4=0 ∨ A 4=1 ∨ A 4=9) ∧
  epsilon≤1 ∧ eta≤1 ∧ zeta≤1 ∧ tau≤1 ∧ C 5≤18 ∧
  ((A 4≤1 ∧ W 4=10 ∧ carry W 5=1 ∧
      carry W (K-5)=A 4 ∧ C 4=7+9*epsilon ∧
      carry C 5=epsilon ∧ extended C J (J-5)+epsilon=7+eta) ∨
   (A 4=9 ∧ W 4=9 ∧ carry W 5=0 ∧
      carry W (K-5)=1 ∧ C 4=6+9*epsilon ∧
      carry C 5=epsilon ∧ extended C J (J-5)+epsilon=6+eta)) ∧
  eta=(C 5+zeta)/10 ∧ carry C 6=(C 5+epsilon)/10 ∧
  extended C J (J-6)=(C 5+zeta)%10 ∧
  W 5+10*carry C 6=C 5+6+carry W 5+eta ∧
  carry W (K-5)=(W 5+tau)/10 ∧
  carry W 6=(W 5+carry W 5)/10 ∧
  A 5+10*(carry W 6+carry W (K-5))=2*W 5+carry W 5+tau ∧
  (A 4=0 → (C 5≤2 ∨ (9≤C 5 ∧ C 5≤11)) ∧
    (C 5=9 → epsilon=1)) ∧
  (A 4=1 → 2≤C 5 ∧ C 5≠10 ∧ (C 5=9 → epsilon=0)) ∧
  (A 4=9 → 3≤C 5 ∧ C 5≠10 ∧ C 5≠11 ∧
    (C 5=9 → epsilon=0)) ∧
  C 4≠9 ∧ C 4≠18) := rfl

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroWindow

namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNineTarget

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
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenFifthExcluded
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenHighRange
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenEarlierOneExcluded
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroWindow
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneExcluded
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroThreeExcluded
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroHighExcluded

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u K J : Nat) (v c : Nat → Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNineTarget.C14XiZeroNineTargetAt

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNineTarget.C14XiZeroNineTargetAt

example (u K J : Nat) (v c : Nat → Nat) : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNineTarget.C14XiZeroNineTargetAt u K J v c =
  (carry (ActualColumns (u-20)) (ActualWidth (u-20)-5)=0 ∧
  carry (ActualColumns (u-19)) (ActualWidth (u-18)-5)=1 ∧
  ActualColumns (u-15) 4=2 ∧
  columnSum v K 5≤9 ∧ columnSum c J 5≠9 ∧
  ((3≤columnSum c J 5 ∧ columnSum c J 5≤8) ∨
    (12≤columnSum c J 5 ∧ columnSum c J 5≤17))) := rfl

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNineTarget

namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroZeroTarget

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
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenFifthExcluded
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenHighRange
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenEarlierOneExcluded
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroWindow
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneExcluded
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroThreeExcluded
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroHighExcluded
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNineTarget
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroOneExcluded

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u K J : Nat) (v c : Nat → Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroZeroTarget.C14XiZeroZeroTargetAt

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroZeroTarget.C14XiZeroZeroTargetAt

example (u K J : Nat) (v c : Nat → Nat) : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroZeroTarget.C14XiZeroZeroTargetAt u K J v c =
  (ActualColumns (u-15) 4=10 ∧ ActualColumns (u-15) 5=17 ∧
  ActualColumns (u-15) 6≠0 ∧ columnSum v K 5=9 ∧
  columnSum c J 4=7 ∧ columnSum c J 5=11 ∧
  ((columnSum c J 6=0 ∧ carry (columnSum c J) (J-6)=0) ∨
   (columnSum c J 6=9 ∧
     (carry (columnSum c J) (J-6)=0 ∨ carry (columnSum c J) (J-6)=1)))) := rfl

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroZeroTarget

namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNeutralTarget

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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u K J : Nat) (v w c : Nat → Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNeutralTarget.C14XiZeroZeroNeutralAt

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNeutralTarget.C14XiZeroZeroNeutralAt

example (u K J : Nat) (v w c : Nat → Nat) : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNeutralTarget.C14XiZeroZeroNeutralAt u K J v w c =
  (columnSum c J 6=9 ∧
  1≤columnSum c J 7 ∧ columnSum c J 7≤12 ∧
  (carry (columnSum c J) (J-6)=0 →
    columnSum c J 7≤9 ∧
    1≤ActualColumns (u-15) 6 ∧ ActualColumns (u-15) 6≤12) ∧
  (carry (columnSum c J) (J-6)=1 →
    columnSum c J 7≤11 ∧ columnSum w K 6=2 ∧ columnSum v K 6=5 ∧
    ActualColumns (u-19) 6=14 ∧ ActualColumns (u-18) 6=8 ∧
    ActualColumns (u-17) 6=18 ∧ ActualColumns (u-16) 6=17 ∧
    carry (ActualColumns (u-17)) (ActualWidth (u-15)-7)=1 ∧
    (ActualColumns (u-15) 6=15 ∨ ActualColumns (u-15) 6=16))) := rfl

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNeutralTarget

namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNext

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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u K J : Nat) (v w c : Nat → Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNext.C14XiZeroZeroNextAt

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNext.C14XiZeroZeroNextAt

example : ∀ (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (K J : Nat) (v w c : Nat → Nat)
    (rows : C14SuppliedRows (u-20) K J v w c),
  (((((((((((((((((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
      (columnSum v K 4=0 → C14XiZeroZeroNextAt u K J v w c) := @Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNext.same_supplied_c14_seventeen_zero_next

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNext.same_supplied_c14_seventeen_zero_next

example (u K J : Nat) (v w c : Nat → Nat) : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNext.C14XiZeroZeroNextAt u K J v w c =
  (columnSum c J 7≤9 ∧
  (carry (columnSum c J) (J-6)=1 →
    columnSum c J 7=9 ∧ carry (columnSum c J) (J-7)=1 ∧
    carry (columnSum c J) (J-8)=1 ∧ carry (columnSum c J) 8=1 ∧
    extended (columnSum c J) J (J-8)=0 ∧ columnSum w K 7=0 ∧
    (columnSum v K 7=0 ∨ columnSum v K 7=1) ∧
    (ActualColumns (u-19) 7=5 ∨ ActualColumns (u-19) 7=6) ∧
    11≤ActualColumns (u-18) 7 ∧ ActualColumns (u-18) 7≤14 ∧
    10≤ActualColumns (u-17) 7 ∧ ActualColumns (u-17) 7≤13 ∧
    1≤ActualColumns (u-16) 7 ∧ ActualColumns (u-16) 7≤8 ∧
    carry (ActualColumns (u-16)) (ActualWidth (u-15)-7)=0 ∧
    ActualColumns (u-15) 6=15 ∧
    ActualColumns (u-15) 7=2*ActualColumns (u-16) 7+1+
      carry (ActualColumns (u-16)) (ActualWidth (u-15)-8))) := rfl

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNext

namespace DecimalDigits



set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat),
  Nat → Nat := @DecimalDigits.carry

#print axioms DecimalDigits.carry

example : ∀ (q : Nat → Nat) (L i : Nat),
  Nat := @DecimalDigits.extended

#print axioms DecimalDigits.extended

example : ∀ (q : Nat → Nat) (L : Nat)
    (hq : ∀ i, i < L → q i ≤ 18),
  ∀ i, i ≤ L → carry q i ≤ 1 := @DecimalDigits.carry_bounded

#print axioms DecimalDigits.carry_bounded

example : ∀ (d : Nat → Nat) (L : Nat) (i : Nat),
  Nat := @DecimalDigits.columnSum

#print axioms DecimalDigits.columnSum

example : ∀ (d : Nat → Nat) (L : Nat) (i : Nat),
  Nat := @DecimalDigits.reflected

#print axioms DecimalDigits.reflected

example : ∀ (n : Nat) (d : Nat → Nat) (L : Nat),
  Prop := @DecimalDigits.Canonical

#print axioms DecimalDigits.Canonical

example (q : Nat → Nat) (L i : Nat) : DecimalDigits.extended q L i =
  (if i < L then output q i else carry q L) := rfl

example (d : Nat → Nat) (L : Nat) (i : Nat) : DecimalDigits.columnSum d L i =
  (d i + reflected d L i) := rfl

example (d : Nat → Nat) (L : Nat) (i : Nat) : DecimalDigits.reflected d L i =
  (d (L - 1 - i)) := rfl

example (n : Nat) (d : Nat → Nat) (L : Nat) : DecimalDigits.Canonical n d L =
  (0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n) := rfl

end DecimalDigits

namespace FoldedDecimal

open DecimalDigits

set_option autoImplicit false
set_option Elab.async false

example : ∀ (L : Nat) (q : Nat → Nat),
  Prop := @FoldedDecimal.Admissible

#print axioms FoldedDecimal.Admissible

example : ∀ (q : Nat → Nat) (L : Nat) (i : Nat),
  Nat := @FoldedDecimal.nextColumns

#print axioms FoldedDecimal.nextColumns

example : ∀ (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)),
  carry q (i + 1) = (q i + carry q i) / 10 ∧
    carry q (L - i) = (q i + carry q (L - 1 - i)) / 10 := @FoldedDecimal.folded_carry_transition

#print axioms FoldedDecimal.folded_carry_transition

example : ∀ (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 0),
  nextColumns q L i =
      (q i + carry q i) % 10 + (q i + carry q (L - 1 - i)) % 10 := @FoldedDecimal.folded_emission_no_overflow

#print axioms FoldedDecimal.folded_emission_no_overflow

example : ∀ (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hc : carry q L = 1),
  nextColumns q L i =
      (q i + carry q i) % 10 + extended q L (L - i) := @FoldedDecimal.folded_emission_overflow

#print axioms FoldedDecimal.folded_emission_overflow

example : ∀ (q : Nat → Nat) (L i : Nat)
    (hi : i < L) (hs : ∀ j, j < L → q j = q (L - 1 - j)),
  extended q L (L - (i + 1)) =
      (q i + carry q (L - 1 - i)) % 10 := @FoldedDecimal.folded_delay_update

#print axioms FoldedDecimal.folded_delay_update

example (L : Nat) (q : Nat → Nat) : FoldedDecimal.Admissible L q =
  (0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧
  (∀ i, i < L → q i = q (L - 1 - i)) ∧
  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)) := rfl

example (q : Nat → Nat) (L : Nat) (i : Nat) : FoldedDecimal.nextColumns q L i =
  (if carry q L = 0 then columnSum (output q) L i
  else columnSum (extended q L) (L + 1) i) := rfl

end FoldedDecimal

namespace P196.Research.Actual196OuterTenTemporalEntry

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false

example : ∀ (t i : Nat),
  Nat := @P196.Research.Actual196OuterTenTemporalEntry.ActualColumns

#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualColumns

example : ∀ (t : Nat),
  Nat := @P196.Research.Actual196OuterTenTemporalEntry.ActualWidth

#print axioms P196.Research.Actual196OuterTenTemporalEntry.ActualWidth

example : Nat → Nat := @P196.Research.Actual196OuterTenTemporalEntry.SeedDigits

#print axioms P196.Research.Actual196OuterTenTemporalEntry.SeedDigits

example (t i : Nat) : P196.Research.Actual196OuterTenTemporalEntry.ActualColumns t i =
  ((iterPairs (columnSum SeedDigits 3) 3 t).2 i) := rfl

example (t : Nat) : P196.Research.Actual196OuterTenTemporalEntry.ActualWidth t =
  ((iterPairs (columnSum SeedDigits 3) 3 t).1) := rfl

example  : P196.Research.Actual196OuterTenTemporalEntry.SeedDigits  =
  (fun i => ([6,9,1] : List Nat).getD i 0) := rfl

end P196.Research.Actual196OuterTenTemporalEntry

namespace OverflowCarryNormalization

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat) (L : Nat),
  Nat → Nat × (Nat → Nat) := @OverflowCarryNormalization.iterPairs

#print axioms OverflowCarryNormalization.iterPairs

example : ∀ (n : Nat) (d q : Nat → Nat) (L k : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i),
  ∃ e, Canonical (orbit n k) e (iterPairs q L k).1 ∧
      (∀ i, i < (iterPairs q L k).1 →
        columnSum e (iterPairs q L k).1 i = (iterPairs q L k).2 i) := @OverflowCarryNormalization.iterPairs_representation

#print axioms OverflowCarryNormalization.iterPairs_representation


end OverflowCarryNormalization

namespace Direct196Nongrowth.ActualFourteenSixteenC14Ports

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ActualFourteenSevenSixteenAncestry
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive

set_option autoImplicit false
set_option Elab.async false

example : ∀ (s K J : Nat) (v w u : Nat → Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows

example : ∀ (K J : Nat) (A W C : Nat → Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14FourthFifthAt

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14FourthFifthAt

example : ∀ (K J : Nat) (A W C : Nat → Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14FourthModes

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14FourthModes

example (K J : Nat) (A W C : Nat → Nat) : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14FourthModes K J A W C =
  ((A 3=8 ∧ W 3=4 ∧ carry W (K-4)=0 ∧
      C 3=9 ∧ carry C 4=1 ∧ carry C (J-3)=0 ∧
      carry C (J-4)=0 ∧ extended C J (J-4)=9) ∨
    (A 3=17 ∧ W 3=8 ∧ carry W (K-4)=1 ∧
      C 3=3 ∧ carry C 4=0 ∧ carry C (J-3)=0 ∧
      extended C J (J-4)=3+carry C (J-4)) ∨
    (A 3=17 ∧ W 3=8 ∧ carry W (K-4)=1 ∧
      C 3=12 ∧ carry C 4=1 ∧ carry C (J-3)=1 ∧
      extended C J (J-4)=2+carry C (J-4)) ∨
    (A 3=18 ∧ W 3=9 ∧ carry W (K-4)=0 ∧
      C 3=4 ∧ carry C 4=0 ∧ carry C (J-3)=0 ∧
      extended C J (J-4)=4+carry C (J-4)) ∨
    (A 3=18 ∧ W 3=9 ∧ carry W (K-4)=0 ∧
      C 3=13 ∧ carry C 4=1 ∧ carry C (J-3)=1 ∧
      extended C J (J-4)=3+carry C (J-4))) := rfl

end Direct196Nongrowth.ActualFourteenSixteenC14Ports

namespace Direct196Nongrowth.ActualFourteenSixteenC14OlderSixth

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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14OlderSixth.EighteenSixthAt

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14OlderSixth.EighteenSixthAt

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.ActualFourteenSixteenC14OlderSixth.OlderSixthAt

#print axioms Direct196Nongrowth.ActualFourteenSixteenC14OlderSixth.OlderSixthAt

example (u : Nat) : Direct196Nongrowth.ActualFourteenSixteenC14OlderSixth.EighteenSixthAt u =
  (let H := ActualColumns (u-7)
  let B := ActualColumns (u-9)
  let C := ActualColumns (u-10)
  let D := ActualColumns (u-11)
  let E := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let G := ActualColumns (u-14)
  let P := ActualColumns (u-15)
  let Z := ActualWidth (u-9)
  let J := ActualWidth (u-14)
  let N := ActualWidth (u-15)
  let lambda := carry P (N-3)
  let rho := carry P (N-4)
  let theta := carry P (N-5)
  let zeta := carry G (J-5)
  (6≤N ∧ N+1=J ∧ J+1=Z ∧
    ActualWidth (u-11)=Z ∧ ActualWidth (u-12)=Z ∧ ActualWidth (u-13)=Z) ∧
  (Admissible Z C ∧ Admissible Z D ∧ Admissible Z E ∧ Admissible Z F ∧
    Admissible J G ∧ Admissible N P ∧
    carry C Z=0 ∧ carry D Z=0 ∧ carry E Z=0 ∧ carry F Z=0 ∧
    carry G J=1 ∧ carry P N=1 ∧
    (∀ j, nextColumns D Z j=C j) ∧ (∀ j, nextColumns E Z j=D j) ∧
    (∀ j, nextColumns F Z j=E j) ∧ (∀ j, nextColumns G J j=F j) ∧
    (∀ j, nextColumns P N j=G j)) ∧
  (H 5=18 ∧ B 5=18 ∧ C 5=18 ∧
    D 4=17 ∧ carry D 5=1 ∧ carry D (Z-5)=0 ∧
    D 5=8 ∧ carry D 6=0 ∧ carry D (Z-6)=1) ∧
  (E 4=18 ∧ carry E 5=1 ∧ carry E (Z-5)=1 ∧
    E 5=13 ∧ carry E 6=1 ∧ carry E (Z-6)=1) ∧
  (F 4=9 ∧ carry F 5=0 ∧ carry F (Z-5)=0 ∧
    F 5=6 ∧ carry F 6=0 ∧ carry F (Z-6)=1) ∧
  (G 4=5 ∧ carry G 5=0 ∧ carry G (J-4)=0 ∧
    G 5=1+9*zeta ∧ carry G 6=zeta ∧
    extended G J (J-5)=5+zeta) ∧
  (P 0=9 ∧ P 1=9 ∧ P 2=10 ∧ P 3=3+9*lambda ∧
    carry P 4=lambda ∧ P 4=2+9*rho ∧ carry P 5=rho ∧
    extended P N (N-5)+rho=2+theta ∧
    G 5=(P 5+rho)%10+extended P N (N-5)) ∧
  (lambda≤1 ∧ rho≤1 ∧ theta≤1 ∧ zeta≤1 ∧
    (zeta=0 → rho=1 ∧ theta=0 ∧ P 5=9 ∧ carry P 6=1 ∧
      carry P (N-6)=0) ∧
    (zeta=1 → P 5=8+9*theta ∧ carry P 6=theta))) := rfl

example (u : Nat) : Direct196Nongrowth.ActualFourteenSixteenC14OlderSixth.OlderSixthAt u =
  (let H := ActualColumns (u-7)
  let Qold := ActualColumns (u-6)
  let Pold := ActualColumns (u-5)
  let V := ActualWidth (u-7)
  let Jold := ActualWidth (u-5)
  let delta := carry H (V-4)
  let kappa := carry H (V-6)
  let eta := carry Qold (Jold-5)
  let nu := carry Qold (Jold-6)
  1≤H 5 ∧ H 5≤18 ∧ carry H (V-5)=delta ∧
  extended H V (V-5)+9*delta=9 ∧
  delta=(H 5+kappa)/10 ∧ carry H 6=(H 5+1)/10 ∧
  Qold 5+9*delta=(H 5+1)%10+9 ∧
  eta=(Qold 5+nu)/10 ∧ carry Qold 6=Qold 5/10 ∧
  Pold 5=Qold 5%10+(Qold 5+nu)%10 ∧
  Pold 4=10+2*delta+eta ∧ Pold 4≤13 ∧
  (delta=1 →
    ((H 5≤17 ∧ eta=0 ∧ Qold 5≤8 ∧ Pold 4=12) ∨
     (H 5=18 ∧ Qold 5=9 ∧ eta=nu ∧
       Pold 5+9*eta=18 ∧ Pold 4=12+eta))) ∧
  (delta=0 → eta=0 → H 5=9 ∧ kappa=0 ∧
    Qold 5=9 ∧ nu=0 ∧ Pold 5=18) ∧
  (H 5=18 → EighteenSixthAt u) ∧
  (delta=1 → eta=1 →
    H 5=18 ∧ Qold 5=9 ∧ nu=1 ∧ Pold 4=13 ∧ Pold 5=9)) := rfl

end Direct196Nongrowth.ActualFourteenSixteenC14OlderSixth

namespace Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen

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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.FourteenEightZeroFourFourteenAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.FourteenEightZeroFourFourteenAt

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.EightZeroFourFourteenPortsAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.EightZeroFourFourteenPortsAt

example : ∀ (r : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.TwoSevenSevenFourteenAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.TwoSevenSevenFourteenAt

example : ∀ (s : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.ElevenFiveFourteenPortsAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.ElevenFiveFourteenPortsAt

example : ∀ (r : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.GrowingFourteenFourthAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.GrowingFourteenFourthAt

example : ∀ (s : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.ActualFourteenSevenSixteenAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.ActualFourteenSevenSixteenAt

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.FourteenEightZeroFourFourteenAt u =
  (FourteenEightZeroFourFiveAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    EightZeroFourFourteenPortsAt u)) := rfl

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.EightZeroFourFourteenPortsAt u =
  (EightZeroFourFivePortsAt u ∧
  (ActualColumns (u-16) 1=14 → TwoSevenSevenFourteenAt (u-17))) := rfl

example (r : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.TwoSevenSevenFourteenAt r =
  (TwoSevenSevenFiveAt r ∧ ElevenFiveFourteenPortsAt (r-1) ∧
  GrowingFourteenFourthAt r ∧ ActualFourteenSevenSixteenAt (r-3)) := rfl

example (s : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.ElevenFiveFourteenPortsAt s =
  (let S := ActualColumns s
  let T := ActualColumns (s-1)
  let A := ActualColumns (s-2)
  let N := ActualWidth s
  let K := ActualWidth (s-2)
  let beta := carry S (N-2)
  let epsilon := carry A (K-1)
  let delta := carry A (K-2)
  let zeta := carry A (K-3)
  let kappa := carry A (K-4)
  let xi := carry T (N-4)
  5≤N ∧ ActualWidth (s-1)=N ∧ 4≤K ∧ K+1=N ∧
  Admissible N T ∧ carry T N=0 ∧ (∀ j, nextColumns T N j=S j) ∧
  T 0=5 ∧ carry T 1=0 ∧ carry T (N-1)=1 ∧
  T 1=12 ∧ carry T 2=1 ∧ carry T (N-2)=1 ∧
  T 2=10+5*beta ∧ carry T 3=1 ∧ carry T (N-3)+beta=1 ∧
  Admissible K A ∧ carry A K=1 ∧ (∀ j, nextColumns A K j=T j) ∧
  A 0=14 ∧ carry A 1=1 ∧
  epsilon≤1 ∧ delta≤1 ∧ zeta≤1 ∧ kappa≤1 ∧ xi≤1 ∧
  A 1=7+9*epsilon ∧ carry A 2=epsilon ∧
  extended A K (K-1)=4+epsilon ∧
  extended A K (K-2)+epsilon=7+delta ∧
  A 2=3+5*beta+9*delta ∧ carry A 3=delta ∧
  extended A K (K-3)+delta=3+5*beta+zeta ∧
  S 3=(T 3+1)%10+(T 3+xi)%10 ∧
  carry T 4=(T 3+1)/10 ∧ carry T (N-3)=(T 3+xi)/10 ∧
  T 3=(A 3+delta)%10+extended A K (K-3) ∧
  carry A 4=(A 3+delta)/10 ∧ zeta=(A 3+kappa)/10 ∧
  extended A K (K-4)=(A 3+kappa)%10) := rfl

example (r : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.GrowingFourteenFourthAt r =
  (let R := ActualColumns r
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
  eta=beta ∧ carry T 4+beta=1 ∧
  S 3+19=2*T 3+xi+20*beta ∧
  (beta=0 → 11≤T 3 ∧ T 3≤13) ∧
  (beta=1 → delta=1 ∧ zeta=0 ∧ kappa=0 ∧
    A 2=17 ∧ A 3=9 ∧ carry A 4=1 ∧ T 3=7 ∧
    S 3=15+xi ∧ R 3=8+xi)) := rfl

example (s : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen.ActualFourteenSevenSixteenAt s =
  (let K := ActualWidth s
  ∃ v : Nat → Nat,
    Canonical (orbit 196 s) v K ∧
    (∀ j, j<K → columnSum v K j=ActualColumns s j) ∧
    (ActualColumns s 1=7 →
      (∃ w u : Nat → Nat,
      Canonical (orbit 196 (s-1)) w K ∧
      SameIncomingDigits w v K K ∧
      carry (columnSum w K) K=0 ∧
      columnSum w K 0=7 ∧ columnSum w K 1=3 ∧
      Canonical (orbit 196 (s-2)) u K ∧
      SameIncomingDigits u w K K ∧ SevenImageModes K K u w ∧
      carry (columnSum u K) K=0 ∧
      columnSum u K 0=3 ∧ columnSum u K 1=11)) ∧
    (ActualColumns s 1=16 →
      (∃ (w u : Nat → Nat) (J : Nat),
      Canonical (orbit 196 (s-1)) w K ∧
      SameIncomingDigits w v K K ∧
      carry (columnSum w K) K=0 ∧
      columnSum w K 0=7 ∧ columnSum w K 1=8 ∧
      Canonical (orbit 196 (s-2)) u J ∧
      SameIncomingDigits u w J K ∧ SevenImageModes J K u w ∧
      J+1=K ∧ carry (columnSum u J) J=1 ∧
      columnSum u J 0=16 ∧ columnSum u J 1=10))) := rfl

end Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen

namespace Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive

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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive.FourteenEightZeroFourFiveAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive.FourteenEightZeroFourFiveAt

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive.EightZeroFourFivePortsAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive.EightZeroFourFivePortsAt

example : ∀ (r : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive.TwoSevenSevenFiveAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive.TwoSevenSevenFiveAt

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive.FourteenEightZeroFourFiveAt u =
  (FourteenEightZeroFourHistoryAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    EightZeroFourFivePortsAt u)) := rfl

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive.EightZeroFourFivePortsAt u =
  (EightZeroFourHistoryPortsAt u ∧
  (ActualColumns (u-16) 1=14 → TwoSevenSevenFiveAt (u-17))) := rfl

example (r : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive.TwoSevenSevenFiveAt r =
  (TwoSevenSevenGrowingAt r ∧
  carry (ActualColumns (r-1)) (ActualWidth (r-1)-1)=0 ∧
  ActualColumns (r-1) 1=5) := rfl

end Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive

namespace Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory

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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory.FourteenEightZeroFourHistoryAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory.FourteenEightZeroFourHistoryAt

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory.EightZeroFourHistoryPortsAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory.EightZeroFourHistoryPortsAt

example : ∀ (r : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory.TwoSevenSevenGrowingAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory.TwoSevenSevenGrowingAt

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory.FourteenEightZeroFourHistoryAt u =
  (FourteenEightZeroFlatFourAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    EightZeroFourHistoryPortsAt u)) := rfl

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory.EightZeroFourHistoryPortsAt u =
  (let F := ActualColumns (u-13)
  let P := ActualColumns (u-15)
  let Q := ActualColumns (u-16)
  let R := ActualColumns (u-17)
  let N := ActualWidth (u-15)
  let K := ActualWidth (u-17)
  let lambda := carry P (N-3)
  Admissible K R ∧ (∀ j, nextColumns R K j=Q j) ∧
  ((Q 1=9 ∧ (lambda=0 → Q 3≤3) ∧
      (lambda=1 → 5≤Q 3 ∧ Q 3≤8)) ∨
   (Q 1=14 ∧ (lambda=0 → 10≤Q 3 ∧ Q 3≤13) ∧
      (lambda=1 → 15≤Q 3 ∧ Q 3≤18))) ∧
  ((carry R K=0 ∧ K=N ∧ R 0=2 ∧ carry R 1=0 ∧
      carry R (K-1)=0 ∧
      ((Q 1=9 ∧ R 1=4 ∧ R 2=17 ∧ carry R 2=0 ∧ carry R 3=1 ∧
          carry R (K-2)=1 ∧ carry R (K-3)=1 ∧
          9≤R 3 ∧ R 3≤13 ∧ carry R 4=1 ∧
          Q 3+19=2*R 3+carry R (K-4) ∧
          4*R 3+2*carry R (K-4)+carry Q (N-4)=F 3+36+9*lambda) ∨
       (Q 1=14 ∧ R 1=7 ∧ R 2=7 ∧ carry R 2=0 ∧ carry R 3=0 ∧
          carry R (K-2)=0 ∧ carry R (K-3)=0 ∧
          5≤R 3 ∧ R 3≤9 ∧ carry R 4=0 ∧
          Q 3=2*R 3+carry R (K-4) ∧
          4*R 3+2*carry R (K-4)+carry Q (N-4)=F 3+18+9*lambda ∧
          (lambda=0 → R 3≤6) ∧ (lambda=1 → 7≤R 3) ∧
          TwoSevenSevenGrowingAt (u-17)))) ∨
   (carry R K=1 ∧ K+1=N ∧ 4≤K ∧ Q 1=9 ∧
      R 0=13 ∧ R 1=5 ∧ R 2=9 ∧ carry R 1=1 ∧
      carry R 2=0 ∧ carry R 3=0 ∧ carry R 4=1 ∧
      carry R (K-1)=0 ∧ carry R (K-2)=1 ∧ carry R (K-3)=1 ∧
      extended R K (K-1)=3 ∧ extended R K (K-2)=6 ∧
      extended R K (K-3)=0 ∧ R 3=Q 3+10 ∧
      extended R K (K-4)=Q 3+carry R (K-4) ∧
      2*R 3+carry Q (N-4)=F 3+18+9*lambda))) := rfl

example (r : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory.TwoSevenSevenGrowingAt r =
  (let R := ActualColumns r
  let S := ActualColumns (r-1)
  let N := ActualWidth r
  let M := ActualWidth (r-1)
  let alpha := carry S (M-1)
  let beta := carry S (M-2)
  let eta := carry S (M-3)
  6≤N ∧ 5≤M ∧ M+1=N ∧ Admissible M S ∧ carry S M=1 ∧
  (∀ j, nextColumns S M j=R j) ∧ S 0=11 ∧ carry S 1=1 ∧
  alpha≤1 ∧ beta≤1 ∧ eta≤1 ∧
  S 1=5+9*alpha ∧ carry S 2=alpha ∧ carry S 3=beta ∧
  carry S 4=eta ∧ extended S M (M-1)=1+alpha ∧
  extended S M (M-2)+alpha=5+beta ∧
  eta=(S 3+carry S (M-4))/10 ∧
  extended S M (M-4)=(S 3+carry S (M-4))%10 ∧
  ((beta=0 ∧ S 2=2 ∧ extended S M (M-3)=2+eta ∧
      S 3+2=R 3+9*eta) ∨
   (alpha=0 ∧ beta=1 ∧ S 2=11 ∧ extended S M (M-3)=1+eta ∧
      S 3+2=R 3+9*eta) ∨
   (alpha=1 ∧ beta=1 ∧ S 2=11 ∧ extended S M (M-3)=1+eta ∧
      S 3+2=R 3+9*eta))) := rfl

end Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory

namespace Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour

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

set_option autoImplicit false
set_option Elab.async false

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour.FourteenEightZeroFlatFourAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour.FourteenEightZeroFlatFourAt

example : ∀ (u : Nat),
  Prop := @Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour.EightZeroFlatFourPortsAt

#print axioms Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour.EightZeroFlatFourPortsAt

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour.FourteenEightZeroFlatFourAt u =
  (FourteenEightZeroNineAt u ∧
  (ActualColumns (u-2) 1=1 → GrowingFifteenPreviousAt u →
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0 →
    EightZeroFlatFourPortsAt u)) := rfl

example (u : Nat) : Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour.EightZeroFlatFourPortsAt u =
  (let F := ActualColumns (u-13)
  let P := ActualColumns (u-15)
  let Q := ActualColumns (u-16)
  let N := ActualWidth (u-15)
  let lambda := carry P (N-3)
  5≤N ∧ ActualWidth (u-16)=N ∧ Admissible N Q ∧ carry Q N=0 ∧
  (∀ j, nextColumns Q N j=P j) ∧
  Q 0=4 ∧ carry Q 1=0 ∧ carry Q (N-1)=1 ∧
  carry Q (N-2)=1 ∧ carry Q 3=1 ∧
  (P 3=(Q 3+1)%10+(Q 3+carry Q (N-4))%10 ∧
    carry Q 4=(Q 3+1)/10 ∧
    carry Q (N-3)=(Q 3+carry Q (N-4))/10) ∧
  ((Q 1=9 ∧ carry Q 2=0 ∧ Q 2=15 ∧ carry Q (N-3)=0 ∧
      Q 3≤8 ∧ carry Q 4=0 ∧
      2*Q 3+2+carry Q (N-4)=F 3+9*lambda) ∨
   (Q 1=14 ∧ carry Q 2=1 ∧ Q 2=14 ∧ carry Q (N-3)=1 ∧
      10≤Q 3 ∧ carry Q 4=1 ∧
      2*Q 3+carry Q (N-4)=F 3+18+9*lambda))) := rfl

end Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour

namespace Lychrel196



set_option autoImplicit false
set_option Elab.async false

example : ∀ (n : Nat),
  Nat → Nat := @Lychrel196.orbit

#print axioms Lychrel196.orbit


end Lychrel196

namespace NormalizationBridge

open DecimalDigits FoldedDecimal OverflowNormalizationCertificate

set_option autoImplicit false
set_option Elab.async false

example : ∀ (n : Nat) (d : Nat → Nat) (L : Nat)
    (hc : Canonical n d L),
  Admissible L (columnSum d L) := @NormalizationBridge.canonical_admissible

#print axioms NormalizationBridge.canonical_admissible


end NormalizationBridge

namespace SevenColumnKernel.PalindromeBridge

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false

example : ∀ {n : Nat} {d e : Nat → Nat} {L W : Nat}
    (hd : Canonical n d L) (he : Canonical n e W),
  L = W ∧ ∀ i, i < L → d i = e i := @SevenColumnKernel.PalindromeBridge.canonical_unique

#print axioms SevenColumnKernel.PalindromeBridge.canonical_unique


end SevenColumnKernel.PalindromeBridge

namespace DecimalDigits

open Lychrel196

set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) : carry q 0 = 0 := rfl
example (q : Nat → Nat) (i : Nat) : carry q (i+1) = (q i + carry q i)/10 := rfl
end DecimalDigits
namespace Lychrel196



set_option autoImplicit false
set_option Elab.async false

example (n : Nat) : orbit n 0 = n := rfl
example (n i : Nat) : orbit n (i+1) = step (orbit n i) := rfl
end Lychrel196

namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded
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
set_option autoImplicit false
set_option Elab.async false
example (a lo hi loNext hiNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.FlatCell a lo hi loNext hiNext out) :
    a ≤ 18 := record.aBound

example (a lo hi loNext hiNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.FlatCell a lo hi loNext hiNext out) :
    lo ≤ 1 := record.loBound

example (a lo hi loNext hiNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.FlatCell a lo hi loNext hiNext out) :
    hi ≤ 1 := record.hiBound

example (a lo hi loNext hiNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.FlatCell a lo hi loNext hiNext out) :
    loNext ≤ 1 := record.loNextBound

example (a lo hi loNext hiNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.FlatCell a lo hi loNext hiNext out) :
    hiNext ≤ 1 := record.hiNextBound

example (a lo hi loNext hiNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.FlatCell a lo hi loNext hiNext out) :
    loNext = (a+lo)/10 := record.ordinary

example (a lo hi loNext hiNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.FlatCell a lo hi loNext hiNext out) :
    hi = (a+hiNext)/10 := record.reflected

example (a lo hi loNext hiNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.FlatCell a lo hi loNext hiNext out) :
    out = (a+lo)%10+(a+hiNext)%10 := record.emitted

example (a lo hi loNext hiNext out : Nat)
    (aBound : a ≤ 18)
    (loBound : lo ≤ 1)
    (hiBound : hi ≤ 1)
    (loNextBound : loNext ≤ 1)
    (hiNextBound : hiNext ≤ 1)
    (ordinary : loNext = (a+lo)/10)
    (reflected : hi = (a+hiNext)/10)
    (emitted : out = (a+lo)%10+(a+hiNext)%10) :
    Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.FlatCell a lo hi loNext hiNext out := ⟨aBound,loBound,hiBound,loNextBound,hiNextBound,ordinary,reflected,emitted⟩
end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded

namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded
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
set_option autoImplicit false
set_option Elab.async false
example (a lo hi delay loNext hiNext delayNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.GrowCell a lo hi delay loNext hiNext delayNext out) :
    a ≤ 18 := record.aBound

example (a lo hi delay loNext hiNext delayNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.GrowCell a lo hi delay loNext hiNext delayNext out) :
    lo ≤ 1 := record.loBound

example (a lo hi delay loNext hiNext delayNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.GrowCell a lo hi delay loNext hiNext delayNext out) :
    hi ≤ 1 := record.hiBound

example (a lo hi delay loNext hiNext delayNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.GrowCell a lo hi delay loNext hiNext delayNext out) :
    loNext ≤ 1 := record.loNextBound

example (a lo hi delay loNext hiNext delayNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.GrowCell a lo hi delay loNext hiNext delayNext out) :
    hiNext ≤ 1 := record.hiNextBound

example (a lo hi delay loNext hiNext delayNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.GrowCell a lo hi delay loNext hiNext delayNext out) :
    loNext = (a+lo)/10 := record.ordinary

example (a lo hi delay loNext hiNext delayNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.GrowCell a lo hi delay loNext hiNext delayNext out) :
    hi = (a+hiNext)/10 := record.reflected

example (a lo hi delay loNext hiNext delayNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.GrowCell a lo hi delay loNext hiNext delayNext out) :
    delayNext = (a+hiNext)%10 := record.delayed

example (a lo hi delay loNext hiNext delayNext out : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.GrowCell a lo hi delay loNext hiNext delayNext out) :
    out = (a+lo)%10+delay := record.emitted

example (a lo hi delay loNext hiNext delayNext out : Nat)
    (aBound : a ≤ 18)
    (loBound : lo ≤ 1)
    (hiBound : hi ≤ 1)
    (loNextBound : loNext ≤ 1)
    (hiNextBound : hiNext ≤ 1)
    (ordinary : loNext = (a+lo)/10)
    (reflected : hi = (a+hiNext)/10)
    (delayed : delayNext = (a+hiNext)%10)
    (emitted : out = (a+lo)%10+delay) :
    Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded.GrowCell a lo hi delay loNext hiNext delayNext out := ⟨aBound,loBound,hiBound,loNextBound,hiNextBound,ordinary,reflected,delayed,emitted⟩
end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded

namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne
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
set_option autoImplicit false
set_option Elab.async false
example (K J : Nat) (A W C : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne.C14SeventeenOneZeroAt K J A W C) :
    A 3=17 ∧ A 4=1 ∧ A 5=0 := record.targetFifthSixth

example (K J : Nat) (A W C : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne.C14SeventeenOneZeroAt K J A W C) :
    W 4=10 ∧ carry W 5=1 ∧ carry W (K-5)=1 := record.middleFifth

example (K J : Nat) (A W C : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne.C14SeventeenOneZeroAt K J A W C) :
    W 5=9 ∧ carry W 6=1 ∧ carry W (K-6)=1 := record.middleSixth

example (K J : Nat) (A W C : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne.C14SeventeenOneZeroAt K J A W C) :
    C 4=7+9*carry C (J-4) ∧ carry C 5=carry C (J-4) ∧
    extended C J (J-5)+carry C (J-4)=7+carry C (J-5) := record.sourceFifth

example (K J : Nat) (A W C : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne.C14SeventeenOneZeroAt K J A W C) :
    C 5=2+9*carry C (J-5) ∧ carry C 6=carry C (J-5) ∧
    extended C J (J-6)+carry C (J-5)=2+carry C (J-6) := record.sourceSixth

example (K J : Nat) (A W C : Nat → Nat)
    (targetFifthSixth : A 3=17 ∧ A 4=1 ∧ A 5=0)
    (middleFifth : W 4=10 ∧ carry W 5=1 ∧ carry W (K-5)=1)
    (middleSixth : W 5=9 ∧ carry W 6=1 ∧ carry W (K-6)=1)
    (sourceFifth : C 4=7+9*carry C (J-4) ∧ carry C 5=carry C (J-4) ∧
    extended C J (J-5)+carry C (J-4)=7+carry C (J-5))
    (sourceSixth : C 5=2+9*carry C (J-5) ∧ carry C 6=carry C (J-5) ∧
    extended C J (J-6)+carry C (J-5)=2+carry C (J-6)) :
    Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne.C14SeventeenOneZeroAt K J A W C := ⟨targetFifthSixth,middleFifth,middleSixth,sourceFifth,sourceSixth⟩
end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne

namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes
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
set_option autoImplicit false
set_option Elab.async false
example (u : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes.OlderSeventeenBoundsAt u) :
    ActualColumns (u-7) 5≤17 := record.hFifth

example (u : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes.OlderSeventeenBoundsAt u) :
    Admissible (ActualWidth (u-5)) (ActualColumns (u-6)) := record.qAdmissible

example (u : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes.OlderSeventeenBoundsAt u) :
    carry (ActualColumns (u-7)) (ActualWidth (u-7)-4)=1 →
      carry (ActualColumns (u-6)) (ActualWidth (u-5)-5)=0 := record.highCut

example (u : Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes.OlderSeventeenBoundsAt u) :
    ActualColumns (u-5) 4≤12 := record.pFifth

example (u : Nat)
    (hFifth : ActualColumns (u-7) 5≤17)
    (qAdmissible : Admissible (ActualWidth (u-5)) (ActualColumns (u-6)))
    (highCut : carry (ActualColumns (u-7)) (ActualWidth (u-7)-4)=1 →
      carry (ActualColumns (u-6)) (ActualWidth (u-5)-5)=0)
    (pFifth : ActualColumns (u-5) 4≤12) :
    Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes.OlderSeventeenBoundsAt u := ⟨hFifth,qAdmissible,highCut,pFifth⟩
end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes

namespace Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Lychrel196 DecimalDigits FoldedDecimal
open SevenColumnKernel.PalindromeBridge
set_option autoImplicit false
set_option Elab.async false
example (w z : Nat → Nat) (K R : Nat) (record : Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits w z K R) :
    nextWidth (columnSum w K) K = R := record.width

example (w z : Nat → Nat) (K R : Nat) (record : Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits w z K R) :
    ∀ i, i < R →
    nextColumns (columnSum w K) K i = columnSum z R i := record.columns

example (w z : Nat → Nat) (K R : Nat) (record : Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits w z K R) :
    ∀ i, i ≤ K → carry (columnSum w K) i ≤ 1 := record.carry_bounds

example (w z : Nat → Nat) (K R : Nat) (record : Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits w z K R) :
    (carry (columnSum w K) K = 0 ∧ R = K ∧
      ∀ i, i < K → output (columnSum w K) i = z i) ∨
    (carry (columnSum w K) K = 1 ∧ R = K + 1 ∧
      ∀ i, i < K + 1 → extended (columnSum w K) K i = z i) := record.digits

example (w z : Nat → Nat) (K R : Nat)
    (width : nextWidth (columnSum w K) K = R)
    (columns : ∀ i, i < R →
    nextColumns (columnSum w K) K i = columnSum z R i)
    (carry_bounds : ∀ i, i ≤ K → carry (columnSum w K) i ≤ 1)
    (digits : (carry (columnSum w K) K = 0 ∧ R = K ∧
      ∀ i, i < K → output (columnSum w K) i = z i) ∨
    (carry (columnSum w K) K = 1 ∧ R = K + 1 ∧
      ∀ i, i < K + 1 → extended (columnSum w K) K i = z i)) :
    Direct196Nongrowth.KFourUnitFourPreviousImageCore.SameIncomingDigits w z K R := ⟨width,columns,carry_bounds,digits⟩
end Direct196Nongrowth.KFourUnitFourPreviousImageCore

namespace Direct196Nongrowth.ActualFourteenSixteenC14Ports
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ActualFourteenSevenSixteenAncestry
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
set_option autoImplicit false
set_option Elab.async false
example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    Canonical (orbit 196 s) v K := record.aCanonical

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    Canonical (orbit 196 (s-1)) w K := record.wCanonical

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    Canonical (orbit 196 (s-2)) u J := record.cCanonical

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    SameIncomingDigits w v K K := record.wMap

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    SameIncomingDigits u w J K := record.cMap

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    SevenImageModes J K u w := record.cImage

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    J+1=K := record.width

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    4≤J := record.room

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    carry (columnSum w K) K=0 := record.wFlat

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    carry (columnSum u J) J=1 := record.cGrow

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    columnSum w K 0=7 := record.wHead

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    columnSum w K 1=8 := record.wSecond

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    columnSum u J 0=16 := record.cHead

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    columnSum u J 1=10 := record.cSecond

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    columnSum v K 2=12 := record.aThird

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    columnSum w K 2=6 := record.wThird

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    columnSum u J 2=14 := record.cThird

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    carry (columnSum w K) 3=0 := record.wOrdThree

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    carry (columnSum w K) (K-2)=0 := record.wRefTwo

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    carry (columnSum w K) (K-3)=0 := record.wRefThree

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    carry (columnSum u J) 1=1 := record.cOrdOne

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    carry (columnSum u J) 2=1 := record.cOrdTwo

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    carry (columnSum u J) 3=1 := record.cOrdThree

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    carry (columnSum u J) (J-1)=1 := record.cRefOne

example (s K J : Nat) (v w u : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u) :
    carry (columnSum u J) (J-2)=1 := record.cRefTwo

example (s K J : Nat) (v w u : Nat → Nat)
    (aCanonical : Canonical (orbit 196 s) v K)
    (wCanonical : Canonical (orbit 196 (s-1)) w K)
    (cCanonical : Canonical (orbit 196 (s-2)) u J)
    (wMap : SameIncomingDigits w v K K)
    (cMap : SameIncomingDigits u w J K)
    (cImage : SevenImageModes J K u w)
    (width : J+1=K)
    (room : 4≤J)
    (wFlat : carry (columnSum w K) K=0)
    (cGrow : carry (columnSum u J) J=1)
    (wHead : columnSum w K 0=7)
    (wSecond : columnSum w K 1=8)
    (cHead : columnSum u J 0=16)
    (cSecond : columnSum u J 1=10)
    (aThird : columnSum v K 2=12)
    (wThird : columnSum w K 2=6)
    (cThird : columnSum u J 2=14)
    (wOrdThree : carry (columnSum w K) 3=0)
    (wRefTwo : carry (columnSum w K) (K-2)=0)
    (wRefThree : carry (columnSum w K) (K-3)=0)
    (cOrdOne : carry (columnSum u J) 1=1)
    (cOrdTwo : carry (columnSum u J) 2=1)
    (cOrdThree : carry (columnSum u J) 3=1)
    (cRefOne : carry (columnSum u J) (J-1)=1)
    (cRefTwo : carry (columnSum u J) (J-2)=1) :
    Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14SuppliedRows s K J v w u := ⟨aCanonical,wCanonical,cCanonical,wMap,cMap,cImage,width,room,wFlat,cGrow,wHead,wSecond,cHead,cSecond,aThird,wThird,cThird,wOrdThree,wRefTwo,wRefThree,cOrdOne,cOrdTwo,cOrdThree,cRefOne,cRefTwo⟩
end Direct196Nongrowth.ActualFourteenSixteenC14Ports

namespace Direct196Nongrowth.ActualFourteenSixteenC14Ports
open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.KFourUnitFourPreviousImageCore
open Direct196Nongrowth.ActualFourteenSevenSixteenAncestry
open Direct196Nongrowth.ThreeEntryElevenCountZeroSevenHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
set_option autoImplicit false
set_option Elab.async false
example (K J : Nat) (A W C : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14FourthFifthAt K J A W C) :
    7≤J := record.sourceRoom

example (K J : Nat) (A W C : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14FourthFifthAt K J A W C) :
    carry W 4=0 := record.middleOrdFour

example (K J : Nat) (A W C : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14FourthFifthAt K J A W C) :
    C14FourthModes K J A W C := record.fourthModes

example (K J : Nat) (A W C : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14FourthFifthAt K J A W C) :
    carry C 5=(C 4+carry C 4)/10 ∧
    carry C (J-4)=(C 4+carry C (J-5))/10 ∧
    extended C J (J-5)=(C 4+carry C (J-5))%10 ∧
    W 4=(C 4+carry C 4)%10+extended C J (J-4) := record.sourceFifth

example (K J : Nat) (A W C : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14FourthFifthAt K J A W C) :
    carry W 5=W 4/10 ∧
    carry W (K-4)=(W 4+carry W (K-5))/10 ∧
    A 4=W 4%10+(W 4+carry W (K-5))%10 := record.middleFifth

example (K J : Nat) (A W C : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14FourthFifthAt K J A W C) :
    carry A (K-4)=(A 4+carry A (K-5))/10 := record.targetFifthReflected

example (K J : Nat) (A W C : Nat → Nat) (record : Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14FourthFifthAt K J A W C) :
    A 3=8 →
    8≤J ∧ C 4=9 ∧ carry C 5=1 ∧ carry C (J-5)=0 ∧
    W 4=9 ∧ carry W 5=0 ∧ carry W (K-5)=0 ∧
    A 4=18 ∧ carry A (K-4)=1 := record.eightFifth

example (K J : Nat) (A W C : Nat → Nat)
    (sourceRoom : 7≤J)
    (middleOrdFour : carry W 4=0)
    (fourthModes : C14FourthModes K J A W C)
    (sourceFifth : carry C 5=(C 4+carry C 4)/10 ∧
    carry C (J-4)=(C 4+carry C (J-5))/10 ∧
    extended C J (J-5)=(C 4+carry C (J-5))%10 ∧
    W 4=(C 4+carry C 4)%10+extended C J (J-4))
    (middleFifth : carry W 5=W 4/10 ∧
    carry W (K-4)=(W 4+carry W (K-5))/10 ∧
    A 4=W 4%10+(W 4+carry W (K-5))%10)
    (targetFifthReflected : carry A (K-4)=(A 4+carry A (K-5))/10)
    (eightFifth : A 3=8 →
    8≤J ∧ C 4=9 ∧ carry C 5=1 ∧ carry C (J-5)=0 ∧
    W 4=9 ∧ carry W 5=0 ∧ carry W (K-5)=0 ∧
    A 4=18 ∧ carry A (K-4)=1) :
    Direct196Nongrowth.ActualFourteenSixteenC14Ports.C14FourthFifthAt K J A W C := ⟨sourceRoom,middleOrdFour,fourthModes,sourceFifth,middleFifth,targetFifthReflected,eightFifth⟩
end Direct196Nongrowth.ActualFourteenSixteenC14Ports
