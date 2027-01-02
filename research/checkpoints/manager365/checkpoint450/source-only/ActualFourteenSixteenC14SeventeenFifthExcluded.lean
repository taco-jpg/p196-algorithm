import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes

/- SOURCE_ONLY_UNCOMPILED.
The remaining actual H5=17 forces the SAME Bold/Cold coefficient5=18
and the genuine D8/E13/F6 port chain. Both Gold reflected-cut values
are retained; its next delay is at most2. The actual next flat cells
then contradict E6>=14. Whole guarded fifteen-input parent remains first.
Rejected0edc remains rejected; no original17 transport or native claim. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenFifthExcluded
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

theorem same_actual_older_seventeen_impossible
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fFour : ActualColumns (u-13) 3=4)
    (oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)
    (seventeen : ActualColumns (u-7) 5=17) :
    False := by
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
  change H 5=17 at seventeen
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

  let Qold := ActualColumns (u-6)
  let Pold := ActualColumns (u-5)
  let Jold := ActualWidth (u-5)
  let delta := carry H (V-4)
  let kappa := carry H (V-6)
  let eta := carry Qold (Jold-5)
  let nu := carry Qold (Jold-6)
  have supplied := whole.2
  dsimp only [OlderFourFifthAt] at supplied
  obtain ⟨_oldBeta,_oldGamma,_bFourth,_bOrdFour,_bRefFour,_bDelayFour,
    bFifth,bOrdFive,bRefFive,_aFifth,aOrdFive,aRefFive,
    hFifth,hOrdFive,hCut,qFifth,pFifth,_oldUpper⟩ := supplied
  change Bold 4=9 at bFifth
  change carry Bold 5=0 at bOrdFive
  change carry Bold (Z-5)=1 at bRefFive
  change carry Aold 5=1 at aOrdFive
  change carry Aold (V-5)=0 at aRefFive
  change H 4=9 at hFifth
  change carry H 5=1 at hOrdFive
  change delta≤1 at hCut
  change Qold 4=5+delta at qFifth
  change Pold 4=2*Qold 4+eta at pFifth

  have hHistory := previous
  dsimp only [GrowingFifteenPreviousAt] at hHistory
  obtain ⟨hRoom,_hAd,_hWidth,hGrow,hMap,
    _hHead,_hSecond,_hOrdTwo,_hThird,_hOrdThree,_hFourth,_hOrdFour,
    hFifthCell,_aWidth,aAd,aFlat,aMap,_aHead,_aOrdOne,_aRefOne,
    _aSecond,_aOrdTwo,_aRefTwo,_aThird,_aOrdThree,_aRefThree,
    _aOrdFour,_aFourthModes⟩ := hHistory
  change 7≤V at hRoom
  change carry H V=1 at hGrow
  change (∀ j, nextColumns H V j=Qold j) at hMap
  change Admissible V Aold at aAd
  change carry Aold V=0 at aFlat
  change (∀ j, nextColumns Aold V j=H j) at aMap
  have hRefFourth : delta=(H 4+carry H (V-5))/10 := hFifthCell.2.1

  /- Index5 is inside both original widths: Z>=6 and V>=7.
     The next reflected indices remain the actual Z-6 and V-6. -/
  have aSix := actual_flat_cell Aold V 5 (H 5) aAd
    (by omega) aFlat (aMap 5)
  rcases aSix with ⟨aSixBound,_aLow,_aHigh,_aLowNext,aNext,
    _aOrdinary,aReflected,aEmitted⟩
  have hLower : 1≤H 5 := by omega
  have bDelay := folded_delay_update Bold Z 4 (by omega) bAd.2.2.2.1
  rw [show Z-1-4=Z-5 by omega] at bDelay
  have bDelayFive : extended Bold Z (Z-5)=0 := by omega
  have bSix := actual_grow_cell Bold Z 5 (Aold 5) bAd
    (by omega) bGrow (bMap 5)
  rcases bSix with ⟨bSixBound,_bLow,_bHigh,_bLowNext,bNext,
    _bOrdinary,bReflected,_bDelayed,bEmitted⟩
  have cFive := actual_flat_cell Cold Z 4 (Bold 4) cAd
    (by omega) cFlat (cMap 4)
  rcases cFive with ⟨cFifthBound,_cFiveLow,_cFiveHigh,_cFiveLowNext,cFiveNext,
    cFiveOrdinary,cFiveReflected,cFiveEmitted⟩
  have cFifthModes :
      (Cold 4=9 ∧ carry Cold 5=0 ∧ carry Cold (Z-5)=1) ∨
      (Cold 4=14 ∧ carry Cold 5=1 ∧ carry Cold (Z-5)=1) := by omega
  have cRefFive : carry Cold (Z-5)=1 := by
    rcases cFifthModes with nine | fourteen <;> omega
  have cSix := actual_flat_cell Cold Z 5 (Bold 5) cAd
    (by omega) cFlat (cMap 5)
  rcases cSix with ⟨cSixBound,cLow,_cHigh,_cLowNext,cNext,
    _cOrdinary,cReflectedSix,cEmittedSix⟩
  have dFive := actual_flat_cell Dold Z 4 (Cold 4) dAd
    (by omega) dFlat (dMap 4)
  rcases dFive with ⟨dFifthBound,_dFiveLow,_dFiveHigh,_dFiveLowNext,dFiveNext,
    dFiveOrdinary,dFiveReflected,dFiveEmitted⟩
  have dSix := actual_flat_cell Dold Z 5 (Cold 5) dAd
    (by omega) dFlat (dMap 5)
  rcases dSix with ⟨dSixBound,_dLow,_dHigh,_dLowNext,dNext,
    dOrdinarySix,dReflectedSix,dEmittedSix⟩
  have hUpper : H 5≤18 := hAd.2.2.1 5 (by omega)
  have aEight : Aold 5=8 := by omega
  have bEighteen : Bold 5=18 := by omega
  have cEighteen : Cold 5=18 ∧ carry Cold 5=1 := by omega
  have cFourteen : Cold 4=14 := by
    rcases cFifthModes with nine | fourteen <;> omega
  have dPortsFive : Dold 4=17 ∧ carry Dold 5=1 ∧
      carry Dold (Z-5)=0 := by omega
  /- The actual neutral D alias is retained: 8 with ordinary inlet1
     and reflected inlet0 emits18 when its next reflected cut is1. -/
  have dPortsSix : Dold 5=8 ∧ carry Dold 6=0 ∧
      carry Dold (Z-6)=1 := by omega

  have eFive := actual_flat_cell Eold Z 4 (Dold 4) eAd
    (by omega) eFlat (eMap 4)
  have eSix := actual_flat_cell Eold Z 5 (Dold 5) eAd
    (by omega) eFlat (eMap 5)
  rcases eFive with ⟨_eFiveBound,_eFiveLow,_eFiveHigh,_eFiveLowNext,eFiveNext,
    eFiveOrdinary,eFiveReflected,eFiveEmitted⟩
  rcases eSix with ⟨_eSixBound,_eSixLow,_eSixHigh,_eSixLowNext,eSixNext,
    eSixOrdinary,eSixReflected,eSixEmitted⟩
  have ePortsFive : Eold 4=18 ∧ carry Eold 5=1 ∧
      carry Eold (Z-5)=1 := by omega
  have ePortsSix : Eold 5=13 ∧ carry Eold 6=1 ∧
      carry Eold (Z-6)=1 := by omega
  have fOrdFour : carry F 4=0 := by omega
  have fFive := actual_flat_cell F Z 4 (Eold 4) fAd
    (by omega) fFlat (fMap 4)
  have fSix := actual_flat_cell F Z 5 (Eold 5) fAd
    (by omega) fFlat (fMap 5)
  rcases fFive with ⟨_fFiveBound,_fFiveLow,_fFiveHigh,_fFiveLowNext,fFiveNext,
    fFiveOrdinary,fFiveReflected,fFiveEmitted⟩
  rcases fSix with ⟨_fSixBound,_fSixLow,_fSixHigh,_fSixLowNext,fSixNext,
    fSixOrdinary,fSixReflected,fSixEmitted⟩
  have fPortsFive : F 4=9 ∧ carry F 5=0 ∧
      carry F (Z-5)=0 := by omega
  have fPortsSix : F 5=6 ∧ carry F 6=0 ∧
      carry F (Z-6)=1 := by omega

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
  have gDelayFour := folded_delay_update Gold J 3 (by omega) gAd.2.2.2.1
  rw [show J-1-3=J-4 by omega] at gDelayFour
  have gFive := actual_grow_cell Gold J 4 (F 4) gAd
    (by omega) gGrow (gMap 4)
  rcases gFive with ⟨_gFiveBound,_gFiveLow,gFiveHigh,_gFiveLowNext,zetaBound,
    gFiveOrdinary,gFiveReflected,gFiveDelayed,gFiveEmitted⟩
  change zeta≤1 at zetaBound
  have gFifthModes :
      (Gold 4=5 ∧ carry Gold 5=0 ∧ carry Gold (J-4)=0) ∨
      (Gold 4=14 ∧ carry Gold 5=1 ∧ carry Gold (J-4)=1) := by omega
  have gRoomSix : 6≤J := by
    by_cases large : 6≤J
    · exact large
    · have narrow : J=5 := by omega
      have mirror := gAd.2.2.2.1 4 (by omega)
      rw [show J-1-4=0 by omega] at mirror
      rcases gFifthModes with low | high <;> omega
  have pFive := actual_grow_cell Polder N 4 (Gold 4) pAd
    (by omega) pGrow (pMap 4)
  rcases pFive with ⟨_pFiveBound,_pFiveLow,rhoBound,_pFiveLowNext,thetaBound,
    pFiveOrdinary,pFiveReflected,pFiveDelayed,pFiveEmitted⟩
  change rho≤1 at rhoBound
  change theta≤1 at thetaBound
  have gFifthUpper : Gold 4≤13 := by omega
  have gFifth : Gold 4=5 ∧ carry Gold 5=0 ∧
      carry Gold (J-4)=0 := by
    rcases gFifthModes with low | high <;> omega
  have pFifth : Polder 4=2+9*rho ∧ carry Polder 5=rho ∧
      extended Polder N (N-5)+rho=2+theta := by omega
  have nRoomSix : 6≤N := by
    by_cases large : 6≤N
    · exact large
    · have narrow : N=5 := by omega
      have mirror := pAd.2.2.2.1 4 (by omega)
      rw [show N-1-4=0 by omega] at mirror
      omega
  have gDelayFive : extended Gold J (J-5)=5+zeta := by omega
  have gSix := actual_grow_cell Gold J 5 (F 5) gAd
    (by omega) gGrow (gMap 5)
  rcases gSix with ⟨_gSixBound,_gSixLow,_gSixHigh,_gSixLowNext,gSixNext,
    gSixOrdinary,gSixReflected,gSixDelayed,gSixEmitted⟩
  have gSixth : Gold 5=1+9*zeta ∧ carry Gold 6=zeta := by omega
  /- The next source and target domains follow from the SAME Polder width.
     Both zeta values remain; their delayed index6 is at most2. -/
  have gRoomSeven : 7≤J := by omega
  have zRoomEight : 8≤Z := by omega
  have gDelaySix : extended Gold J (J-6)≤2 := by omega
  have dRefSix : carry Dold (Z-6)=1 := dPortsSix.2.2
  have eOrdSix : carry Eold 6=1 := ePortsSix.2.1
  have eRefSix : carry Eold (Z-6)=1 := ePortsSix.2.2
  have fOrdSix : carry F 6=0 := fPortsSix.2.1
  have fRefSix : carry F (Z-6)=1 := fPortsSix.2.2
  have dNext := actual_flat_cell Dold Z 6 (Cold 6) dAd
    (by omega) dFlat (dMap 6)
  have eNext := actual_flat_cell Eold Z 6 (Dold 6) eAd
    (by omega) eFlat (eMap 6)
  have fNext := actual_flat_cell F Z 6 (Eold 6) fAd
    (by omega) fFlat (fMap 6)
  have gNext := actual_grow_cell Gold J 6 (F 6) gAd
    (by omega) gGrow (gMap 6)
  rcases dNext with ⟨_dBound,_dLo,_dHi,_dLoNext,dHiNext,
    _dOrd,dRef,_dEmit⟩
  rcases eNext with ⟨eBound,_eLo,_eHi,_eLoNext,eHiNext,
    _eOrd,eRef,eEmit⟩
  rcases fNext with ⟨fBound,_fLo,_fHi,_fLoNext,fHiNext,
    _fOrd,fRef,fEmit⟩
  rcases gNext with ⟨_gBound,_gLo,_gHi,_gLoNext,_gHiNext,
    _gOrd,_gRef,_gDelay,gEmit⟩
  have dLower : 9≤Dold 6 := by omega
  have dEquation : Dold 6+20=2*Eold 6+1+carry Eold (Z-7) := by omega
  have eLower : 14≤Eold 6 := by omega
  have fUpper : F 6≤11 := by omega
  have fModes : F 6=9 ∨ F 6=10 ∨ F 6=11 := by omega
  have eUpper : Eold 6≤9 := by
    rcases fModes with nine | ten | eleven <;> omega
  omega

theorem same_supplied_c14_seventeen_h_fifth_le_sixteen
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (K J : Nat) (v w c : Nat → Nat)
    (rows : C14SuppliedRows (u-20) K J v w c) :
    (((((((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
          (columnSum v K) (columnSum w K) (columnSum c J)))) ∧ ActualColumns (u-7) 5≠18) ∧ OlderSeventeenBoundsAt u) ∧ ActualColumns (u-7) 5≤16 := by
  have whole := same_supplied_c14_seventeen_sixth_bounds u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero K J v w c rows
  have old := whole.1.1.1.1.1.1.1
  have fFour : ActualColumns (u-13) 3=4 :=
    ((old.1.2.2.2.1 seventeen).2 xiZero).2
  have oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1 :=
    old.2 seventeen
  have notSeventeen : ActualColumns (u-7) 5≠17 := by
    intro value
    exact same_actual_older_seventeen_impossible u held secondOne previous
      epsilonZero fFour oldOne value
  have upper := whole.2.hFifth
  exact ⟨whole,by omega⟩

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenFifthExcluded
