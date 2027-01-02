import P196.Direct196Nongrowth.ActualFourteenSixteenC14OlderFifth

/- SOURCE_ONLY_UNCOMPILED.
The SAME old-H1/F-fourth4 history bounds the actual H sixth coefficient by17.
Its genuine H->Qold->Pold sixth cells exclude only the joint H-next1/Q-next1 mode.
Both H-next values remain; the whole1dde result is retained first.
No new original17 caller, occurrence premise, return or global exclusion. -/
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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000


open Direct196Nongrowth.ActualFourteenSixteenC14OlderFifth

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

def OlderSixthAt (u : Nat) : Prop :=
  let H := ActualColumns (u-7)
  let Qold := ActualColumns (u-6)
  let Pold := ActualColumns (u-5)
  let V := ActualWidth (u-7)
  let Jold := ActualWidth (u-5)
  let delta := carry H (V-4)
  let kappa := carry H (V-6)
  let eta := carry Qold (Jold-5)
  let nu := carry Qold (Jold-6)
  1≤H 5 ∧ H 5≤17 ∧ carry H (V-5)=delta ∧
  extended H V (V-5)+9*delta=9 ∧
  delta=(H 5+kappa)/10 ∧ carry H 6=(H 5+1)/10 ∧
  Qold 5+9*delta=(H 5+1)%10+9 ∧
  eta=(Qold 5+nu)/10 ∧ carry Qold 6=Qold 5/10 ∧
  Pold 5=Qold 5%10+(Qold 5+nu)%10 ∧
  Pold 4=10+2*delta+eta ∧ Pold 4≤12 ∧
  (delta=1 → eta=0 ∧ Qold 5≤8 ∧ Pold 4=12) ∧
  (delta=0 → eta=0 → H 5=9 ∧ kappa=0 ∧
    Qold 5=9 ∧ nu=0 ∧ Pold 5=18)

theorem same_actual_older_sixth
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fFour : ActualColumns (u-13) 3=4)
    (oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1) :
    (FourteenEightZeroFourFourteenAt u ∧ OlderFourFifthAt u) ∧ OlderSixthAt u := by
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
  obtain ⟨room,zetaZero,_dWidth,dAd,dFlat,dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,_dOrdThree,dRefThree,
    _eWidth,eAd,eFlat,eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,_eOrdThree,eRefThree,
    _fWidth,fAd,fFlat,fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,_fRefThree,
    _gRoom,_gWidth,_gAd,_gGrow,_gMap,_gHead,_gSecond,_gOrdOne,_gOrdTwo,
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
  obtain ⟨fEmission,_fOrdinary,_fReflected⟩ := fCell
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
    _dOrdinary,dReflectedSix,dEmittedSix⟩
  have hUpper : H 5≤17 := by
    have bound := hAd.2.2.1 5 (by omega)
    apply Classical.byContradiction
    intro tooLarge
    have eighteen : H 5=18 := by omega
    have aEight : Aold 5=8 := by omega
    have bEighteen : Bold 5=18 := by omega
    have cEighteen : Cold 5=18 ∧ carry Cold 5=1 := by omega
    have cFourteen : Cold 4=14 := by
      rcases cFifthModes with nine | fourteen <;> omega
    have dPortsFive : Dold 4=17 ∧ carry Dold 5=1 ∧
        carry Dold (Z-5)=0 := by omega
    have cUpper : Cold 5≤17 := by omega
    omega

  have hSix := actual_grow_cell H V 5 (Qold 5) hAd
    (by omega) hGrow (hMap 5)
  rcases hSix with ⟨_hSixBound,_hLow,hHigh,_hLowNext,hNext,
    hOrdinary,hReflected,_hDelayed,hEmitted⟩
  have hCutSame : carry H (V-5)=delta := by omega
  have hDelay := folded_delay_update H V 4 (by omega) hAd.2.2.2.1
  rw [show V-1-4=V-5 by omega] at hDelay
  have hDelaySum : extended H V (V-5)+9*delta=9 := by omega
  have hNextEquation : delta=(H 5+kappa)/10 := by omega
  have hOrdSix : carry H 6=(H 5+1)/10 := by
    simpa only [hOrdFive] using hOrdinary
  have qSixEquation : Qold 5+9*delta=(H 5+1)%10+9 := by omega

  have image : FourteenSixteenImageAt u := eleven.1.1
  have twelve := image.2 secondOne
  dsimp only [TwelveSixteenHistoryAt] at twelve
  obtain ⟨qRoom,_qWidth,qAd,qFlat,qMap,
    _qHead,_qSecond,_qThird,_qFourth,
    _qOrdOne,_qOrdTwo,_qOrdThree,_qOrdFour,
    _qRefOne,_qRefTwo,_qRefThree,_qRefFour,
    _qFifthUpper,qOrdFive,_pFifth,_hAlternative⟩ := twelve
  change 6≤Jold at qRoom
  change Admissible Jold Qold at qAd
  change carry Qold Jold=0 at qFlat
  change (∀ j, nextColumns Qold Jold j=Pold j) at qMap
  change carry Qold 5=0 at qOrdFive
  have qSix := actual_flat_cell Qold Jold 5 (Pold 5) qAd
    (by omega) qFlat (qMap 5)
  rcases qSix with ⟨qSixBound,_qLow,qHigh,_qLowNext,qNext,
    qOrdinary,qReflected,qEmitted⟩
  have etaBound : eta≤1 := qHigh
  have qNextEquation : eta=(Qold 5+nu)/10 := qReflected
  have qOrdSix : carry Qold 6=Qold 5/10 := by
    simpa only [qOrdFive,Nat.add_zero] using qOrdinary
  have pSixEquation : Pold 5=Qold 5%10+(Qold 5+nu)%10 := by
    simpa only [qOrdFive,Nat.add_zero] using qEmitted
  have pFifthExact : Pold 4=10+2*delta+eta := by omega
  have highCut : delta=1 → eta=0 ∧ Qold 5≤8 ∧ Pold 4=12 := by
    intro high
    have qSmall : Qold 5≤8 := by omega
    have etaZero : eta=0 := by omega
    exact ⟨etaZero,qSmall,by omega⟩
  have pUpper : Pold 4≤12 := by
    by_cases high : delta=1
    · have reduced := highCut high
      omega
    · omega
  have zeroCuts : delta=0 → eta=0 →
      H 5=9 ∧ kappa=0 ∧ Qold 5=9 ∧ nu=0 ∧ Pold 5=18 := by
    intro low etaZero
    have qNine : Qold 5=9 ∧ nu=0 := by omega
    have hNine : H 5=9 ∧ kappa=0 := by omega
    exact ⟨hNine.1,hNine.2,qNine.1,qNine.2,by omega⟩
  refine ⟨whole,?_⟩
  change 1≤H 5 ∧ H 5≤17 ∧ carry H (V-5)=delta ∧
    extended H V (V-5)+9*delta=9 ∧
    delta=(H 5+kappa)/10 ∧ carry H 6=(H 5+1)/10 ∧
    Qold 5+9*delta=(H 5+1)%10+9 ∧
    eta=(Qold 5+nu)/10 ∧ carry Qold 6=Qold 5/10 ∧
    Pold 5=Qold 5%10+(Qold 5+nu)%10 ∧
    Pold 4=10+2*delta+eta ∧ Pold 4≤12 ∧
    (delta=1 → eta=0 ∧ Qold 5≤8 ∧ Pold 4=12) ∧
    (delta=0 → eta=0 → H 5=9 ∧ kappa=0 ∧
      Qold 5=9 ∧ nu=0 ∧ Pold 5=18)
  exact ⟨hLower,hUpper,hCutSame,hDelaySum,hNextEquation,hOrdSix,
    qSixEquation,qNextEquation,qOrdSix,pSixEquation,pFifthExact,pUpper,
    highCut,zeroCuts⟩

theorem same_original_c14_seventeen_zero_older_sixth
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0) :
    (((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)) ∧ OlderFourFifthAt u) ∧ OlderSixthAt u := by
  have whole := same_original_c14_seventeen_zero_older_fifth u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero
  have old := whole.1
  have fFour : ActualColumns (u-13) 3=4 :=
    ((old.1.2.2.2.1 seventeen).2 xiZero).2
  have oldOne := old.2 seventeen
  exact ⟨whole,(same_actual_older_sixth u held secondOne previous
    epsilonZero fFour oldOne).2⟩

end Direct196Nongrowth.ActualFourteenSixteenC14OlderSixth
