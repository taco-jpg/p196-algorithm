import P196.Direct196Nongrowth.ActualFourteenSixteenC14OlderFifth

/- SOURCE_ONLY_UNCOMPILED.
The SAME old-H1/F-fourth4 history retains the actual H sixth coefficient18.
The omitted D8/ordinary1/reflected0/next1 alias is propagated through SAME E/F/G/P.
The joint H-next1/Q-next1 mode requires that explicit exceptional history.
The whole1dde result is retained first; the former17/12 bounds are withdrawn.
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

def EighteenSixthAt (u : Nat) : Prop :=
  let H := ActualColumns (u-7)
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
    (zeta=1 → P 5=8+9*theta ∧ carry P 6=theta))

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
    H 5=18 ∧ Qold 5=9 ∧ nu=1 ∧ Pold 4=13 ∧ Pold 5=9)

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
  have eighteenPorts : H 5=18 → EighteenSixthAt u := by
    intro eighteen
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
      gSixOrdinary,gSixReflected,_gSixDelayed,gSixEmitted⟩
    have gSixth : Gold 5=1+9*zeta ∧ carry Gold 6=zeta := by omega
    have pSix := actual_grow_cell Polder N 5 (Gold 5) pAd
      (by omega) pGrow (pMap 5)
    rcases pSix with ⟨_pSixBound,_pSixLow,_pSixHigh,_pSixLowNext,pSixNext,
      pSixOrdinary,pSixReflected,_pSixDelayed,pSixEmitted⟩
    have pSixEmission :
        Gold 5=(Polder 5+rho)%10+extended Polder N (N-5) := by
      simpa only [pFifth.2.1] using pSixEmitted
    have lowZeta : zeta=0 → rho=1 ∧ theta=0 ∧ Polder 5=9 ∧
        carry Polder 6=1 ∧ carry Polder (N-6)=0 := by
      intro low
      omega
    have highZeta : zeta=1 → Polder 5=8+9*theta ∧
        carry Polder 6=theta := by
      intro high
      omega
    change (6≤N ∧ N+1=J ∧ J+1=Z ∧
    ActualWidth (u-11)=Z ∧ ActualWidth (u-12)=Z ∧ ActualWidth (u-13)=Z) ∧
    (Admissible Z Cold ∧ Admissible Z Dold ∧ Admissible Z Eold ∧ Admissible Z F ∧
    Admissible J Gold ∧ Admissible N Polder ∧
    carry Cold Z=0 ∧ carry Dold Z=0 ∧ carry Eold Z=0 ∧ carry F Z=0 ∧
    carry Gold J=1 ∧ carry Polder N=1 ∧
    (∀ j, nextColumns Dold Z j=Cold j) ∧ (∀ j, nextColumns Eold Z j=Dold j) ∧
    (∀ j, nextColumns F Z j=Eold j) ∧ (∀ j, nextColumns Gold J j=F j) ∧
    (∀ j, nextColumns Polder N j=Gold j)) ∧
    (H 5=18 ∧ Bold 5=18 ∧ Cold 5=18 ∧
    Dold 4=17 ∧ carry Dold 5=1 ∧ carry Dold (Z-5)=0 ∧
    Dold 5=8 ∧ carry Dold 6=0 ∧ carry Dold (Z-6)=1) ∧
    (Eold 4=18 ∧ carry Eold 5=1 ∧ carry Eold (Z-5)=1 ∧
    Eold 5=13 ∧ carry Eold 6=1 ∧ carry Eold (Z-6)=1) ∧
    (F 4=9 ∧ carry F 5=0 ∧ carry F (Z-5)=0 ∧
    F 5=6 ∧ carry F 6=0 ∧ carry F (Z-6)=1) ∧
    (Gold 4=5 ∧ carry Gold 5=0 ∧ carry Gold (J-4)=0 ∧
    Gold 5=1+9*zeta ∧ carry Gold 6=zeta ∧
    extended Gold J (J-5)=5+zeta) ∧
    (Polder 0=9 ∧ Polder 1=9 ∧ Polder 2=10 ∧ Polder 3=3+9*lambda ∧
    carry Polder 4=lambda ∧ Polder 4=2+9*rho ∧ carry Polder 5=rho ∧
    extended Polder N (N-5)+rho=2+theta ∧
    Gold 5=(Polder 5+rho)%10+extended Polder N (N-5)) ∧
    (lambda≤1 ∧ rho≤1 ∧ theta≤1 ∧ zeta≤1 ∧
    (zeta=0 → rho=1 ∧ theta=0 ∧ Polder 5=9 ∧ carry Polder 6=1 ∧
      carry Polder (N-6)=0) ∧
    (zeta=1 → Polder 5=8+9*theta ∧ carry Polder 6=theta))
    exact ⟨
      ⟨nRoomSix,nWidth,gWidth,dWidth,eWidth,fWidth⟩,
      ⟨cAd,dAd,eAd,fAd,gAd,pAd,cFlat,dFlat,eFlat,fFlat,gGrow,pGrow,
        dMap,eMap,fMap,gMap,pMap⟩,
      ⟨eighteen,bEighteen,cEighteen.1,dPortsFive.1,dPortsFive.2.1,
        dPortsFive.2.2,dPortsSix.1,dPortsSix.2.1,dPortsSix.2.2⟩,
      ⟨ePortsFive.1,ePortsFive.2.1,ePortsFive.2.2,
        ePortsSix.1,ePortsSix.2.1,ePortsSix.2.2⟩,
      ⟨fPortsFive.1,fPortsFive.2.1,fPortsFive.2.2,
        fPortsSix.1,fPortsSix.2.1,fPortsSix.2.2⟩,
      ⟨gFifth.1,gFifth.2.1,gFifth.2.2,gSixth.1,gSixth.2,gDelayFive⟩,
      ⟨pHead,pSecond,pThird,pFourth,pOrdFour,pFifth.1,pFifth.2.1,
        pFifth.2.2,pSixEmission⟩,
      ⟨lambdaBound,rhoBound,thetaBound,zetaBound,lowZeta,highZeta⟩⟩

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
  have highCut : delta=1 →
      ((H 5≤17 ∧ eta=0 ∧ Qold 5≤8 ∧ Pold 4=12) ∨
       (H 5=18 ∧ Qold 5=9 ∧ eta=nu ∧
         Pold 5+9*eta=18 ∧ Pold 4=12+eta)) := by
    intro high
    by_cases maximum : H 5=18
    · right
      exact ⟨maximum,by omega,by omega,by omega,by omega⟩
    · left
      have qSmall : Qold 5≤8 := by omega
      exact ⟨by omega,by omega,qSmall,by omega⟩
  have pUpper : Pold 4≤13 := by omega
  have jointHigh : delta=1 → eta=1 →
      H 5=18 ∧ Qold 5=9 ∧ nu=1 ∧ Pold 4=13 ∧ Pold 5=9 := by
    intro high etaOne
    rcases highCut high with regular | exceptional
    · omega
    · exact ⟨exceptional.1,exceptional.2.1,by omega,by omega,by omega⟩
  have zeroCuts : delta=0 → eta=0 →
      H 5=9 ∧ kappa=0 ∧ Qold 5=9 ∧ nu=0 ∧ Pold 5=18 := by
    intro low etaZero
    have qNine : Qold 5=9 ∧ nu=0 := by omega
    have hNine : H 5=9 ∧ kappa=0 := by omega
    exact ⟨hNine.1,hNine.2,qNine.1,qNine.2,by omega⟩
  refine ⟨whole,?_⟩
  change 1≤H 5 ∧ H 5≤18 ∧ carry H (V-5)=delta ∧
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
      H 5=18 ∧ Qold 5=9 ∧ nu=1 ∧ Pold 4=13 ∧ Pold 5=9)
  exact ⟨hLower,hUpper,hCutSame,hDelaySum,hNextEquation,hOrdSix,
    qSixEquation,qNextEquation,qOrdSix,pSixEquation,pFifthExact,pUpper,
    highCut,zeroCuts,eighteenPorts,jointHigh⟩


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
