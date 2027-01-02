import P196.Direct196Nongrowth.ActualFourteenSixteenC14EighteenNextCut
import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenOlderOne

/- SOURCE_ONLY_UNCOMPILED.
The SAME old-H1/F-fourth4 history forces old-B, old-A and H fifth9.
The generic endpoint is the published SAME twelve/sixteen P-fifth bound.
Only the supplied A17/xi0 arm is attached here; its lambda0 inlet is retained.
The H next reflected cut0/1, A18 xi1 and all unguarded siblings remain.
No new original17 caller, selector, return, orbit or count closure. -/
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

def OlderFourFifthAt (u : Nat) : Prop :=
  let H := ActualColumns (u-7)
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
  Pold 4=2*Qold 4+carry Qold (Jold-5) ∧ Pold 4≤13

theorem same_actual_older_four_fifth
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fFour : ActualColumns (u-13) 3=4)
    (oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1) :
    FourteenEightZeroFourFourteenAt u ∧ OlderFourFifthAt u := by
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
  have image : FourteenSixteenImageAt u := eleven.1.1
  have pUpper := (same_twelve_sixteen_fifth_bound u image.1 secondOne).2
  change Pold 4≤13 at pUpper
  have twelve := image.2 secondOne
  dsimp only [TwelveSixteenHistoryAt] at twelve
  obtain ⟨_pRoom,_qWidth,_qAd,_qFlat,_qMap,
    _qHead,_qSecond,_qThird,_qFourth,
    _qOrdOne,_qOrdTwo,_qOrdThree,_qOrdFour,
    _qRefOne,_qRefTwo,_qRefThree,_qRefFour,
    _qFifthUpper,_qOrdFive,pFifth,_hAlternative⟩ := twelve
  change Pold 4=2*Qold 4+carry Qold (Jold-5) at pFifth
  have qUpper : Qold 4≤6 := by omega

  have oldAlphaOne := eleven.2 previous
  change carry H (V-1)=1 at oldAlphaOne
  have hHistory := previous
  dsimp only [GrowingFifteenPreviousAt] at hHistory
  obtain ⟨hRoom,_hAd,_hWidth,_hGrow,_hMap,
    _hHead,_hSecond,_hOrdTwo,_hThird,_hOrdThree,_hFourth,_hOrdFour,
    hFifth,_aWidth,aAd,aFlat,aMap,_aHead,_aOrdOne,_aRefOne,
    _aSecond,_aOrdTwo,_aRefTwo,_aThird,_aOrdThree,_aRefThree,
    aOrdFourth,aModes⟩ := hHistory
  change 7≤V at hRoom
  change Admissible V Aold at aAd
  change carry Aold V=0 at aFlat
  change (∀ j, nextColumns Aold V j=H j) at aMap
  change carry Aold 4=oldBeta at aOrdFourth
  change
    ((carry H (V-1)=0 ∧ Aold 3=3+10*oldBeta+4*oldGamma ∧
      carry Aold (V-4)=oldGamma) ∨
     (carry H (V-1)=1 ∧ Aold 3=2+10*oldBeta+5*oldGamma ∧
      carry Aold (V-4)+oldGamma=1)) at aModes
  have aRefFourth : carry Aold (V-4)=0 := by
    rcases aModes with first | second <;> omega
  have aLowFourth : carry Aold 4=1 := by omega
  change
    Qold 4+oldGamma=(H 4+oldGamma)%10+6+carry H (V-4) ∧
    carry H (V-4)=(H 4+carry H (V-5))/10 ∧
    carry H 5=(H 4+oldGamma)/10 at hFifth
  obtain ⟨hEmission,hReflected,hOrdinary⟩ := hFifth
  have hBound := hAd.2.2.1 4 (by omega)
  have hNext := carry_bounded H V hAd.2.2.1 (V-5) (by omega)
  have hCut := carry_bounded H V hAd.2.2.1 (V-4) (by omega)
  have hModes : H 4=0 ∨ H 4=9 := by omega

  have aFive := actual_flat_cell Aold V 4 (H 4) aAd
    (by omega) aFlat (aMap 4)
  rcases aFive with ⟨aBound,_aLow,_aHigh,_aLowNext,aHighNext,
    aOrdinary,aReflected,aEmission⟩
  have hNine : H 4=9 := by
    rcases hModes with zero | nine
    · omega
    · exact nine
  have hOrdFive : carry H 5=1 := by omega
  have aFiveModes :
      (Aold 4=4 ∧ carry Aold 5=0 ∧ carry Aold (V-5)=0) ∨
      (Aold 4=9 ∧ carry Aold 5=1 ∧ carry Aold (V-5)=0) := by omega

  have bFive := actual_grow_cell Bold Z 4 (Aold 4) bAd
    (by omega) bGrow (bMap 4)
  rcases bFive with ⟨bBound,_bLow,_bHigh,_bLowNext,bHighNext,
    bOrdinary,bReflected,_bDelayed,bEmission⟩
  have bFiveModes :
      (Bold 4=9 ∧ carry Bold 5=0 ∧ carry Bold (Z-5)=1 ∧ Aold 4=9) ∨
      (Bold 4=14 ∧ carry Bold 5=1 ∧ Aold 4=4) := by
    rcases aFiveModes with four | nine <;> omega
  have cFive := actual_flat_cell Cold Z 4 (Bold 4) cAd
    (by omega) cFlat (cMap 4)
  have dFive := actual_flat_cell Dold Z 4 (Cold 4) dAd
    (by omega) dFlat (dMap 4)
  have eFive := actual_flat_cell Eold Z 4 (Dold 4) eAd
    (by omega) eFlat (eMap 4)
  rcases cFive with ⟨cBound,_cLow,_cHigh,_cLowNext,cHighNext,
    _cOrdinary,cReflectedFive,cEmissionFive⟩
  rcases dFive with ⟨dBound,_dLow,_dHigh,_dLowNext,dHighNext,
    _dOrdinary,dReflectedFive,dEmissionFive⟩
  rcases eFive with ⟨eBound,_eLow,_eHigh,_eLowNext,eHighNext,
    _eOrdinary,eReflectedFive,eEmissionFive⟩
  have dFifthUpper : Dold 4≤17 := by omega
  have bSelected : Bold 4=9 ∧ carry Bold 5=0 ∧
      carry Bold (Z-5)=1 ∧ Aold 4=9 := by
    rcases bFiveModes with nine | fourteen
    · exact nine
    · have cSeventeen : Cold 4=17 ∧ carry Cold (Z-5)=0 := by omega
      have dEighteen : Dold 4=18 := by omega
      omega
  have aOrdFive : carry Aold 5=1 := by omega
  have aRefFive : carry Aold (V-5)=0 := by omega
  have qFifth : Qold 4=5+carry H (V-4) := by omega
  refine ⟨held,?_⟩
  change oldBeta=1 ∧ oldGamma=1 ∧
    Bold 3=9 ∧ carry Bold 4=0 ∧ carry Bold (Z-4)=1 ∧
    extended Bold Z (Z-4)=0 ∧
    Bold 4=9 ∧ carry Bold 5=0 ∧ carry Bold (Z-5)=1 ∧
    Aold 4=9 ∧ carry Aold 5=1 ∧ carry Aold (V-5)=0 ∧
    H 4=9 ∧ carry H 5=1 ∧ carry H (V-4)≤1 ∧
    Qold 4=5+carry H (V-4) ∧
    Pold 4=2*Qold 4+carry Qold (Jold-5) ∧ Pold 4≤13
  exact ⟨betaOne,gammaOne,bPorts.1,bPorts.2.1,bPorts.2.2.1,bPorts.2.2.2,
    bSelected.1,bSelected.2.1,bSelected.2.2.1,bSelected.2.2.2,
    aOrdFive,aRefFive,hNine,hOrdFive,hCut,qFifth,pFifth,pUpper⟩

theorem same_original_c14_seventeen_zero_older_fifth
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0) :
    ((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)) ∧ OlderFourFifthAt u := by
  have whole := same_original_c14_seventeen_older_one u held secondOne
    previous epsilonZero alphaFourteen zero
  have fFour : ActualColumns (u-13) 3=4 :=
    ((whole.1.2.2.2.1 seventeen).2 xiZero).2
  have oldOne := whole.2 seventeen
  exact ⟨whole,(same_actual_older_four_fifth u held secondOne previous
    epsilonZero fFour oldOne).2⟩

end Direct196Nongrowth.ActualFourteenSixteenC14OlderFifth
