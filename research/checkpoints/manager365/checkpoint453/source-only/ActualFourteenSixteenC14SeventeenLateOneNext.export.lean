import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOne

/- SOURCE_ONLY_UNCOMPILED.
The same be41 A17/xi1 tuple is retained first. The new index5 cells remove
six of its seven fifth profiles. The neutral R9/Q9/P9 mode is tested
against the same supplied canonical C14 source and middle rows.
No new original17 wrapper, clock, width, bit or canonical choice.
The four physical-cell declarations are literal be41 donors. The old F8
transport retains its literal proof interior and exposes the already proved
D ordinary-five and C reflected-five fields in its result projection.
The original source and its qualifications remain unchanged. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneNext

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

open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
open Direct196Nongrowth.ActualFourteenSixteenC14OlderSixth
open Direct196Nongrowth.ActualFourteenSixteenC14Ports



open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenD8

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOne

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

private def OldEightFifthAt (u : Nat) : Prop :=
  let H := ActualColumns (u-7)
  let E := ActualColumns (u-12)
  let D := ActualColumns (u-11)
  let C := ActualColumns (u-10)
  let F := ActualColumns (u-13)
  let M := ActualWidth (u-9)
  let gamma := carry H (ActualWidth (u-7)-3)
  gamma≤1 ∧ F 4=11+5*gamma ∧ carry F 5=1 ∧ carry E 5=gamma ∧ carry D 5=0 ∧
    ((gamma=0 ∧ carry F (M-5)=0 ∧ E 4=2 ∧
       carry E (M-5)=0 ∧ carry D (M-5)=0 ∧ carry C (M-5)=1) ∨
     (gamma=0 ∧ carry F (M-5)=1 ∧ E 4=3 ∧
       carry E (M-5)=0 ∧ carry D (M-5)=1 ∧ carry C (M-5)=0) ∨
     (gamma=1 ∧ carry F (M-5)=0 ∧ E 4=12 ∧
       carry E (M-5)=1 ∧ carry D (M-5)=1 ∧ carry C (M-5)=0) ∨
     (gamma=1 ∧ carry F (M-5)=1 ∧ E 4=13 ∧
       carry E (M-5)=0 ∧ carry D (M-5)=1 ∧ carry C (M-5)=1))

private theorem actual_old_eight_fifth
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fFourth : ActualColumns (u-13) 3=8)
    (betaOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)
    (fLower : 9≤ActualColumns (u-13) 4) :
    OldEightFifthAt u := by
  let H := ActualColumns (u-7)
  let A := ActualColumns (u-8)
  let B := ActualColumns (u-9)
  let C := ActualColumns (u-10)
  let D := ActualColumns (u-11)
  let E := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let V := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let beta := carry H (V-2)
  let gamma := carry H (V-3)
  let delta := carry H (V-4)
  change carry B (M-1)=0 at epsilonZero
  change F 3=8 at fFourth
  change beta=1 at betaOne
  change 9≤F 4 at fLower
  have hAd : Admissible V H := previous.2.1
  have gammaBit : gamma≤1 := carry_bounded H V hAd.2.2.1 (V-3) (by omega)
  have zeroData := held.1.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroPortsAt] at zeroData
  obtain ⟨room,zetaZero,_dWidth,dAd,dFlat,dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,_dOrdThree,dRefThree,
    _eWidth,eAd,eFlat,eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,_eOrdThree,eRefThree,
    actualFWidth,fAd,fFlat,fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,_fRefThree,
    _gRoom,_gWidth,_gAd,_gGrow,_gMap,_gHead,_gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,_gThird,_gOrdThree,_gDelayThree,
    _fFourth,_fFourthUpper,dCell,eCell,fCell,
    _oldBetaZero,gammaZero⟩ := zeroData
  change 6≤M at room
  change carry B (M-2)=0 at zetaZero
  change Admissible M D at dAd
  change carry D M=0 at dFlat
  change (∀ j, nextColumns D M j=C j) at dMap
  change carry D (M-3)=1 at dRefThree
  change Admissible M E at eAd
  change carry E M=0 at eFlat
  change (∀ j, nextColumns E M j=D j) at eMap
  change carry E (M-3)=beta at eRefThree
  change ActualWidth (u-13)=M at actualFWidth
  change Admissible M F at fAd
  change carry F M=0 at fFlat
  change (∀ j, nextColumns F M j=E j) at fMap
  have eightData := held.1.1.1.1.1.1.2 secondOne previous
  dsimp only [EightPredecessorPortsAt] at eightData
  obtain ⟨_cWidth,cAd,cFlat,cMap,_cHead,_cOrdOne,_cRefOne,
    _cSecond,_cOrdTwo,_cRefTwo,_bThird,_bOrdThree,_bDelayThree,
    _cThird,_cOrdThree,cRefThree,cCell,_cFifth,bModes,_zeroZero⟩ :=
    eightData
  change Admissible M C at cAd
  change carry C M=0 at cFlat
  change (∀ j, nextColumns C M j=B j) at cMap
  change carry C (M-3)+carry B (M-2)=1 at cRefThree
  have eleven : FourteenSixteenSecondElevenAt u :=
    held.1.1.1.1.1.1.1
  have growing := eleven.1.2 previous
  dsimp only [GrowingSixteenIntoSevenAt] at growing
  obtain ⟨_bRoom,bWidth,bAd,bGrow,bMap,_bHead,_bOrdOne,
    _bSecond,_bOrdTwo,_bDelayOne,_bDelayTwo,_bThirdCell,_notZero⟩ := growing
  change M+1=V at bWidth
  change Admissible M B at bAd
  change carry B M=1 at bGrow
  change (∀ j, nextColumns B M j=A j) at bMap
  have bFourth :
      (gamma=0 ∧ B 3=5 ∧ carry B 4=0 ∧
        extended B M (M-4)=5+carry B (M-4)) ∨
      (gamma=1 ∧ B 3=9 ∧ carry B 4=0 ∧
        carry B (M-4)=1 ∧ extended B M (M-4)=0) := by
    rcases bModes with first | second | third | fourth
    · omega
    · omega
    · have zero := gammaZero (show gamma=0 by omega)
      exact Or.inl ⟨by omega,by omega,by omega,by omega⟩
    · exact Or.inr ⟨by omega,by omega,by omega,by omega,by omega⟩
  have bOrdFourth : carry B 4=0 := by
    rcases bFourth with low | high <;> omega

  obtain ⟨cEmission,cOrdinary,cReflected⟩ := cCell
  obtain ⟨dEmission,dOrdinary,dReflected⟩ := dCell
  obtain ⟨eEmission,eOrdinary,eReflected⟩ := eCell
  obtain ⟨fEmission,fOrdinary,_fReflected⟩ := fCell
  change B 3=(C 3+carry B (M-1))%10+
    (C 3+carry C (M-4))%10 at cEmission
  change carry C 4=(C 3+carry B (M-1))/10 at cOrdinary
  change carry C (M-3)=(C 3+carry C (M-4))/10 at cReflected
  change C 3=D 3%10+(D 3+carry D (M-4))%10 at dEmission
  change carry D 4=D 3/10 at dOrdinary
  change carry D (M-3)=(D 3+carry D (M-4))/10 at dReflected
  change D 3=E 3%10+(E 3+carry E (M-4))%10 at eEmission
  change carry E 4=E 3/10 at eOrdinary
  change carry E (M-3)=(E 3+carry E (M-4))/10 at eReflected
  change E 3=(F 3+1)%10+(F 3+carry F (M-4))%10 at fEmission
  change carry F 4=(F 3+1)/10 at fOrdinary
  have fOrdFourth : carry F 4=0 := by omega
  have fRefBit := carry_bounded F M fAd.2.2.1 (M-4) (by omega)
  have cRefBit := carry_bounded C M cAd.2.2.1 (M-4) (by omega)
  have dRefBit := carry_bounded D M dAd.2.2.1 (M-4) (by omega)
  have eRefBit := carry_bounded E M eAd.2.2.1 (M-4) (by omega)

  have fFive := actual_flat_cell F M 4 (E 4) fAd
    (by omega) fFlat (fMap 4)
  have eFive := actual_flat_cell E M 4 (D 4) eAd
    (by omega) eFlat (eMap 4)
  have dFive := actual_flat_cell D M 4 (C 4) dAd
    (by omega) dFlat (dMap 4)
  have cFive := actual_flat_cell C M 4 (B 4) cAd
    (by omega) cFlat (cMap 4)
  rcases fFive with ⟨fBound,_fLo,_fHi,_fLoNext,fNext,
    fOrdFive,fRefFive,fEmitFive⟩
  rcases eFive with ⟨eBound,_eLo,_eHi,_eLoNext,eNext,
    eOrdFive,eRefFive,eEmitFive⟩
  rcases dFive with ⟨dBound,_dLo,_dHi,_dLoNext,dNext,
    dOrdFive,dRefFive,dEmitFive⟩
  rcases cFive with ⟨cBound,_cLo,_cHi,_cLoNext,cNext,
    cOrdFive,cRefFive,cEmitFive⟩

  /- A zero reflected F inlet would force its neutral coefficient9,
     then E4=18 against the SAME E reflected inlet0. -/
  have fRefOne : carry F (M-4)=1 := by
    apply Classical.byContradiction
    intro notOne
    have fZero : carry F (M-4)=0 := by omega
    rcases bFourth with low | high
    · have zero := gammaZero (show gamma=0 by omega)
      omega
    · have eZero : carry E (M-4)=0 := by omega
      have fNine : F 4=9 ∧ carry F (M-5)=0 := by omega
      have eEighteen : E 4=18 := by omega
      omega
  have eFourth : E 3=18 ∧ carry E 4=1 := by omega
  have earlierPorts :
      carry E (M-4)=gamma ∧ D 3=16+gamma ∧
      carry D 4=1 ∧ carry D (M-4)=0 ∧
      C 3=12+2*gamma ∧ carry C 4=1 ∧ carry C (M-4)=1 := by
    rcases bFourth with low | high
    · have zero := gammaZero (show gamma=0 by omega)
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
    · exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  have dWindow : 4≤D 4 ∧ D 4≤9 := by omega

  /- This donor is the generic three-input SAME Pold fifth bound.
     No A18 or lambda1 hypothesis is present in its public contract. -/
  let Qold := ActualColumns (u-6)
  let Pold := ActualColumns (u-5)
  let Jold := ActualWidth (u-5)
  have image : FourteenSixteenImageAt u := eleven.1.1
  have pOldUpper := (same_twelve_sixteen_fifth_bound u image.1 secondOne).2
  change Pold 4≤13 at pOldUpper
  have twelve := image.2 secondOne
  dsimp only [TwelveSixteenHistoryAt] at twelve
  obtain ⟨_qRoom,_qWidth,_qAd,_qFlat,_qMap,_qHead,_qSecond,_qThird,
    _qFourth,_qOrdOne,_qOrdTwo,_qOrdThree,_qOrdFour,_qRefOne,_qRefTwo,
    _qRefThree,_qRefFour,_qUpper,_qOrdFive,pOldEquation,_hAlternative⟩ := twelve
  change Pold 4=2*Qold 4+carry Qold (Jold-5) at pOldEquation
  have qOldUpper : Qold 4≤6 := by omega
  have oldAlphaOne := eleven.2 previous
  change carry H (V-1)=1 at oldAlphaOne
  have hHistory := previous
  dsimp only [GrowingFifteenPreviousAt] at hHistory
  obtain ⟨hRoom,_hAd,_hWidth,_hGrow,_hMap,_hHead,_hSecond,
    _hOrdTwo,_hThird,_hOrdThree,_hFourth,hOrdFourth,hFifth,
    _aWidth,aAd,aFlat,aMap,_aHead,_aOrdOne,_aRefOne,_aSecond,
    _aOrdTwo,_aRefTwo,_aThird,_aOrdThree,_aRefThree,aOrdFourth,aModes⟩ :=
    hHistory
  change 7≤V at hRoom
  change carry H 4=gamma at hOrdFourth
  change Admissible V A at aAd
  change carry A V=0 at aFlat
  change (∀ j, nextColumns A V j=H j) at aMap
  change carry A 4=beta at aOrdFourth
  have aOrdOne : carry A 4=1 := by omega
  have aRefFourth : carry A (V-4)+gamma=1 := by
    rcases aModes with low | high <;> omega
  change Qold 4+gamma=(H 4+gamma)%10+6+delta ∧
    delta=(H 4+carry H (V-5))/10 ∧
    carry H 5=(H 4+gamma)/10 at hFifth
  obtain ⟨hEmitFive,hRefFive,hOrdFive⟩ := hFifth
  have hBound := hAd.2.2.1 4 (by omega)
  have hNext := carry_bounded H V hAd.2.2.1 (V-5) (by omega)
  have hRefBit := carry_bounded H V hAd.2.2.1 (V-4) (by omega)
  have bFive := actual_grow_cell B M 4 (A 4) bAd
    (by omega) bGrow (bMap 4)
  have aFive := actual_flat_cell A V 4 (H 4) aAd
    (by omega) aFlat (aMap 4)
  rcases bFive with ⟨bBound,_bLo,_bHi,_bLoNext,bNext,
    bOrdFive,bRefFive,_bDelayFive,bEmitFive⟩
  rcases aFive with ⟨aBound,_aLo,_aHi,_aLoNext,aNext,
    aOrdFive,aRefFive,aEmitFive⟩
  have hSelected : H 4=9*gamma := by
    by_cases zero : gamma=0
    · omega
    · have one : gamma=1 := by omega
      have alternatives : H 4=0 ∨ H 4=9 := by omega
      rcases alternatives with zeroH | nineH <;> omega
  have bSelected :
      (gamma=0 ∧ A 4=9 ∧
        ((B 4=4 ∧ carry B (M-4)=0) ∨
         (B 4=13 ∧ carry B (M-4)=1))) ∨
      (gamma=1 ∧
        ((B 4=9 ∧ A 4=9 ∧ carry B (M-5)=1) ∨
         (B 4=14 ∧ A 4=4))) := by
    rcases bFourth with low | high
    · have aNine : A 4=9 := by omega
      exact Or.inl ⟨by omega,aNine,by omega⟩
    · exact Or.inr ⟨by omega,by omega⟩

  have profiles :
      (gamma=0 ∧ carry F (M-5)=0 ∧ E 4=2 ∧ carry E (M-5)=0 ∧
        D 4=5 ∧ carry D (M-5)=0 ∧ C 4=11 ∧ carry C (M-5)=1 ∧
        B 4=4 ∧ carry B (M-4)=0 ∧ A 4=9) ∨
      (gamma=0 ∧ carry F (M-5)=1 ∧ E 4=3 ∧ carry E (M-5)=0 ∧
        D 4=7 ∧ carry D (M-5)=1 ∧ C 4=16 ∧ carry C (M-5)=0 ∧
        B 4=13 ∧ carry B (M-4)=1 ∧ A 4=9) ∨
      (gamma=1 ∧ carry F (M-5)=0 ∧ E 4=12 ∧ carry E (M-5)=1 ∧
        D 4=6 ∧ carry D (M-5)=1 ∧ C 4=14 ∧ carry C (M-5)=0 ∧
        B 4=9 ∧ carry B (M-4)=1 ∧ A 4=9) ∨
      (gamma=1 ∧ carry F (M-5)=1 ∧ E 4=13 ∧ carry E (M-5)=0 ∧
        D 4=7 ∧ carry D (M-5)=1 ∧ C 4=16 ∧ carry C (M-5)=1 ∧
        B 4=14 ∧ carry B (M-4)=1 ∧ A 4=4) := by
    rcases bSelected with ⟨zero,aNine,low | high⟩ | ⟨one,low | high⟩
    · exact Or.inl ⟨zero,by omega,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,by omega,aNine⟩
    · exact Or.inr (Or.inl ⟨zero,by omega,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,by omega,aNine⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨one,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,by omega,by omega,by omega⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨one,by omega,by omega,by omega,by omega,
        by omega,by omega,by omega,by omega,by omega,by omega⟩))
  have fSelected : F 4=11+5*gamma := by
    rcases profiles with first | second | third | fourth <;> omega
  have nextOrdinary :
      carry F 5=1 ∧ carry E 5=gamma ∧ carry D 5=0 ∧ carry C 5=1 ∧
      carry B 5=carry F (M-5) ∧ carry A (V-5)+gamma=1 ∧
      carry H 5=gamma := by
    rcases profiles with first | second | third | fourth <;>
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega,by omega⟩
  have bNineAlias : B 4=9 → carry B (M-5)=1 := by
    intro nine
    rcases bSelected with low | high <;> omega

  change gamma≤1 ∧ F 4=11+5*gamma ∧ carry F 5=1 ∧ carry E 5=gamma ∧ carry D 5=0 ∧
    ((gamma=0 ∧ carry F (M-5)=0 ∧ E 4=2 ∧
       carry E (M-5)=0 ∧ carry D (M-5)=0 ∧ carry C (M-5)=1) ∨
     (gamma=0 ∧ carry F (M-5)=1 ∧ E 4=3 ∧
       carry E (M-5)=0 ∧ carry D (M-5)=1 ∧ carry C (M-5)=0) ∨
     (gamma=1 ∧ carry F (M-5)=0 ∧ E 4=12 ∧
       carry E (M-5)=1 ∧ carry D (M-5)=1 ∧ carry C (M-5)=0) ∨
     (gamma=1 ∧ carry F (M-5)=1 ∧ E 4=13 ∧
       carry E (M-5)=0 ∧ carry D (M-5)=1 ∧ carry C (M-5)=1))
  refine ⟨gammaBit,fSelected,nextOrdinary.1,nextOrdinary.2.1,nextOrdinary.2.2.1,?_⟩
  rcases profiles with first | second | third | fourth
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

def C14SeventeenLateOneSixthAt
    (u Jc : Nat) (w c : Nat → Nat) : Prop :=
  let r := u-17
  let U := ActualColumns (r-3)
  let T := ActualColumns (r-2)
  let S := ActualColumns (r-1)
  let R := ActualColumns r
  let Q := ActualColumns (u-16)
  let P := ActualColumns (u-15)
  let G := ActualColumns (u-14)
  let F := ActualColumns (u-13)
  let E := ActualColumns (u-12)
  let D := ActualColumns (u-11)
  let H := ActualColumns (u-7)
  let W := ActualWidth (r-3)
  let L := ActualWidth (r-1)
  let K := ActualWidth r
  let N := ActualWidth (u-15)
  let J := ActualWidth (u-14)
  let M := ActualWidth (u-9)
  let Wc := columnSum w W
  let Cc := columnSum c Jc
  carry H (ActualWidth (u-7)-3)=1 ∧
  U 4=5 ∧ T 4=13 ∧ S 4=8 ∧ R 4=12 ∧ Q 4=4 ∧
  P 4=10 ∧ G 4=8 ∧ F 4=16 ∧
  T 5=9 ∧ S 5=0 ∧ R 5=8 ∧ Q 5=17 ∧ P 5=14 ∧
  G 5=6 ∧ F 5=14 ∧ E 5=9 ∧ D 5=9 ∧
  carry T (L-6)=1 ∧ carry R (K-6)=0 ∧ carry Q (N-6)=0 ∧
  carry P (N-5)=1 ∧ carry G (J-5)=0 ∧
  carry F (M-5)=1 ∧ carry F (M-6)=0 ∧
  carry E (M-5)=0 ∧ carry E (M-6)=0 ∧
  carry D (M-5)=1 ∧ carry D (M-6)=1 ∧
  Wc 4=12 ∧ carry Wc 5=1 ∧ carry Wc (W-5)=1 ∧
  (Cc 3=3 ∨ Cc 3=12) ∧
  ((Cc 4=9 ∧ Cc 3=3 ∧ carry Cc 5=0 ∧
      carry Cc (Jc-4)=0 ∧ carry Cc (Jc-5)=0 ∧
      extended Cc Jc (Jc-5)=9) ∨
   (Cc 4=18 ∧ carry Cc 5=1 ∧ carry Cc (Jc-4)=1 ∧
      extended Cc Jc (Jc-5)=8+carry Cc (Jc-5))) ∧
  ((U 5=4 ∧ carry U (W-5)=0 ∧ Wc 5=11 ∧ carry Wc (W-6)=1 ∧
      ((Cc 5=2 ∧ carry Cc (Jc-5)=0) ∨
       (Cc 4=18 ∧ Cc 5=11 ∧ carry Cc (Jc-5)=1))) ∨
   (U 5=13 ∧ carry U (W-5)=1 ∧ Wc 5=16 ∧ carry Wc (W-6)=0 ∧
      ((Cc 5=7 ∧ carry Cc (Jc-5)=0) ∨
       (Cc 4=18 ∧ Cc 5=16 ∧ carry Cc (Jc-5)=1))))

private theorem actual_seventeen_late_one_sixth
    (u Jc : Nat) (v w c : Nat → Nat)
    (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (rows : C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) Jc v w c)
    (columns : ∀ j, j<ActualWidth ((u-17)-3) →
      columnSum v (ActualWidth ((u-17)-3)) j=ActualColumns ((u-17)-3) j)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (fifth : C14FourthFifthAt (ActualWidth ((u-17)-3)) Jc
      (columnSum v (ActualWidth ((u-17)-3)))
      (columnSum w (ActualWidth ((u-17)-3))) (columnSum c Jc))
    (forward : C14SeventeenLateOneFifthAt u) :
    C14SeventeenLateOneSixthAt u Jc w c := by
  let r := u-17
  let U := ActualColumns (r-3)
  let T := ActualColumns (r-2)
  let S := ActualColumns (r-1)
  let R := ActualColumns r
  let Q := ActualColumns (u-16)
  let P := ActualColumns (u-15)
  let G := ActualColumns (u-14)
  let F := ActualColumns (u-13)
  let E := ActualColumns (u-12)
  let D := ActualColumns (u-11)
  let C := ActualColumns (u-10)
  let H := ActualColumns (u-7)
  let W := ActualWidth (r-3)
  let L := ActualWidth (r-1)
  let K := ActualWidth r
  let N := ActualWidth (u-15)
  let J := ActualWidth (u-14)
  let M := ActualWidth (u-9)
  let V := ActualWidth (u-7)
  let gamma := carry H (V-3)
  let Wc := columnSum w W
  let Cc := columnSum c Jc
  change Q 1=14 at alphaFourteen
  change U 3=17 at seventeen
  have data := forward
  dsimp only [C14SeventeenLateOneFifthAt] at data
  obtain ⟨uRoom,uWidth,sWidth,rWidth,pWidth,gWidth,
    _uUpper,uTEquation,_tLower,_tUpper,_sLower,_sUpper,_rLower,_rUpper,
    rRefFour,qRefFour,lambdaZero,fFourth,betaOne,gammaBit,
    uOrdFour,uRefFour,tOrdFour,tRefFour,sOrdFour,rOrdFour,qOrdFour,
    pOrdFour,gOrdFour,tEmitFive,sEmitFive,rEmitFive,qEmitFive,pEmitFive,gEmitFive,
    tOrdFive,tRefFive,sOrdFive,sRefFive,sDelayFive,rOrdFive,rRefFive,
    qOrdFive,qRefFive,pOrdFive,pRefFive,pDelayFive,gOrdFive,gRefFive,gDelayFive,
    fFifth,seven⟩ := data
  change 8≤W at uRoom
  change W+1=L at uWidth
  change L+1=K at sWidth
  change K=N at rWidth
  change N+1=J at pWidth
  change J+1=M at gWidth
  change T 4=U 4+8 at uTEquation
  change F 3=8 at fFourth
  change carry H (V-2)=1 at betaOne
  change gamma≤1 at gammaBit
  change F 4=11+5*gamma at fFifth
  have fLower : 9≤F 4 := by omega
  have old := actual_old_eight_fifth u held secondOne previous epsilonZero
    fFourth betaOne fLower
  dsimp only [OldEightFifthAt] at old
  obtain ⟨_gammaBit,_fFifth,fOrdFive,eOrdFive,dOrdFive,oldProfiles⟩ := old
  change carry F 5=1 at fOrdFive
  change carry E 5=gamma at eOrdFive
  change carry D 5=0 at dOrdFive

  have fourteen : TwoSevenSevenFourteenAt r :=
    (held.2 secondOne previous epsilonZero).2 alphaFourteen
  have ports := fourteen.2.1
  dsimp only [ElevenFiveFourteenPortsAt] at ports
  rw [show r-1-1=r-2 by omega,show r-1-2=r-3 by omega] at ports
  obtain ⟨_sRoom,_tWidth,_uRoom,_uWidth,tAd,tFlat,tMap,
    _tHead,_tOrdOne,_tRefOne,_tSecond,_tOrdTwo,_tRefTwo,
    _tThird,_tOrdThree,_tRefThree,uAd,uGrow,uMap,_tail⟩ := ports
  change Admissible L T at tAd
  change carry T L=0 at tFlat
  change (∀ j, nextColumns T L j=S j) at tMap
  change Admissible W U at uAd
  change carry U W=1 at uGrow
  change (∀ j, nextColumns U W j=T j) at uMap
  have growing := fourteen.1.1
  dsimp only [TwoSevenSevenGrowingAt] at growing
  obtain ⟨_rRoom,_sRoom,_sWidth,sAd,sGrow,sMap,_tail⟩ := growing
  change Admissible L S at sAd
  change carry S L=1 at sGrow
  change (∀ j, nextColumns S L j=R j) at sMap
  have history := held.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroFourHistoryPortsAt] at history
  obtain ⟨rAd,rMap,_qModes,rModes⟩ := history
  change Admissible K R at rAd
  change (∀ j, nextColumns R K j=Q j) at rMap
  have rFlat : carry R K=0 := by
    rcases rModes with flat | grown
    · exact flat.1
    · omega
  have qData := held.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroFlatFourPortsAt] at qData
  obtain ⟨_nRoom,_qWidth,qAd,qFlat,qMap,_tail⟩ := qData
  change Admissible N Q at qAd
  change carry Q N=0 at qFlat
  change (∀ j, nextColumns Q N j=P j) at qMap
  have pData := held.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroNinePortsAt] at pData
  obtain ⟨_pRoom,_pWidth,pAd,pGrow,pMap,_tail⟩ := pData
  change Admissible N P at pAd
  change carry P N=1 at pGrow
  change (∀ j, nextColumns P N j=G j) at pMap
  have zeroData := held.1.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroPortsAt] at zeroData
  obtain ⟨room,_zetaZero,_dWidth,dAd,dFlat,dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,_dOrdThree,_dRefThree,
    _eWidth,eAd,eFlat,eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,_eOrdThree,_eRefThree,
    _fWidth,fAd,fFlat,fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,_fRefThree,
    _gRoom,_gWidth,gAd,gGrow,gMap,_tail⟩ := zeroData
  change Admissible M D at dAd
  change carry D M=0 at dFlat
  change (∀ j, nextColumns D M j=C j) at dMap
  change Admissible M E at eAd
  change carry E M=0 at eFlat
  change (∀ j, nextColumns E M j=D j) at eMap
  change Admissible M F at fAd
  change carry F M=0 at fFlat
  change (∀ j, nextColumns F M j=E j) at fMap
  change Admissible J G at gAd
  change carry G J=1 at gGrow
  change (∀ j, nextColumns G J j=F j) at gMap

  have uFive := actual_grow_cell U W 4 (T 4) uAd (by omega) uGrow (uMap 4)
  have uSix := actual_grow_cell U W 5 (T 5) uAd (by omega) uGrow (uMap 5)
  have tSix := actual_flat_cell T L 5 (S 5) tAd (by omega) tFlat (tMap 5)
  have sSix := actual_grow_cell S L 5 (R 5) sAd (by omega) sGrow (sMap 5)
  have rSix := actual_flat_cell R K 5 (Q 5) rAd (by omega) rFlat (rMap 5)
  have qSix := actual_flat_cell Q N 5 (P 5) qAd (by omega) qFlat (qMap 5)
  have pSix := actual_grow_cell P N 5 (G 5) pAd (by omega) pGrow (pMap 5)
  have gSix := actual_grow_cell G J 5 (F 5) gAd (by omega) gGrow (gMap 5)
  have fSix := actual_flat_cell F M 5 (E 5) fAd (by omega) fFlat (fMap 5)
  have eSix := actual_flat_cell E M 5 (D 5) eAd (by omega) eFlat (eMap 5)
  have dSix := actual_flat_cell D M 5 (C 5) dAd (by omega) dFlat (dMap 5)
  rcases uFive with ⟨_u4Bound,_u4Lo,_u4Hi,_u5Lo,u5Bit,
    uOrdFive,uRefFive,uDelayFive,_uEmitFive⟩
  rcases uSix with ⟨uBound,_uLo,uBit,_uLoNext,uNext,
    _uOrdSix,uRefSix,_uDelaySix,uEmitSix⟩
  rcases tSix with ⟨tBound,_tLo,tBit,_tLoNext,tNext,
    _tOrdSix,tRefSix,tEmitSix⟩
  rcases sSix with ⟨sBound,_sLo,sBit,_sLoNext,sNext,
    _sOrdSix,sRefSix,_sDelaySix,sEmitSix⟩
  rcases rSix with ⟨rBound,_rLo,rBit,_rLoNext,rNext,
    _rOrdSix,rRefSix,rEmitSix⟩
  rcases qSix with ⟨qBound,_qLo,qBit,_qLoNext,qNext,
    _qOrdSix,qRefSix,qEmitSix⟩
  rcases pSix with ⟨pBound,_pLo,pBit,_pLoNext,pNext,
    _pOrdSix,pRefSix,_pDelaySix,pEmitSix⟩
  rcases gSix with ⟨gBound,_gLo,gBit,_gLoNext,gNext,
    _gOrdSix,gRefSix,_gDelaySix,gEmitSix⟩
  rcases fSix with ⟨fBound,_fLo,fBit,_fLoNext,fNext,
    _fOrdSix,fRefSix,fEmitSix⟩
  rcases eSix with ⟨eBound,_eLo,eBit,_eLoNext,eNext,
    _eOrdSix,eRefSix,eEmitSix⟩
  rcases dSix with ⟨dBound,_dLo,dBit,_dLoNext,dNext,
    _dOrdSix,dRefSix,dEmitSix⟩

  have cHistory := held.1.1.1.1.1.1.2 secondOne previous
  dsimp only [EightPredecessorPortsAt] at cHistory
  obtain ⟨_cWidth,cAd,_tail⟩ := cHistory
  change Admissible M C at cAd
  have cCuts := folded_carry_transition C M 5 (by omega) cAd.2.2.2.1
  have cIndex : M-1-5=M-6 := by omega
  rw [cIndex] at cCuts
  have cRefSix := cCuts.2
  have cNext := carry_bounded C M cAd.2.2.1 (M-6) (by omega)

  have zeroSmallImpossible : gamma=0 → F 5=7 ∨ F 5=8 → False := by
    intro zero small
    rcases oldProfiles with first | second | third | fourth <;> omega
  have oneNineSixteenImpossible : gamma=1 → F 5=9 ∨ F 5=16 → False := by
    intro one prohibited
    rcases oldProfiles with first | second | third | fourth <;>
      rcases prohibited with nine | sixteen <;> omega

  /- No neutral alias is removed by its label alone.
     Each rejected branch below supplies its SAME next reflected equation. -/
  have two :
      (gamma=1 ∧ T 4=13 ∧ S 4=8 ∧ R 4=12 ∧ Q 4=4 ∧
        P 4=10 ∧ G 4=8 ∧ F 4=16) ∨
      (gamma=1 ∧ T 4=12 ∧ S 4=5 ∧ R 4=9 ∧ Q 4=9 ∧
        P 4=9 ∧ G 4=17 ∧ F 4=16) := by
    dsimp only [C14SeventeenLateOneFifthProfilesAt] at seven
    rcases seven with first | second | third | fourth | fifthMode | sixth | seventh
    · have sInlet : carry S (L-5)=0 ∧ extended S L (L-5)=7 := by omega
      have rInlet : carry R 5=1 ∧ carry R (K-5)=0 := by omega
      have qInlet : carry Q 5=0 ∧ carry Q (N-5)=0 := by omega
      have rNine : R 5=9 ∧ Q 5=9 ∧ carry R (K-6)=0 := by omega
      have pEighteen : P 5=18 ∧ carry Q (N-6)=0 := by omega
      have gFourteen : G 5=14 := by omega
      have fEight : F 5=8 := by omega
      exact False.elim (zeroSmallImpossible (by omega) (Or.inr fEight))
    · have sInlet : carry S (L-5)=0 ∧ extended S L (L-5)=9 := by omega
      have rInlet : carry R 5=1 ∧ carry R (K-5)=0 := by omega
      have qInlet : carry Q 5=0 ∧ carry Q (N-5)=1 := by omega
      have rNine : R 5=9 ∧ Q 5=9 ∧ carry R (K-6)=0 := by omega
      have pNine : P 5=9 ∧ carry Q (N-6)=1 := by omega
      have gWindow : G 5=4 ∨ G 5=5 := by omega
      have fWindow : F 5=7 ∨ F 5=8 := by omega
      exact False.elim (zeroSmallImpossible (by omega) fWindow)
    · have sInlet : carry S (L-5)=0 ∧ extended S L (L-5)=6 := by omega
      have rInlet : carry R 5=1 ∧ carry R (K-5)=0 := by omega
      have qInlet : carry Q 5=0 ∧ carry Q (N-5)=0 := by omega
      have rNine : R 5=9 ∧ Q 5=9 ∧ carry R (K-6)=0 := by omega
      have pEighteen : P 5=18 ∧ carry Q (N-6)=0 := by omega
      have gTen : G 5=10 := by omega
      have fNine : F 5=9 := by omega
      exact False.elim (oneNineSixteenImpossible (by omega) (Or.inl fNine))
    · exact Or.inl (by omega)
    · have sInlet : carry S (L-5)=0 ∧ extended S L (L-5)=8 := by omega
      have rInlet : carry R 5=1 ∧ carry R (K-5)=0 := by omega
      have qInlet : carry Q 5=0 ∧ carry Q (N-5)=0 := by omega
      have rNine : R 5=9 ∧ Q 5=9 ∧ carry R (K-6)=0 := by omega
      have pEighteen : P 5=18 ∧ carry Q (N-6)=0 := by omega
      have pAlias : carry P (N-5)=1 ∧ extended P N (N-5)=0 := by omega
      have gEight : G 5=8 := by omega
      have fSixteen : F 5=16 := by omega
      exact False.elim (oneNineSixteenImpossible (by omega) (Or.inr fSixteen))
    · exact Or.inr (by omega)
    · have sAlias : carry S (L-4)=1 ∧ carry S (L-5)=1 ∧
          extended S L (L-5)=0 := by omega
      have rInlet : carry R 5=1 ∧ carry R (K-5)=1 := by omega
      have qInlet : carry Q 5=1 ∧ carry Q (N-5)=0 := by omega
      have pAlias : carry P (N-5)=1 ∧ extended P N (N-5)=0 := by omega
      have rNine : R 5=9 ∧ S 5=9 ∧ carry S (L-6)=1 := by omega
      have qZero : Q 5=0 := by omega
      have impossible : P 5≤2 ∧ 9≤P 5 := by omega
      omega

  /- The second surviving local profile still has to satisfy the SAME
     canonical C14 rows. Both original C fourth3/12 modes are retained. -/
  have sourceRoom := fifth.sourceRoom
  have sourceWidth := rows.width
  change Jc+1=W at sourceWidth
  have wcAd : Admissible W Wc :=
    NormalizationBridge.canonical_admissible _ _ _ rows.wCanonical
  have ccAd : Admissible Jc Cc :=
    NormalizationBridge.canonical_admissible _ _ _ rows.cCanonical
  have colThree := columns 3 (by omega)
  have colFour := columns 4 (by omega)
  have colFive := columns 5 (by omega)
  change columnSum v W 3=U 3 at colThree
  change columnSum v W 4=U 4 at colFour
  change columnSum v W 5=U 5 at colFive
  have wcMapFive : nextColumns Wc W 5=U 5 :=
    (rows.wMap.columns 5 (by omega)).trans colFive
  have wcSix := actual_flat_cell Wc W 5 (U 5) wcAd
    (by omega) rows.wFlat wcMapFive
  have ccSix := actual_grow_cell Cc Jc 5 (Wc 5) ccAd
    (by omega) rows.cGrow (rows.cMap.columns 5 (by omega))
  rcases wcSix with ⟨wcBound,_wcLo,wcBit,_wcLoNext,wcNext,
    _wcOrdSix,wcRefSix,wcEmitSix⟩
  rcases ccSix with ⟨ccBound,_ccLo,ccBit,_ccLoNext,ccNext,
    _ccOrdSix,ccRefSix,_ccDelaySix,ccEmitSix⟩
  have ccFourBound := ccAd.2.2.1 4 (by omega)
  have ccFourBit := carry_bounded Cc Jc ccAd.2.2.1 (Jc-4) (by omega)
  have modes := fifth.fourthModes
  dsimp only [C14FourthModes] at modes
  have wcRefFour : carry Wc (W-4)=1 := by
    rcases modes with eight | low | high | lowEighteen | highEighteen <;> omega
  have sourceModes :
      (Cc 3=3 ∧ carry Cc 4=0 ∧
        extended Cc Jc (Jc-4)=3+carry Cc (Jc-4)) ∨
      (Cc 3=12 ∧ carry Cc 4=1 ∧
        extended Cc Jc (Jc-4)=2+carry Cc (Jc-4)) := by
    rcases modes with eight | low | high | lowEighteen | highEighteen <;> omega
  obtain ⟨ccOrdFive,ccRefFive,ccDelayFive,wcSourceFive⟩ := fifth.sourceFifth
  obtain ⟨wcOrdFive,wcRefFive,wcTargetFive⟩ := fifth.middleFifth
  change carry Cc 5=(Cc 4+carry Cc 4)/10 at ccOrdFive
  change carry Cc (Jc-4)=(Cc 4+carry Cc (Jc-5))/10 at ccRefFive
  change extended Cc Jc (Jc-5)=(Cc 4+carry Cc (Jc-5))%10 at ccDelayFive
  change Wc 4=(Cc 4+carry Cc 4)%10+extended Cc Jc (Jc-4) at wcSourceFive
  change carry Wc 5=Wc 4/10 at wcOrdFive
  change carry Wc (W-4)=(Wc 4+carry Wc (W-5))/10 at wcRefFive
  have wcTarget : U 4=Wc 4%10+(Wc 4+carry Wc (W-5))%10 := by omega

  have selected :
      gamma=1 ∧ T 4=13 ∧ S 4=8 ∧ R 4=12 ∧ Q 4=4 ∧
        P 4=10 ∧ G 4=8 ∧ F 4=16 := by
    rcases two with first | neutral
    · exact first
    · have uFour : U 4=4 := by omega
      have wcInitial : Wc 4=12 ∧ carry Wc 5=1 ∧ carry Wc (W-5)=0 := by omega
      have ccInitial :
          (Cc 4=9 ∧ carry Cc 5=0 ∧ carry Cc (Jc-5)=0 ∧
            extended Cc Jc (Jc-5)=9) ∨
          (Cc 4=18 ∧ carry Cc 5=1 ∧
            extended Cc Jc (Jc-5)=8+carry Cc (Jc-5)) := by
        rcases sourceModes with low | high <;> omega
      have wcNextModes : Wc 5=8 ∨ Wc 5=9 := by
        rcases ccInitial with low | high <;> omega
      have uNextModes : U 5=9 ∨ U 5=17 ∨ U 5=18 := by omega
      have tHigh : 12≤T 5 := by omega
      have tZero : carry T (L-5)=0 := by omega
      have impossible : T 5≤9 := by omega
      omega

  have one : gamma=1 := selected.1
  have uFiveValue : U 4=5 := by omega
  have sInlet : carry S (L-5)=0 ∧ extended S L (L-5)=8 := by omega
  have rInlet : carry R 5=1 ∧ carry R (K-5)=0 := by omega
  have qInlet : carry Q 5=0 ∧ carry Q (N-5)=1 := by omega
  have rModes : R 5=8 ∨ R 5=9 := by omega
  have oneSmallImpossible : F 5=8 ∨ F 5=9 → False := by
    intro small
    rcases small with eight | nine
    · rcases oldProfiles with first | second | third | fourth <;> omega
    · exact oneNineSixteenImpossible one (Or.inl nine)
  have rEight : R 5=8 := by
    rcases rModes with eight | neutral
    · exact eight
    · have qNine : Q 5=9 ∧ carry R (K-6)=0 := by omega
      have pNine : P 5=9 ∧ carry Q (N-6)=1 := by omega
      have gSmall : G 5=0 ∨ G 5=1 := by omega
      have fSmall : F 5=8 ∨ F 5=9 := by omega
      exact False.elim (oneSmallImpossible fSmall)
  have qModes : Q 5=17 ∨ Q 5=18 := by omega
  have pWindow : 14≤P 5 ∧ P 5≤17 := by omega
  have gWindow : 6≤G 5 ∧ G 5≤9 := by omega
  have fHigh : 14≤F 5 := by omega
  have fForced : F 5=14 ∧ carry F (M-5)=1 ∧ carry F (M-6)=0 ∧
      E 5=9 ∧ carry E (M-5)=0 ∧ carry E (M-6)=0 ∧
      D 5=9 ∧ carry D (M-5)=1 ∧ carry D (M-6)=1 := by
    rcases oldProfiles with first | second | third | fourth <;> omega
  have gSix : G 5=6 ∧ carry G (J-5)=0 := by omega
  have pFourteen : P 5=14 ∧ carry P (N-5)=1 := by omega
  have qSeventeen : Q 5=17 ∧ carry Q (N-6)=0 ∧ carry R (K-6)=0 := by omega
  have sZero : S 5=0 := by omega
  have tNine : T 5=9 ∧ carry T (L-6)=1 := by omega
  have uNext : U 5=4 ∨ U 5=13 := by omega

  have wcInitial : Wc 4=12 ∧ carry Wc 5=1 ∧ carry Wc (W-5)=1 := by omega
  have ccFourth : Cc 3=3 ∨ Cc 3=12 := by rcases sourceModes with low | high <;> omega
  have ccInitial :
      (Cc 4=9 ∧ Cc 3=3 ∧ carry Cc 5=0 ∧
        carry Cc (Jc-4)=0 ∧ carry Cc (Jc-5)=0 ∧
        extended Cc Jc (Jc-5)=9) ∨
      (Cc 4=18 ∧ carry Cc 5=1 ∧ carry Cc (Jc-4)=1 ∧
        extended Cc Jc (Jc-5)=8+carry Cc (Jc-5)) := by
    rcases sourceModes with low | high <;> omega
  have canonicalNext :
      (U 5=4 ∧ carry U (W-5)=0 ∧ Wc 5=11 ∧ carry Wc (W-6)=1 ∧
        ((Cc 5=2 ∧ carry Cc (Jc-5)=0) ∨
         (Cc 4=18 ∧ Cc 5=11 ∧ carry Cc (Jc-5)=1))) ∨
      (U 5=13 ∧ carry U (W-5)=1 ∧ Wc 5=16 ∧ carry Wc (W-6)=0 ∧
        ((Cc 5=7 ∧ carry Cc (Jc-5)=0) ∨
         (Cc 4=18 ∧ Cc 5=16 ∧ carry Cc (Jc-5)=1))) := by
    rcases uNext with lowU | highU
    · left
      have wcEleven : Wc 5=11 ∧ carry Wc (W-6)=1 := by omega
      refine ⟨lowU,by omega,wcEleven.1,wcEleven.2,?_⟩
      rcases ccInitial with lowC | highC <;> omega
    · right
      have wcSixteen : Wc 5=16 ∧ carry Wc (W-6)=0 := by omega
      refine ⟨highU,by omega,wcSixteen.1,wcSixteen.2,?_⟩
      rcases ccInitial with lowC | highC <;> omega
  change gamma=1 ∧
    U 4=5 ∧ T 4=13 ∧ S 4=8 ∧ R 4=12 ∧ Q 4=4 ∧
    P 4=10 ∧ G 4=8 ∧ F 4=16 ∧
    T 5=9 ∧ S 5=0 ∧ R 5=8 ∧ Q 5=17 ∧ P 5=14 ∧
    G 5=6 ∧ F 5=14 ∧ E 5=9 ∧ D 5=9 ∧
    carry T (L-6)=1 ∧ carry R (K-6)=0 ∧ carry Q (N-6)=0 ∧
    carry P (N-5)=1 ∧ carry G (J-5)=0 ∧
    carry F (M-5)=1 ∧ carry F (M-6)=0 ∧
    carry E (M-5)=0 ∧ carry E (M-6)=0 ∧
    carry D (M-5)=1 ∧ carry D (M-6)=1 ∧
    Wc 4=12 ∧ carry Wc 5=1 ∧ carry Wc (W-5)=1 ∧
    (Cc 3=3 ∨ Cc 3=12) ∧
    ((Cc 4=9 ∧ Cc 3=3 ∧ carry Cc 5=0 ∧
        carry Cc (Jc-4)=0 ∧ carry Cc (Jc-5)=0 ∧
        extended Cc Jc (Jc-5)=9) ∨
     (Cc 4=18 ∧ carry Cc 5=1 ∧ carry Cc (Jc-4)=1 ∧
        extended Cc Jc (Jc-5)=8+carry Cc (Jc-5))) ∧
    ((U 5=4 ∧ carry U (W-5)=0 ∧ Wc 5=11 ∧ carry Wc (W-6)=1 ∧
        ((Cc 5=2 ∧ carry Cc (Jc-5)=0) ∨
         (Cc 4=18 ∧ Cc 5=11 ∧ carry Cc (Jc-5)=1))) ∨
     (U 5=13 ∧ carry U (W-5)=1 ∧ Wc 5=16 ∧ carry Wc (W-6)=0 ∧
        ((Cc 5=7 ∧ carry Cc (Jc-5)=0) ∨
         (Cc 4=18 ∧ Cc 5=16 ∧ carry Cc (Jc-5)=1))))
  refine ⟨one,uFiveValue,?_,?_,?_,?_,?_,?_,?_,
    tNine.1,sZero,rEight,qSeventeen.1,pFourteen.1,gSix.1,fForced.1,
    ?_,?_,tNine.2,qSeventeen.2.2,qSeventeen.2.1,pFourteen.2,gSix.2,
    ?_,?_,?_,?_,?_,?_,wcInitial.1,wcInitial.2.1,wcInitial.2.2,
    ccFourth,ccInitial,canonicalNext⟩ <;> omega

theorem same_supplied_c14_seventeen_late_one_sixth
    (u Jc : Nat) (v w c : Nat → Nat)
    (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (rows : C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) Jc v w c)
    (columns : ∀ j, j<ActualWidth ((u-17)-3) →
      columnSum v (ActualWidth ((u-17)-3)) j=ActualColumns ((u-17)-3) j)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiOne : carry (ActualColumns ((u-17)-2))
      (ActualWidth ((u-17)-1)-4)=1) :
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
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)) ∧
    (((C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) Jc v w c) ∧
      C14FourthFifthAt (ActualWidth ((u-17)-3)) Jc
        (columnSum v (ActualWidth ((u-17)-3)))
        (columnSum w (ActualWidth ((u-17)-3))) (columnSum c Jc)) ∧
      ActualWidth ((u-17)-3)=ActualWidth ((u-17)-3) ∧
      ActualColumns ((u-17)-3) 4≤9) ∧
    C14SeventeenLateOneFifthAt u) ∧ C14SeventeenLateOneSixthAt u Jc w c := by
  have whole := same_supplied_c14_seventeen_late_one_fifth u Jc v w c
    held secondOne previous epsilonZero alphaFourteen rows columns zero
    seventeen xiOne
  have refined := actual_seventeen_late_one_sixth u Jc v w c held secondOne
    previous epsilonZero alphaFourteen rows columns seventeen
    whole.2.1.1.2 whole.2.2
  exact ⟨whole,refined⟩

theorem actual_old_eight_fifth_ports
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fFourth : ActualColumns (u-13) 3=8)
    (betaOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)
    (fLower : 9≤ActualColumns (u-13) 4) :
    (let H := ActualColumns (u-7)
     let E := ActualColumns (u-12)
     let D := ActualColumns (u-11)
     let C := ActualColumns (u-10)
     let F := ActualColumns (u-13)
     let M := ActualWidth (u-9)
     let gamma := carry H (ActualWidth (u-7)-3)
     gamma≤1 ∧ F 4=11+5*gamma ∧ carry F 5=1 ∧ carry E 5=gamma ∧ carry D 5=0 ∧
       ((gamma=0 ∧ carry F (M-5)=0 ∧ E 4=2 ∧
          carry E (M-5)=0 ∧ carry D (M-5)=0 ∧ carry C (M-5)=1) ∨
        (gamma=0 ∧ carry F (M-5)=1 ∧ E 4=3 ∧
          carry E (M-5)=0 ∧ carry D (M-5)=1 ∧ carry C (M-5)=0) ∨
        (gamma=1 ∧ carry F (M-5)=0 ∧ E 4=12 ∧
          carry E (M-5)=1 ∧ carry D (M-5)=1 ∧ carry C (M-5)=0) ∨
        (gamma=1 ∧ carry F (M-5)=1 ∧ E 4=13 ∧
          carry E (M-5)=0 ∧ carry D (M-5)=1 ∧ carry C (M-5)=1))) := by
  exact actual_old_eight_fifth u held secondOne previous epsilonZero
    fFourth betaOne fLower

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneNext
