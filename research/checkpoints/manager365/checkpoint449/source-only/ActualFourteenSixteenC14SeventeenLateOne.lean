import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenD8
import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenOlderOne
import P196.Direct196Nongrowth.ActualFourteenSixteenC14EighteenNextCut

/- SOURCE_ONLY_UNCOMPILED.
The SAME A17/xi1 supplied C14 rows constrain the actual T/S/R fifth cells.
The generic SeventeenD8 fifth bound has no xi0 or D8 hypothesis.
The four physical-cell helpers and the internal old F8 transport below reuse
the exact ff052 proof segments, with their original defining owners retained.
No C14EightForwardAt is inferred from F fourth8. No original17 wrapper,
new canonical choice, time/width/carry premise, search or native execution. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOne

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


private theorem supplied_seventeen_fifth_gap
    (s K J : Nat) (v w c : Nat → Nat)
    (rows : C14SuppliedRows s K J v w c)
    (fifth : C14FourthFifthAt K J
      (columnSum v K) (columnSum w K) (columnSum c J))
    (seventeen : columnSum v K 3=17)
    (upper : columnSum v K 4≤9) :
    columnSum v K 4≤7 ∨ columnSum v K 4=9 := by
  have wAd := NormalizationBridge.canonical_admissible _ _ _ rows.wCanonical
  have cAd := NormalizationBridge.canonical_admissible _ _ _ rows.cCanonical
  have wBit := carry_bounded (columnSum w K) K wAd.2.2.1 (K-5) (by omega)
  have cBit := carry_bounded (columnSum c J) J cAd.2.2.1 (J-4) (by omega)
  have source := fifth.sourceFifth
  have middle := fifth.middleFifth
  have modes := fifth.fourthModes
  dsimp only [C14FourthModes] at modes
  rcases modes with eight | first | second | third | fourth <;> omega

private def OldEightFifthAt (u : Nat) : Prop :=
  let H := ActualColumns (u-7)
  let E := ActualColumns (u-12)
  let D := ActualColumns (u-11)
  let F := ActualColumns (u-13)
  let M := ActualWidth (u-9)
  let gamma := carry H (ActualWidth (u-7)-3)
  gamma≤1 ∧ F 4=11+5*gamma ∧ carry F 5=1 ∧ carry E 5=gamma ∧
    ((gamma=0 ∧ carry F (M-5)=0 ∧ E 4=2 ∧
       carry E (M-5)=0 ∧ carry D (M-5)=0) ∨
     (gamma=0 ∧ carry F (M-5)=1 ∧ E 4=3 ∧
       carry E (M-5)=0 ∧ carry D (M-5)=1) ∨
     (gamma=1 ∧ carry F (M-5)=0 ∧ E 4=12 ∧
       carry E (M-5)=1 ∧ carry D (M-5)=1) ∨
     (gamma=1 ∧ carry F (M-5)=1 ∧ E 4=13 ∧
       carry E (M-5)=0 ∧ carry D (M-5)=1))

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

  change gamma≤1 ∧ F 4=11+5*gamma ∧ carry F 5=1 ∧ carry E 5=gamma ∧
    ((gamma=0 ∧ carry F (M-5)=0 ∧ E 4=2 ∧
       carry E (M-5)=0 ∧ carry D (M-5)=0) ∨
     (gamma=0 ∧ carry F (M-5)=1 ∧ E 4=3 ∧
       carry E (M-5)=0 ∧ carry D (M-5)=1) ∨
     (gamma=1 ∧ carry F (M-5)=0 ∧ E 4=12 ∧
       carry E (M-5)=1 ∧ carry D (M-5)=1) ∨
     (gamma=1 ∧ carry F (M-5)=1 ∧ E 4=13 ∧
       carry E (M-5)=0 ∧ carry D (M-5)=1))
  refine ⟨gammaBit,fSelected,nextOrdinary.1,nextOrdinary.2.1,?_⟩
  rcases profiles with first | second | third | fourth
  · exact Or.inl (by omega)
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (by omega)))

def C14SeventeenLateOneFifthProfilesAt (u : Nat) : Prop :=
  let r := u-17
  let T := ActualColumns (r-2)
  let S := ActualColumns (r-1)
  let R := ActualColumns r
  let Q := ActualColumns (u-16)
  let P := ActualColumns (u-15)
  let G := ActualColumns (u-14)
  let F := ActualColumns (u-13)
  let gamma := carry (ActualColumns (u-7)) (ActualWidth (u-7)-3)
    (gamma=0 ∧ T 4=13 ∧ S 4=7 ∧ R 4=11 ∧ Q 4=2 ∧
      P 4=5 ∧ G 4=12 ∧ F 4=11) ∨
    (gamma=0 ∧ T 4=14 ∧ S 4=9 ∧ R 4=13 ∧ Q 4=6 ∧
      P 4=14 ∧ G 4=12 ∧ F 4=11) ∨
    (gamma=1 ∧ T 4=12 ∧ S 4=6 ∧ R 4=10 ∧ Q 4=0 ∧
      P 4=1 ∧ G 4=8 ∧ F 4=16) ∨
    (gamma=1 ∧ T 4=13 ∧ S 4=8 ∧ R 4=12 ∧ Q 4=4 ∧
      P 4=10 ∧ G 4=8 ∧ F 4=16) ∨
    (gamma=1 ∧ T 4=13 ∧ S 4=8 ∧ R 4=12 ∧ Q 4=4 ∧
      P 4=9 ∧ G 4=17 ∧ F 4=16) ∨
    (gamma=1 ∧ T 4=12 ∧ S 4=5 ∧ R 4=9 ∧ Q 4=9 ∧
      P 4=9 ∧ G 4=17 ∧ F 4=16) ∨
    (gamma=1 ∧ T 4=14 ∧ S 4=9 ∧ R 4=14 ∧ Q 4=9 ∧
      P 4=9 ∧ G 4=17 ∧ F 4=16)

def C14SeventeenLateOneFifthAt (u : Nat) : Prop :=
  let r := u-17
  let U := ActualColumns (r-3)
  let T := ActualColumns (r-2)
  let S := ActualColumns (r-1)
  let R := ActualColumns r
  let Q := ActualColumns (u-16)
  let P := ActualColumns (u-15)
  let G := ActualColumns (u-14)
  let F := ActualColumns (u-13)
  let H := ActualColumns (u-7)
  let W := ActualWidth (r-3)
  let L := ActualWidth (r-1)
  let K := ActualWidth r
  let N := ActualWidth (u-15)
  let J := ActualWidth (u-14)
  let M := ActualWidth (u-9)
  let gamma := carry H (ActualWidth (u-7)-3)
  8≤W ∧ W+1=L ∧ L+1=K ∧ K=N ∧ N+1=J ∧ J+1=M ∧
  U 4≤7 ∧ T 4=U 4+8 ∧ 12≤T 4 ∧ T 4≤14 ∧
  5≤S 4 ∧ S 4≤9 ∧ 9≤R 4 ∧ R 4≤14 ∧
  carry R (K-4)=1 ∧ carry Q (N-4)=0 ∧ carry P (N-3)=0 ∧
  F 3=8 ∧ carry H (ActualWidth (u-7)-2)=1 ∧ gamma≤1 ∧
  carry U 4=1 ∧ carry U (W-4)=0 ∧
  carry T 4=1 ∧ carry T (L-4)=1 ∧
  carry S 4=0 ∧ carry R 4=0 ∧ carry Q 4=1 ∧
  carry P 4=0 ∧ carry G 4=0 ∧
  S 4=(T 4+1)%10+(T 4+carry T (L-5))%10 ∧
  R 4=S 4%10+4+carry S (L-4) ∧
  Q 4=R 4%10+(R 4+carry R (K-5))%10 ∧
  P 4=(Q 4+1)%10+(Q 4+carry Q (N-5))%10 ∧
  G 4=P 4%10+7+carry P (N-4) ∧
  F 4=G 4%10+8+carry G (J-4) ∧
  carry T 5=(T 4+1)/10 ∧
  1=(T 4+carry T (L-5))/10 ∧
  carry S 5=S 4/10 ∧
  carry S (L-4)=(S 4+carry S (L-5))/10 ∧
  extended S L (L-5)=(S 4+carry S (L-5))%10 ∧
  carry R 5=R 4/10 ∧
  1=(R 4+carry R (K-5))/10 ∧
  carry Q 5=(Q 4+1)/10 ∧
  0=(Q 4+carry Q (N-5))/10 ∧
  carry P 5=P 4/10 ∧
  carry P (N-4)=(P 4+carry P (N-5))/10 ∧
  extended P N (N-5)=(P 4+carry P (N-5))%10 ∧
  carry G 5=G 4/10 ∧
  carry G (J-4)=(G 4+carry G (J-5))/10 ∧
  extended G J (J-5)=(G 4+carry G (J-5))%10 ∧
  F 4=11+5*gamma ∧ C14SeventeenLateOneFifthProfilesAt u

private theorem actual_seventeen_late_one_fifth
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
      (ActualWidth ((u-17)-1)-4)=1)
    (earlier : EarlierFourthPortsAt u)
    (high : C14HighForwardCutsAt u)
    (fifth : C14FourthFifthAt (ActualWidth ((u-17)-3)) Jc
      (columnSum v (ActualWidth ((u-17)-3)))
      (columnSum w (ActualWidth ((u-17)-3))) (columnSum c Jc))
    (fifthUpper : ActualColumns ((u-17)-3) 4≤9) :
    C14SeventeenLateOneFifthAt u := by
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
  let B := ActualColumns (u-9)
  let H := ActualColumns (u-7)
  let W := ActualWidth (r-3)
  let L := ActualWidth (r-1)
  let K := ActualWidth r
  let N := ActualWidth (u-15)
  let J := ActualWidth (u-14)
  let M := ActualWidth (u-9)
  let V := ActualWidth (u-7)
  let beta := carry S (L-2)
  let eta := carry S (L-3)
  let delta := carry U (W-2)
  let zeta := carry U (W-3)
  let kappa := carry U (W-4)
  let xi := carry T (L-4)
  let rho := carry R (K-4)
  let sigma := carry Q (N-4)
  let lambda := carry P (N-3)
  let oldBeta := carry H (V-2)
  let gamma := carry H (V-3)
  change beta=0 at zero
  change xi=1 at xiOne
  change U 3=17 at seventeen
  change Q 1=14 at alphaFourteen
  change U 4≤9 at fifthUpper
  have sourceRoom := fifth.sourceRoom
  have suppliedWidth := rows.width
  change Jc+1=W at suppliedWidth
  have uRoom : 8≤W := by omega
  have thirdColumn := columns 3 (by omega)
  have fifthColumn := columns 4 (by omega)
  change columnSum v W 3=U 3 at thirdColumn
  change columnSum v W 4=U 4 at fifthColumn
  have uGap : U 4≤7 ∨ U 4=9 := by
    have supplied := supplied_seventeen_fifth_gap ((u-17)-3) W Jc v w c
      rows fifth (by omega) (by omega)
    omega

  have selected := high
  dsimp only [C14HighForwardCutsAt] at selected
  have highSeventeen := selected.1 seventeen
  obtain ⟨lambdaZero,rFourth,lateModes⟩ := highSeventeen
  change lambda=0 at lambdaZero
  change R 3=5+xi at rFourth
  have selectedLate : sigma=0 ∧ F 3=6+2*rho ∧ oldBeta=1 := by
    rcases lateModes with low | late <;> omega
  obtain ⟨sigmaZero,fRelation,betaOne⟩ := selectedLate

  have fourteen : TwoSevenSevenFourteenAt r :=
    (held.2 secondOne previous epsilonZero).2 alphaFourteen
  have ports := fourteen.2.1
  dsimp only [ElevenFiveFourteenPortsAt] at ports
  rw [show r-1-1=r-2 by omega,show r-1-2=r-3 by omega] at ports
  obtain ⟨sRoom,tWidth,_uRoom,uWidth,tAd,tFlat,tMap,
    _tHead,_tOrdOne,_tRefOne,_tSecond,_tOrdTwo,_tRefTwo,
    _tThird,_tOrdThree,_tRefThree,uAd,uGrow,uMap,_uHead,_uOrdOne,
    _epsilonBound,deltaBound,zetaBound,kappaBound,xiBound,
    _uSecond,_uOrdTwo,_uDelayOne,_uDelayTwo,_uThird,_uOrdThree,
    uDelayThree,tFourth,tOrdFour,tRefFour,uFourth,uOrdFour,
    uRefFour,uDelayFour⟩ := ports
  change 5≤L at sRoom
  change W+1=L at uWidth
  change Admissible L T at tAd
  change carry T L=0 at tFlat
  change (∀ j, nextColumns T L j=S j) at tMap
  change Admissible W U at uAd
  change carry U W=1 at uGrow
  change (∀ j, nextColumns U W j=T j) at uMap
  change delta≤1 at deltaBound
  change zeta≤1 at zetaBound
  change kappa≤1 at kappaBound
  change xi≤1 at xiBound
  change extended U W (W-3)+delta=3+5*beta+zeta at uDelayThree
  change T 3=(U 3+delta)%10+extended U W (W-3) at uFourth
  change carry U 4=(U 3+delta)/10 at uOrdFour
  change zeta=(U 3+kappa)/10 at uRefFour
  change extended U W (W-4)=(U 3+kappa)%10 at uDelayFour
  change carry T 4=(T 3+1)/10 at tOrdFour
  have tEleven : T 3=11 := by omega
  have uOrdOne : carry U 4=1 := by omega
  have tOrdOne : carry T 4=1 := by omega

  have growing := fourteen.1.1
  dsimp only [TwoSevenSevenGrowingAt] at growing
  obtain ⟨_rRoom,_sRoom,sWidth,sAd,sGrow,sMap,_sHead,_sOrdOne,
    _alphaBound,_betaBound,_etaBound,_sSecond,_sOrdTwo,_sOrdThree,
    sOrdFour,_sDelayOne,_sDelayTwo,sRefFourth,sDelayFour,sModes⟩ := growing
  change L+1=K at sWidth
  change Admissible L S at sAd
  change carry S L=1 at sGrow
  change (∀ j, nextColumns S L j=R j) at sMap
  change carry S 4=eta at sOrdFour
  change extended S L (L-4)=(S 3+carry S (L-4))%10 at sDelayFour
  have sRelation : S 3+2=R 3+9*eta := by
    rcases sModes with first | second | third <;> omega
  have boundary := fourteen.2.2.1
  dsimp only [GrowingFourteenFourthAt] at boundary
  obtain ⟨sameEta,_tOrdinary,_balance,_range,_oldHigh⟩ := boundary
  change eta=beta at sameEta
  have sFour : S 3=4 := by omega
  have sOrdZero : carry S 4=0 := by omega
  have sRefBit := carry_bounded S L sAd.2.2.1 (L-4) (by omega)
  have sDelay : extended S L (L-4)=4+carry S (L-4) := by omega

  have history := held.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroFourHistoryPortsAt] at history
  obtain ⟨rAd,rMap,_qModes,rModes⟩ := history
  change Admissible K R at rAd
  change (∀ j, nextColumns R K j=Q j) at rMap
  have rFlatData : carry R K=0 ∧ K=N ∧ carry R 4=0 := by
    rcases rModes with flat | grown
    · rcases flat with ⟨flat,width,_head,_ordOne,_refOne,alternatives⟩
      rcases alternatives with low | highCase
      · omega
      · rcases highCase with ⟨_qFourteen,_rSecond,_rThird,_ordTwo,_ordThree,
          _refTwo,_refThree,_thirdLower,_thirdUpper,ordFour,_tail⟩
        exact ⟨flat,width,ordFour⟩
    · omega
  obtain ⟨rFlat,rWidth,rOrdZero⟩ := rFlatData

  have qData := held.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroFlatFourPortsAt] at qData
  obtain ⟨_nRoom,_qWidth,qAd,qFlat,qMap,_qHead,_qOrdOne,_qRefOne,
    _qRefTwo,_qOrdThree,_qFourth,qModes⟩ := qData
  change Admissible N Q at qAd
  change carry Q N=0 at qFlat
  change (∀ j, nextColumns Q N j=P j) at qMap
  have qOrdOne : carry Q 4=1 := by rcases qModes with low | highCase <;> omega
  have pData := held.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroNinePortsAt] at pData
  obtain ⟨_pRoom,pWidth,pAd,pGrow,pMap,_pHead,_pSecond,_pThird,
    _pOrdOne,_pOrdTwo,_pOrdThree,_pRefOne,_pRefTwo,
    _pDelayOne,_pDelayTwo,_pDelayThree,_gFourth,_pOrdFour,_pRefThree,
    pDelayFour,_fLower,_fUpper,gFourth,gOrdFour,_gRefThree,
    _gRefUpper,pOrdFour,pFourth⟩ := pData
  change N+1=J at pWidth
  change Admissible N P at pAd
  change carry P N=1 at pGrow
  change (∀ j, nextColumns P N j=G j) at pMap
  change extended P N (N-4)=(P 3+carry P (N-4))%10 at pDelayFour
  change G 3=F 3 at gFourth
  change carry G 4=0 at gOrdFour
  change carry P 4=lambda at pOrdFour
  change P 3+1=F 3+9*lambda at pFourth
  have pOrdZero : carry P 4=0 := by omega

  have zeroData := held.1.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroPortsAt] at zeroData
  obtain ⟨room,_zetaZero,_dWidth,dAd,dFlat,dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,_dOrdThree,dRefThree,
    _eWidth,eAd,eFlat,eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,_eOrdThree,eRefThree,
    _fWidth,fAd,fFlat,fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,_fRefThree,
    _gRoom,gWidth,gAd,gGrow,gMap,_gHead,_gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,_gThird,_gOrdThree,_gDelayThree,
    _fFourth,_fFourthUpper,dCell,eCell,fCell,_oldBetaZero,_gammaZero⟩ := zeroData
  change 6≤M at room
  change J+1=M at gWidth
  change Admissible M D at dAd
  change carry D M=0 at dFlat
  change (∀ j, nextColumns D M j=C j) at dMap
  change carry D (M-3)=1 at dRefThree
  change Admissible M E at eAd
  change carry E M=0 at eFlat
  change (∀ j, nextColumns E M j=D j) at eMap
  change carry E (M-3)=oldBeta at eRefThree
  change Admissible M F at fAd
  change carry F M=0 at fFlat
  change (∀ j, nextColumns F M j=E j) at fMap
  change Admissible J G at gAd
  change carry G J=1 at gGrow
  change (∀ j, nextColumns G J j=F j) at gMap
  obtain ⟨_dEmission,_dOrdinary,dReflected⟩ := dCell
  obtain ⟨eEmission,_eOrdinary,_eReflected⟩ := eCell
  obtain ⟨fEmission,fOrdinary,_fReflected⟩ := fCell
  change carry D (M-3)=(D 3+carry D (M-4))/10 at dReflected
  change D 3=E 3%10+(E 3+carry E (M-4))%10 at eEmission
  change E 3=(F 3+1)%10+(F 3+carry F (M-4))%10 at fEmission
  change carry F 4=(F 3+1)/10 at fOrdinary

  have uFive := actual_grow_cell U W 4 (T 4) uAd (by omega) uGrow (uMap 4)
  have tFive := actual_flat_cell T L 4 (S 4) tAd (by omega) tFlat (tMap 4)
  have sFive := actual_grow_cell S L 4 (R 4) sAd (by omega) sGrow (sMap 4)
  have rFive := actual_flat_cell R K 4 (Q 4) rAd (by omega) rFlat (rMap 4)
  have qFive := actual_flat_cell Q N 4 (P 4) qAd (by omega) qFlat (qMap 4)
  have pFive := actual_grow_cell P N 4 (G 4) pAd (by omega) pGrow (pMap 4)
  have gFour := actual_grow_cell G J 3 (F 3) gAd (by omega) gGrow (gMap 3)
  have gFive := actual_grow_cell G J 4 (F 4) gAd (by omega) gGrow (gMap 4)
  rcases uFive with ⟨uBound,_uLo,_uHi,_uLoNext,uNext,
    _uOrdFive,uRefFive,_uDelayFive,uEmitFive⟩
  rcases tFive with ⟨tBound,_tLo,_tHi,_tLoNext,tNext,
    tOrdFive,tRefFive,tEmitFive⟩
  rcases sFive with ⟨sBound,_sLo,_sHi,_sLoNext,sNext,
    sOrdFive,sRefFive,sDelayFive,sEmitFive⟩
  rcases rFive with ⟨rBound,_rLo,rBit,_rLoNext,rNext,
    rOrdFive,rRefFive,rEmitFive⟩
  rcases qFive with ⟨qBound,_qLo,_qHi,_qLoNext,qNext,
    qOrdFive,qRefFive,qEmitFive⟩
  rcases pFive with ⟨pBound,_pLo,pBit,_pLoNext,pNext,
    pOrdFive,pRefFive,pDelayFive,pEmitFive⟩
  rcases gFour with ⟨_gFourthBound,_gFourthLo,_gFourthHi,_gFourthLoNext,
    _gFourthNext,_gOrdFourth,_gRefFourth,gDelayFourth,_gEmitFourth⟩
  rcases gFive with ⟨gBound,_gLo,gBit,_gLoNext,gNext,
    gOrdFive,gRefFive,gDelayFive,gEmitFive⟩

  have uSmall : U 4≤7 := by
    rcases uGap with small | neutral
    · exact small
    · have tSmall : T 4≤8 := by omega
      omega
  have uRefZero : kappa=0 := by omega
  have tEquation : T 4=U 4+8 := by omega
  have tWindow : 9≤T 4 ∧ T 4≤15 := by omega
  have rLower : 4≤R 4 := by omega
  have qUpper : Q 4≤9 := by omega

  /- rho0/F fourth6 is removed by its SAME E reflected inlet.
     This does not use the A8 forward tuple or its fifth bounds. -/
  have rhoOne : rho=1 := by
    apply Classical.byContradiction
    intro notOne
    have rhoZero : rho=0 := by omega
    have fSix : F 3=6 := by omega
    have pFiveValue : P 3=5 := by omega
    have rFour : R 4=4 := by omega
    have qValues : Q 4=8 ∨ Q 4=9 := by omega
    have pValues : P 4=9 ∨ P 4=17 ∨ P 4=18 := by omega
    have gWindow : 13≤G 4 ∧ G 4≤15 := by omega
    have fWindow : 10≤F 4 ∧ F 4≤12 := by omega
    have oldCases := earlier
    dsimp only [EarlierFourthPortsAt] at oldCases
    have fRefOne : carry F (M-4)=1 := by
      rcases oldCases with low | middle | highCase <;> omega
    have eFourteen : E 3=14 := by omega
    have eBit := carry_bounded E M eAd.2.2.1 (M-4) (by omega)
    have dBit := carry_bounded D M dAd.2.2.1 (M-4) (by omega)
    have eRefOne : carry E (M-4)=1 := by omega
    have fFive := actual_flat_cell F M 4 (E 4) fAd (by omega) fFlat (fMap 4)
    have eFive := actual_flat_cell E M 4 (D 4) eAd (by omega) eFlat (eMap 4)
    rcases fFive with ⟨_fBound,_fLo,_fHi,_fLoNext,fNext,
      _fOrdFive,_fRefFive,fEmitFive⟩
    rcases eFive with ⟨_eBound,_eLo,_eHi,_eLoNext,eNext,
      _eOrdFive,eRefFive,_eEmitFive⟩
    have incompatible : E 4≤5 ∧ 9≤E 4 := by omega
    omega

  have fEight : F 3=8 := by omega
  have pSeven : P 3=7 := by omega
  have gLower : 8≤G 4 := by omega
  have fLower : 9≤F 4 := by omega
  have oldFifth := actual_old_eight_fifth u held secondOne previous epsilonZero
    fEight betaOne fLower
  dsimp only [OldEightFifthAt] at oldFifth
  obtain ⟨gammaBit,fFifth,_fOrdFive,_eOrdFive,_oldProfiles⟩ := oldFifth
  change gamma≤1 at gammaBit
  change F 4=11+5*gamma at fFifth
  have sWindow : 5≤S 4 ∧ S 4≤9 := by omega
  have rWindow : 9≤R 4 ∧ R 4≤14 := by omega
  have tFinal : 12≤T 4 ∧ T 4≤14 := by omega
  have profiles : C14SeventeenLateOneFifthProfilesAt u := by
    change
      (gamma=0 ∧ T 4=13 ∧ S 4=7 ∧ R 4=11 ∧ Q 4=2 ∧
        P 4=5 ∧ G 4=12 ∧ F 4=11) ∨
      (gamma=0 ∧ T 4=14 ∧ S 4=9 ∧ R 4=13 ∧ Q 4=6 ∧
        P 4=14 ∧ G 4=12 ∧ F 4=11) ∨
      (gamma=1 ∧ T 4=12 ∧ S 4=6 ∧ R 4=10 ∧ Q 4=0 ∧
        P 4=1 ∧ G 4=8 ∧ F 4=16) ∨
      (gamma=1 ∧ T 4=13 ∧ S 4=8 ∧ R 4=12 ∧ Q 4=4 ∧
        P 4=10 ∧ G 4=8 ∧ F 4=16) ∨
      (gamma=1 ∧ T 4=13 ∧ S 4=8 ∧ R 4=12 ∧ Q 4=4 ∧
        P 4=9 ∧ G 4=17 ∧ F 4=16) ∨
      (gamma=1 ∧ T 4=12 ∧ S 4=5 ∧ R 4=9 ∧ Q 4=9 ∧
        P 4=9 ∧ G 4=17 ∧ F 4=16) ∨
      (gamma=1 ∧ T 4=14 ∧ S 4=9 ∧ R 4=14 ∧ Q 4=9 ∧
        P 4=9 ∧ G 4=17 ∧ F 4=16)
    by_cases low : gamma=0
    · have gTwelve : G 4=12 := by omega
      have pModes : P 4=5 ∨ P 4=14 := by omega
      rcases pModes with first | second
      · exact Or.inl (by omega)
      · exact Or.inr (Or.inl (by omega))
    · have one : gamma=1 := by omega
      have gModes : G 4=8 ∨ G 4=17 := by omega
      rcases gModes with lowG | highG
      · have pModes : P 4=1 ∨ P 4=10 := by omega
        rcases pModes with first | second
        · exact Or.inr (Or.inr (Or.inl (by omega)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
      · have pNine : P 4=9 := by omega
        have qModes : Q 4=4 ∨ Q 4=9 := by omega
        rcases qModes with four | nine
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
        · have rModes : R 4=9 ∨ R 4=14 := by omega
          rcases rModes with lowR | highR
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega))))))
  change 8≤W ∧ W+1=L ∧ L+1=K ∧ K=N ∧ N+1=J ∧ J+1=M ∧
    U 4≤7 ∧ T 4=U 4+8 ∧ 12≤T 4 ∧ T 4≤14 ∧
    5≤S 4 ∧ S 4≤9 ∧ 9≤R 4 ∧ R 4≤14 ∧
    carry R (K-4)=1 ∧ carry Q (N-4)=0 ∧ carry P (N-3)=0 ∧
    F 3=8 ∧ carry H (V-2)=1 ∧ gamma≤1 ∧
    carry U 4=1 ∧ carry U (W-4)=0 ∧
    carry T 4=1 ∧ carry T (L-4)=1 ∧
    carry S 4=0 ∧ carry R 4=0 ∧ carry Q 4=1 ∧
    carry P 4=0 ∧ carry G 4=0 ∧
    S 4=(T 4+1)%10+(T 4+carry T (L-5))%10 ∧
    R 4=S 4%10+4+carry S (L-4) ∧
    Q 4=R 4%10+(R 4+carry R (K-5))%10 ∧
    P 4=(Q 4+1)%10+(Q 4+carry Q (N-5))%10 ∧
    G 4=P 4%10+7+carry P (N-4) ∧
    F 4=G 4%10+8+carry G (J-4) ∧
    carry T 5=(T 4+1)/10 ∧ 1=(T 4+carry T (L-5))/10 ∧
    carry S 5=S 4/10 ∧
    carry S (L-4)=(S 4+carry S (L-5))/10 ∧
    extended S L (L-5)=(S 4+carry S (L-5))%10 ∧
    carry R 5=R 4/10 ∧ 1=(R 4+carry R (K-5))/10 ∧
    carry Q 5=(Q 4+1)/10 ∧ 0=(Q 4+carry Q (N-5))/10 ∧
    carry P 5=P 4/10 ∧ carry P (N-4)=(P 4+carry P (N-5))/10 ∧
    extended P N (N-5)=(P 4+carry P (N-5))%10 ∧
    carry G 5=G 4/10 ∧ carry G (J-4)=(G 4+carry G (J-5))/10 ∧
    extended G J (J-5)=(G 4+carry G (J-5))%10 ∧
    F 4=11+5*gamma ∧ C14SeventeenLateOneFifthProfilesAt u
  refine ⟨uRoom,uWidth,sWidth,rWidth,pWidth,gWidth,uSmall,tEquation,
    tFinal.1,tFinal.2,sWindow.1,sWindow.2,rWindow.1,rWindow.2,
    rhoOne,sigmaZero,lambdaZero,fEight,betaOne,gammaBit,
    uOrdOne,uRefZero,tOrdOne,xiOne,sOrdZero,rOrdZero,qOrdOne,pOrdZero,
    gOrdFour,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    ?_,?_,?_,?_,fFifth,profiles⟩ <;> omega

theorem same_supplied_c14_seventeen_late_one_fifth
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
      carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)) ∧
    (((C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) Jc v w c) ∧
      C14FourthFifthAt (ActualWidth ((u-17)-3)) Jc
        (columnSum v (ActualWidth ((u-17)-3)))
        (columnSum w (ActualWidth ((u-17)-3))) (columnSum c Jc)) ∧
      ActualWidth ((u-17)-3)=ActualWidth ((u-17)-3) ∧
      ActualColumns ((u-17)-3) 4≤9) ∧
    C14SeventeenLateOneFifthAt u := by
  have whole := same_original_c14_seventeen_older_one u held secondOne
    previous epsilonZero alphaFourteen zero
  have supplied := same_actual_c14_seventeen_fifth_le_nine
    ((u-17)-3) (ActualWidth ((u-17)-3)) Jc v w c rows seventeen
  have refined := actual_seventeen_late_one_fifth u Jc v w c held secondOne
    previous epsilonZero alphaFourteen rows columns zero seventeen xiOne
    whole.1.1.2.1 whole.1.1.2.2.1 supplied.1.2 supplied.2.2
  exact ⟨whole,supplied,refined⟩

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOne
