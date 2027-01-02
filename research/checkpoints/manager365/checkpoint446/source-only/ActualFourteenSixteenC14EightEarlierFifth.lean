import P196.Direct196Nongrowth.ActualFourteenSixteenC14EightFifth
import P196.Direct196Nongrowth.ActualFourteenSixteenC14EighteenNextCut

/- SOURCE_ONLY_UNCOMPILED.
The SAME A8/F-fourth8 history is propagated through its original earlier
flat cells and the actual B->A->H output. The generic three-input Pold
fifth<=13 donor is used at its own clock; no A18/lambda1 window is used.
Both old-gamma modes and all four correlated fifth profiles remain.
The complete eeac/434 records stay first. No original17 wrapper or
global C14/P196 exclusion is claimed. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14EightEarlierFifth

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor
open Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven
open Direct196Nongrowth.TwoEntry1191ZeroEightAncestor
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open Direct196Nongrowth.ActualFourteenSixteenC14Ports
open Direct196Nongrowth.ActualFourteenSixteenC14EightFifth
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenNextCut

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

def C14EightEarlierFifthAt (u : Nat) : Prop :=
  let H := ActualColumns (u-7)
  let A := ActualColumns (u-8)
  let B := ActualColumns (u-9)
  let C := ActualColumns (u-10)
  let D := ActualColumns (u-11)
  let E := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let Gpre := ActualColumns (u-14)
  let Ppre := ActualColumns (u-15)
  let Qpre := ActualColumns (u-16)
  let V := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let J := ActualWidth (u-14)
  let N := ActualWidth (u-15)
  let gamma := carry H (V-3)
  6≤M ∧ M+1=V ∧ N+2=M ∧ carry H (V-2)=1 ∧ gamma≤1 ∧
  carry F 4=0 ∧ carry F (M-4)=1 ∧
  E 3=18 ∧ carry E 4=1 ∧ carry E (M-4)=gamma ∧
  D 3=16+gamma ∧ carry D 4=1 ∧ carry D (M-4)=0 ∧
  C 3=12+2*gamma ∧ carry C 4=1 ∧ carry C (M-4)=1 ∧
  carry B 4=0 ∧ carry A 4=1 ∧ carry A (V-4)+gamma=1 ∧
  F 4=11+5*gamma ∧ H 4=9*gamma ∧
  Qpre 4+2*gamma=2 ∧ carry Qpre (N-5)=0 ∧
  Ppre 4+4*gamma=5 ∧ Gpre 4+4*gamma=12 ∧
  carry Gpre (J-4)+gamma=1 ∧ Gpre 4≠9 ∧
  carry F 5=1 ∧ carry E 5=gamma ∧ carry D 5=0 ∧ carry C 5=1 ∧
  carry B 5=carry F (M-5) ∧ carry A (V-5)+gamma=1 ∧
  carry H 5=gamma ∧
  (B 4=9 → carry B (M-5)=1) ∧
  ((gamma=0 ∧ carry F (M-5)=0 ∧ E 4=2 ∧ carry E (M-5)=0 ∧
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
      B 4=14 ∧ carry B (M-4)=1 ∧ A 4=4))

theorem same_actual_c14_eight_earlier_fifth
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (forward : C14EightForwardAt u) :
    (FourteenEightZeroFourFourteenAt u ∧ C14EightForwardAt u ∧
      C14EightFifthAt u) ∧ C14EightEarlierFifthAt u := by
  have whole := same_actual_c14_eight_fifth u held secondOne previous
    epsilonZero alphaFourteen forward
  let H := ActualColumns (u-7)
  let A := ActualColumns (u-8)
  let B := ActualColumns (u-9)
  let C := ActualColumns (u-10)
  let D := ActualColumns (u-11)
  let E := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let Gpre := ActualColumns (u-14)
  let Ppre := ActualColumns (u-15)
  let Qpre := ActualColumns (u-16)
  let V := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let J := ActualWidth (u-14)
  let N := ActualWidth (u-15)
  let beta := carry H (V-2)
  let gamma := carry H (V-3)
  let delta := carry H (V-4)
  change carry B (M-1)=0 at epsilonZero
  have hAd : Admissible V H := previous.2.1
  have gammaBit : gamma≤1 := carry_bounded H V hAd.2.2.1 (V-3) (by omega)

  have forwardData := forward
  dsimp only [C14EightForwardAt] at forwardData
  obtain ⟨_lambda,_rFourth,_rRefFourth,_qRefFourth,
    _tFifth,_sFifth,_rFifth,_qFifth,fFourth,betaOne⟩ := forwardData
  change F 3=8 at fFourth
  change beta=1 at betaOne
  have suppliedFifth := whole.2.2
  dsimp only [C14EightFifthAt] at suppliedFifth
  obtain ⟨nRoom,pWidth,fWidth,qPreUpper,_qPreOrd,_pPreFourth,
    _pPreOrd,_pPreRef,_pPreDelay,pPreEquation,_pPreLower,_pPreUpper,
    _gPreFourth,_gPreOrd,gPreEquation,_gPreLower,_gPreUpper,_gPreDelay,
    _fPreEquation,fLower,fUpper,fNotFifteen,gPreModes⟩ := suppliedFifth
  change 5≤N at nRoom
  change N+1=J at pWidth
  change ActualWidth (u-13)=J+1 at fWidth
  change Ppre 4=2*Qpre 4+1+carry Qpre (N-5) at pPreEquation
  change Gpre 4=Ppre 4+7 at gPreEquation
  change 9≤F 4 at fLower
  change F 4≤18 at fUpper
  change F 4≠15 at fNotFifteen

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
  have nToM : N+2=M := by omega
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

  have qPreData := held.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroFlatFourPortsAt] at qPreData
  have qPreAd : Admissible N Qpre := qPreData.2.2.1
  have qPreNext := carry_bounded Qpre N qPreAd.2.2.1 (N-5) (by omega)
  have upstream :
      Qpre 4+2*gamma=2 ∧ carry Qpre (N-5)=0 ∧
      Ppre 4+4*gamma=5 ∧ Gpre 4+4*gamma=12 ∧
      carry Gpre (J-4)+gamma=1 ∧ Gpre 4≠9 := by
    rcases gPreModes with eight | nineZero | nineOne | high <;>
      exact ⟨by omega,by omega,by omega,by omega,by omega,by omega⟩
  refine ⟨whole,?_⟩
  change 6≤M ∧ M+1=V ∧ N+2=M ∧ beta=1 ∧ gamma≤1 ∧
    carry F 4=0 ∧ carry F (M-4)=1 ∧
    E 3=18 ∧ carry E 4=1 ∧ carry E (M-4)=gamma ∧
    D 3=16+gamma ∧ carry D 4=1 ∧ carry D (M-4)=0 ∧
    C 3=12+2*gamma ∧ carry C 4=1 ∧ carry C (M-4)=1 ∧
    carry B 4=0 ∧ carry A 4=1 ∧ carry A (V-4)+gamma=1 ∧
    F 4=11+5*gamma ∧ H 4=9*gamma ∧
    Qpre 4+2*gamma=2 ∧ carry Qpre (N-5)=0 ∧
    Ppre 4+4*gamma=5 ∧ Gpre 4+4*gamma=12 ∧
    carry Gpre (J-4)+gamma=1 ∧ Gpre 4≠9 ∧
    carry F 5=1 ∧ carry E 5=gamma ∧ carry D 5=0 ∧ carry C 5=1 ∧
    carry B 5=carry F (M-5) ∧ carry A (V-5)+gamma=1 ∧
    carry H 5=gamma ∧ (B 4=9 → carry B (M-5)=1) ∧
    ((gamma=0 ∧ carry F (M-5)=0 ∧ E 4=2 ∧ carry E (M-5)=0 ∧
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
        B 4=14 ∧ carry B (M-4)=1 ∧ A 4=4))
  exact ⟨room,bWidth,nToM,betaOne,gammaBit,fOrdFourth,fRefOne,
    eFourth.1,eFourth.2,earlierPorts.1,earlierPorts.2.1,
    earlierPorts.2.2.1,earlierPorts.2.2.2.1,
    earlierPorts.2.2.2.2.1,earlierPorts.2.2.2.2.2.1,earlierPorts.2.2.2.2.2.2,
    bOrdFourth,aOrdOne,aRefFourth,fSelected,hSelected,
    upstream.1,upstream.2.1,upstream.2.2.1,upstream.2.2.2.1,
    upstream.2.2.2.2.1,upstream.2.2.2.2.2,
    nextOrdinary.1,nextOrdinary.2.1,nextOrdinary.2.2.1,nextOrdinary.2.2.2.1,
    nextOrdinary.2.2.2.2.1,nextOrdinary.2.2.2.2.2.1,nextOrdinary.2.2.2.2.2.2,
    bNineAlias,profiles⟩

theorem same_original_c14_eight_earlier_fifth
    (u J : Nat) (v w c : Nat → Nat)
    (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (rows : C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) J v w c)
    (columns : ∀ j, j<ActualWidth ((u-17)-3) →
      columnSum v (ActualWidth ((u-17)-3)) j=ActualColumns ((u-17)-3) j)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (eight : ActualColumns ((u-17)-3) 3=8) :
    ((FourteenEightZeroFourFourteenAt u ∧
    C14SuppliedRows ((u-17)-3) (ActualWidth ((u-17)-3)) J v w c ∧
    C14FourthFifthAt (ActualWidth ((u-17)-3)) J
      (columnSum v (ActualWidth ((u-17)-3)))
      (columnSum w (ActualWidth ((u-17)-3))) (columnSum c J) ∧
    C14EightForwardAt u) ∧ C14EightFifthAt u) ∧ C14EightEarlierFifthAt u := by
  have whole := same_original_c14_eight_fifth u J v w c held secondOne
    previous epsilonZero alphaFourteen rows columns zero eight
  have forward : C14EightForwardAt u := whole.1.2.2.2
  exact ⟨whole,(same_actual_c14_eight_earlier_fifth u held secondOne
    previous epsilonZero alphaFourteen forward).2⟩

end Direct196Nongrowth.ActualFourteenSixteenC14EightEarlierFifth
