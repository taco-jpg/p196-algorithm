import P196.Direct196Nongrowth.ActualFourteenSixteenC14EightEarlierFifth

/- SOURCE_ONLY_UNCOMPILED.
The SAME four fifth-cell profiles are consumed by their original sixth
cells. Both old-gamma0 profiles and the old-gamma1/reflected-F0 profile
are excluded. The surviving old-gamma1/reflected-F1 profile retains
every next reflected bit, with F index5 in 11..14.
Room at index5 is derived from the SAME width-N symmetric row. The
whole earlier-fifth record stays first; no original17 wrapper, new
clock premise, shifted-column bound, or global A8 exclusion is used. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14EightSixthRestriction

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
open Direct196Nongrowth.ActualFourteenSixteenC14EightEarlierFifth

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

def C14EightSixthRestrictionAt (u : Nat) : Prop :=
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
  6≤N ∧ N+1=J ∧ N+2=M ∧ M+1=V ∧
  carry H (V-3)=1 ∧
  F 4=16 ∧ E 4=13 ∧ D 4=7 ∧ C 4=16 ∧
  B 4=14 ∧ A 4=4 ∧ H 4=9 ∧
  Qpre 4=0 ∧ Ppre 4=1 ∧ Gpre 4=8 ∧
  carry Qpre 5=0 ∧ carry Ppre 5=0 ∧ carry Gpre 5=0 ∧
  carry Qpre (N-5)=0 ∧
  Qpre 5+carry Qpre (N-6)≤9 ∧
  Ppre 5=2*Qpre 5+carry Qpre (N-6) ∧
  extended Ppre N (N-5)=1+carry Ppre (N-5) ∧
  extended Gpre J (J-5)=8+carry Gpre (J-5) ∧
  Gpre 5=Ppre 5%10+1+carry Ppre (N-5) ∧
  F 5=Gpre 5%10+8+carry Gpre (J-5) ∧
  11≤F 5 ∧ F 5≤14 ∧
  carry F (M-5)=1 ∧ carry E (M-5)=0 ∧
  carry D (M-5)=1 ∧ carry C (M-5)=1 ∧ carry A (V-5)=0 ∧
  carry F 5=1 ∧ carry E 5=1 ∧ carry D 5=0 ∧ carry C 5=1 ∧
  carry B 5=1 ∧ carry A 5=0 ∧ carry H 5=1 ∧
  E 5+20=2*F 5+1+carry F (M-6) ∧
  4≤E 5 ∧ E 5≤9 ∧ E 5+carry E (M-6)≤9 ∧
  D 5=(E 5+1)%10+E 5+carry E (M-6) ∧ 9≤D 5 ∧
  C 5=D 5%10+(D 5+carry D (M-6))%10 ∧ 9≤C 5 ∧
  B 5=(C 5+1)%10+(C 5+carry C (M-6))%10 ∧
  A 5=(B 5+1)%10+4+carry B (M-5) ∧
  A 5+carry A (V-6)≤9 ∧ H 5=2*A 5+carry A (V-6) ∧
  (carry F (M-6)=0 ∨ carry F (M-6)=1) ∧
  (carry B (M-5)=0 ∨ carry B (M-5)=1)

theorem same_actual_c14_eight_sixth_restriction
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (forward : C14EightForwardAt u) :
    ((FourteenEightZeroFourFourteenAt u ∧ C14EightForwardAt u ∧
      C14EightFifthAt u) ∧ C14EightEarlierFifthAt u) ∧
      C14EightSixthRestrictionAt u := by
  have whole := same_actual_c14_eight_earlier_fifth u held secondOne
    previous epsilonZero alphaFourteen forward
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
  have supplied := whole.2
  dsimp only [C14EightEarlierFifthAt] at supplied
  obtain ⟨mRoom,bWidth,nToM,betaOne,gammaBit,
    fOrdFour,fRefFour,eFourth,eOrdFour,eRefFour,
    dFourth,dOrdFour,dRefFour,cFourth,cOrdFour,cRefFour,
    bOrdFour,aOrdFour,aRefFour,fFifth,hFifth,
    qPreFifth,qPreRefFive,pPreFifth,gPreFifth,gPreRefFour,gPreNotNine,
    fOrdFive,eOrdFive,dOrdFive,cOrdFive,bOrdFive,aRefFive,hOrdFive,
    bNineAlias,profiles⟩ := supplied
  change 6≤M at mRoom
  change M+1=V at bWidth
  change N+2=M at nToM
  change gamma≤1 at gammaBit
  change Qpre 4+2*gamma=2 at qPreFifth
  change carry Qpre (N-5)=0 at qPreRefFive
  change Ppre 4+4*gamma=5 at pPreFifth
  change Gpre 4+4*gamma=12 at gPreFifth

  have fifth := whole.1.2.2
  dsimp only [C14EightFifthAt] at fifth
  obtain ⟨nRoom,pWidth,_fWidth,_qUpper,qPreOrdFour,_pFourth,
    pPreOrdFour,pPreRefFour,_pDelay,_pEquation,_pLower,_pUpper,
    _gFourth,gPreOrdFour,_gEquation,_gLower,_gUpper,_gDelay,
    _fEquation,_fLower,_fUpper,_fNotFifteen,_gModes⟩ := fifth
  change 5≤N at nRoom
  change N+1=J at pWidth

  have qData := held.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroFlatFourPortsAt] at qData
  obtain ⟨_qRoom,_qWidth,qAd,qFlat,qMap,qHead,_qTail⟩ := qData
  change Admissible N Qpre at qAd
  change carry Qpre N=0 at qFlat
  change (∀ j, nextColumns Qpre N j=Ppre j) at qMap
  change Qpre 0=4 at qHead
  have nSix : 6≤N := by
    apply Classical.byContradiction
    intro notSix
    have five : N=5 := by omega
    have reflected := qAd.2.2.2.1 4 (by omega)
    have index : N-1-4=0 := by omega
    rw [index] at reflected
    omega

  have pData := held.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroNinePortsAt] at pData
  obtain ⟨_pRoom,_pWidth,pAd,pGrow,pMap,_pHead,_pTail⟩ := pData
  change Admissible N Ppre at pAd
  change carry Ppre N=1 at pGrow
  change (∀ j, nextColumns Ppre N j=Gpre j) at pMap
  have zeroData := held.1.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroPortsAt] at zeroData
  obtain ⟨_room,_zetaZero,_dWidth,dAd,dFlat,dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,_dOrdThree,_dRefThree,
    _eWidth,eAd,eFlat,eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,_eOrdThree,_eRefThree,
    _fWidth,fAd,fFlat,fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,_fRefThree,
    _gRoom,gWidth,gAd,gGrow,gMap,_gHead,_gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,_gThird,_gOrdThree,_gDelayThree,
    _fFourth,_fFourthUpper,_dCell,_eCell,_fCell,
    _oldBetaZero,_gammaZero⟩ := zeroData
  change J+1=M at gWidth
  change Admissible M D at dAd
  change carry D M=0 at dFlat
  change (∀ j, nextColumns D M j=C j) at dMap
  change Admissible M E at eAd
  change carry E M=0 at eFlat
  change (∀ j, nextColumns E M j=D j) at eMap
  change Admissible M F at fAd
  change carry F M=0 at fFlat
  change (∀ j, nextColumns F M j=E j) at fMap
  change Admissible J Gpre at gAd
  change carry Gpre J=1 at gGrow
  change (∀ j, nextColumns Gpre J j=F j) at gMap
  have cData := held.1.1.1.1.1.1.2 secondOne previous
  dsimp only [EightPredecessorPortsAt] at cData
  obtain ⟨_cWidth,cAd,cFlat,cMap,_cTail⟩ := cData
  change Admissible M C at cAd
  change carry C M=0 at cFlat
  change (∀ j, nextColumns C M j=B j) at cMap
  have eleven : FourteenSixteenSecondElevenAt u :=
    held.1.1.1.1.1.1.1
  have bData := eleven.1.2 previous
  dsimp only [GrowingSixteenIntoSevenAt] at bData
  obtain ⟨_bRoom,_bWidth,bAd,bGrow,bMap,_bTail⟩ := bData
  change Admissible M B at bAd
  change carry B M=1 at bGrow
  change (∀ j, nextColumns B M j=A j) at bMap
  have hData := previous
  dsimp only [GrowingFifteenPreviousAt] at hData
  obtain ⟨_hRoom,_hAd,_hWidth,_hGrow,_hMap,_hHead,_hSecond,
    _hOrdTwo,_hThird,_hOrdThree,_hFourth,_hOrdFourth,_hFifth,
    _aWidth,aAd,aFlat,aMap,_aTail⟩ := hData
  change Admissible V A at aAd
  change carry A V=0 at aFlat
  change (∀ j, nextColumns A V j=H j) at aMap

  have qFive := actual_flat_cell Qpre N 4 (Ppre 4) qAd
    (by omega) qFlat (qMap 4)
  have qSix := actual_flat_cell Qpre N 5 (Ppre 5) qAd
    (by omega) qFlat (qMap 5)
  have pFive := actual_grow_cell Ppre N 4 (Gpre 4) pAd
    (by omega) pGrow (pMap 4)
  have pSix := actual_grow_cell Ppre N 5 (Gpre 5) pAd
    (by omega) pGrow (pMap 5)
  have gFive := actual_grow_cell Gpre J 4 (F 4) gAd
    (by omega) gGrow (gMap 4)
  have gSix := actual_grow_cell Gpre J 5 (F 5) gAd
    (by omega) gGrow (gMap 5)
  have fSix := actual_flat_cell F M 5 (E 5) fAd
    (by omega) fFlat (fMap 5)
  have eSix := actual_flat_cell E M 5 (D 5) eAd
    (by omega) eFlat (eMap 5)
  have dSix := actual_flat_cell D M 5 (C 5) dAd
    (by omega) dFlat (dMap 5)
  have cSix := actual_flat_cell C M 5 (B 5) cAd
    (by omega) cFlat (cMap 5)
  have bFive := actual_grow_cell B M 4 (A 4) bAd
    (by omega) bGrow (bMap 4)
  have bSix := actual_grow_cell B M 5 (A 5) bAd
    (by omega) bGrow (bMap 5)
  have aFive := actual_flat_cell A V 4 (H 4) aAd
    (by omega) aFlat (aMap 4)
  have aSix := actual_flat_cell A V 5 (H 5) aAd
    (by omega) aFlat (aMap 5)
  rcases qFive with ⟨_q4Bound,_q4Lo,_q4Hi,_q5Lo,_q5Hi,
    qOrdFive,_qRefFour,_qEmitFive⟩
  rcases qSix with ⟨qBound,_qLo,_qHi,qLoNext,qNext,
    qOrdSix,qRefSix,qEmitSix⟩
  rcases pFive with ⟨_p4Bound,_p4Lo,_p4Hi,_p5Lo,_p5Hi,
    pOrdFive,_pRefFive,pDelayFive,_pEmitFive⟩
  rcases pSix with ⟨pBound,_pLo,pRefBit,pLoNext,pNext,
    pOrdSix,pRefSix,pDelaySix,pEmitSix⟩
  rcases gFive with ⟨_g4Bound,_g4Lo,_g4Hi,_g5Lo,_g5Hi,
    gOrdFive,_gRefFive,gDelayFive,_gEmitFive⟩
  rcases gSix with ⟨gBound,_gLo,gRefBit,gLoNext,gNext,
    gOrdSix,gRefSix,gDelaySix,gEmitSix⟩
  rcases fSix with ⟨fBound,_fLo,_fHi,fLoNext,fNext,
    fOrdSix,fRefSix,fEmitSix⟩
  rcases eSix with ⟨eBound,_eLo,_eHi,eLoNext,eNext,
    eOrdSix,eRefSix,eEmitSix⟩
  rcases dSix with ⟨dBound,_dLo,_dHi,dLoNext,dNext,
    dOrdSix,dRefSix,dEmitSix⟩
  rcases cSix with ⟨cBound,_cLo,_cHi,cLoNext,cNext,
    cOrdSix,cRefSix,cEmitSix⟩
  rcases bFive with ⟨_b4Bound,_b4Lo,_b4Hi,_b5Lo,_b5Hi,
    _bOrdFive,_bRefFive,bDelayFive,_bEmitFive⟩
  rcases bSix with ⟨bBound,_bLo,bRefBit,bLoNext,bNext,
    bOrdSix,bRefSix,bDelaySix,bEmitSix⟩
  rcases aFive with ⟨_a4Bound,_a4Lo,_a4Hi,_a5Lo,_a5Hi,
    aOrdFive,_aRefFive,_aEmitFive⟩
  rcases aSix with ⟨aBound,_aLo,_aHi,aLoNext,aNext,
    aOrdSix,aRefSix,aEmitSix⟩

  /- These bounds use the actual Ppre/Gpre delayed outputs. The
     coefficient9 reflected aliases remain in their quotient equations. -/
  have qLow : carry Qpre 5=0 := by omega
  have pLow : carry Ppre 5=0 := by omega
  have gLow : carry Gpre 5+gamma=1 := by
    by_cases zero : gamma=0
    · omega
    · have one : gamma=1 := by omega
      omega
  have pDelay : extended Ppre N (N-5)+4*gamma=
      5+carry Ppre (N-5) := by omega
  have gDelay : extended Gpre J (J-5)=
      2+6*gamma+carry Gpre (J-5) := by
    by_cases zero : gamma=0
    · omega
    · have one : gamma=1 := by omega
      omega
  have upstreamWindow :
      (gamma=0 → 2≤F 5 ∧ F 5≤11) ∧
      (gamma=1 → 9≤F 5) := by
    constructor
    · intro zero
      have gRange : 5≤Gpre 5 ∧ Gpre 5≤15 := by omega
      exact ⟨by omega,by omega⟩
    · intro one
      have gRange : 1≤Gpre 5 ∧ Gpre 5≤11 := by omega
      omega

  /- Each discarded arm is the original complete fifth profile.
     In the second arm the neutral D9/C9/B9 path is kept until the
     SAME growing B delay contradicts the actual reflected A inlet. -/
  have selected :
      gamma=1 ∧ carry F (M-5)=1 ∧ E 4=13 ∧ carry E (M-5)=0 ∧
      D 4=7 ∧ carry D (M-5)=1 ∧ C 4=16 ∧ carry C (M-5)=1 ∧
      B 4=14 ∧ carry B (M-4)=1 ∧ A 4=4 := by
    rcases profiles with first | second | third | fourth
    · have fLower := (upstreamWindow.1 (show gamma=0 by omega)).1
      have eSmall : E 5≤4 := by omega
      omega
    · have fUpper := (upstreamWindow.1 (show gamma=0 by omega)).2
      have eLower : 4≤E 5 := by omega
      have forced : F 5=11 ∧ E 5=4 ∧ D 5=9 ∧ C 5=9 ∧ B 5=9 := by
        exact ⟨by omega,by omega,by omega,by omega,by omega⟩
      have aSmall : A 5≤4 := by omega
      have aLarge : 9≤A 5 := by omega
      omega
    · have fLower := upstreamWindow.2 (show gamma=1 by omega)
      have forced : F 5=9 ∧ E 5=9 ∧ D 5=0 := by
        exact ⟨by omega,by omega,by omega⟩
      omega
    · exact fourth

  have eWindow : 4≤E 5 ∧ E 5≤9 := by omega
  have fWindow : 11≤F 5 ∧ F 5≤14 := by omega
  have qWindow : Qpre 5+carry Qpre (N-6)≤9 := by omega
  have qEquation : Ppre 5=2*Qpre 5+carry Qpre (N-6) := by omega
  have aLow : carry A 5=0 := by omega
  have bDelay : extended B M (M-5)=4+carry B (M-5) := by omega
  have aWindow : A 5+carry A (V-6)≤9 := by omega
  refine ⟨whole,?_⟩
  change 6≤N ∧ N+1=J ∧ N+2=M ∧ M+1=V ∧ gamma=1 ∧
    F 4=16 ∧ E 4=13 ∧ D 4=7 ∧ C 4=16 ∧ B 4=14 ∧ A 4=4 ∧ H 4=9 ∧
    Qpre 4=0 ∧ Ppre 4=1 ∧ Gpre 4=8 ∧
    carry Qpre 5=0 ∧ carry Ppre 5=0 ∧ carry Gpre 5=0 ∧
    carry Qpre (N-5)=0 ∧ Qpre 5+carry Qpre (N-6)≤9 ∧
    Ppre 5=2*Qpre 5+carry Qpre (N-6) ∧
    extended Ppre N (N-5)=1+carry Ppre (N-5) ∧
    extended Gpre J (J-5)=8+carry Gpre (J-5) ∧
    Gpre 5=Ppre 5%10+1+carry Ppre (N-5) ∧
    F 5=Gpre 5%10+8+carry Gpre (J-5) ∧ 11≤F 5 ∧ F 5≤14 ∧
    carry F (M-5)=1 ∧ carry E (M-5)=0 ∧
    carry D (M-5)=1 ∧ carry C (M-5)=1 ∧ carry A (V-5)=0 ∧
    carry F 5=1 ∧ carry E 5=1 ∧ carry D 5=0 ∧ carry C 5=1 ∧
    carry B 5=1 ∧ carry A 5=0 ∧ carry H 5=1 ∧
    E 5+20=2*F 5+1+carry F (M-6) ∧
    4≤E 5 ∧ E 5≤9 ∧ E 5+carry E (M-6)≤9 ∧
    D 5=(E 5+1)%10+E 5+carry E (M-6) ∧ 9≤D 5 ∧
    C 5=D 5%10+(D 5+carry D (M-6))%10 ∧ 9≤C 5 ∧
    B 5=(C 5+1)%10+(C 5+carry C (M-6))%10 ∧
    A 5=(B 5+1)%10+4+carry B (M-5) ∧
    A 5+carry A (V-6)≤9 ∧ H 5=2*A 5+carry A (V-6) ∧
    (carry F (M-6)=0 ∨ carry F (M-6)=1) ∧
    (carry B (M-5)=0 ∨ carry B (M-5)=1)
  exact ⟨nSix,pWidth,nToM,bWidth,selected.1,
    by omega,by omega,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,qLow,pLow,by omega,qPreRefFive,
    qWindow,qEquation,by omega,by omega,by omega,by omega,
    fWindow.1,fWindow.2,by omega,by omega,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,by omega,aLow,by omega,
    by omega,eWindow.1,eWindow.2,by omega,by omega,by omega,
    by omega,by omega,by omega,by omega,aWindow,by omega,by omega,by omega⟩

end Direct196Nongrowth.ActualFourteenSixteenC14EightSixthRestriction
