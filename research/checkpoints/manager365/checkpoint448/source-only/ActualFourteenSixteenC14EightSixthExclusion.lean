import P196.Direct196Nongrowth.ActualFourteenSixteenC14EightSixthRestriction

/- SOURCE_ONLY_UNCOMPILED.
The SAME surviving A8 sixth profile is consumed by the already retained
S->R->Qpre->Ppre->Gpre->F maps. No new ancestry or caller premise is
introduced. R index5 must be at least5; its original reflected0 inlet
and the Qpre reflected0 inlet force the neutral R9/Qpre9 chain, then
Ppre18/Gpre10/F9 against the supplied F index5 lower bound11.
Both extra room arguments use actual symmetry before their cell calls.
The whole seven-input sixth-restriction result stays first. This is a
source-level conditional A8 exclusion, not a compiled coverage result. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14EightSixthExclusion

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroSixteenAncestor
open Direct196Nongrowth.TwoEntry1191ZeroFifteenEleven
open Direct196Nongrowth.TwoEntry1191ZeroEightAncestor
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFive
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open Direct196Nongrowth.ActualFourteenSixteenC14Ports
open Direct196Nongrowth.ActualFourteenSixteenC14EightFifth
open Direct196Nongrowth.ActualFourteenSixteenC14EightEarlierFifth
open Direct196Nongrowth.ActualFourteenSixteenC14EightSixthRestriction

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

theorem same_actual_c14_eight_sixth_exclusion
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (forward : C14EightForwardAt u) :
    (((FourteenEightZeroFourFourteenAt u ∧ C14EightForwardAt u ∧
      C14EightFifthAt u) ∧ C14EightEarlierFifthAt u) ∧
      C14EightSixthRestrictionAt u) ∧ False := by
  have whole := same_actual_c14_eight_sixth_restriction u held secondOne
    previous epsilonZero alphaFourteen forward
  refine ⟨whole,?_⟩
  let r := u-17
  let S := ActualColumns (r-1)
  let T := ActualColumns (r-2)
  let R := ActualColumns r
  let Qpre := ActualColumns (u-16)
  let Ppre := ActualColumns (u-15)
  let Gpre := ActualColumns (u-14)
  let F := ActualColumns (u-13)
  let L := ActualWidth (r-1)
  let K := ActualWidth r
  let N := ActualWidth (u-15)
  let J := ActualWidth (u-14)
  change Qpre 1=14 at alphaFourteen
  have sixth := whole.2
  dsimp only [C14EightSixthRestrictionAt] at sixth
  obtain ⟨nRoom,pWidth,_nToM,_bWidth,_gamma,
    _f4,_e4,_d4,_c4,_b4,_a4,_h4,
    qFourth,_p4,_g4,_qOrdFive,_pOrdFive,_gOrdFive,_qRefFive,
    qWindow,qEquation,_pDelay,_gDelay,gEquation,fEquation,fLower,_sixthTail⟩ :=
    sixth
  change 6≤N at nRoom
  change N+1=J at pWidth
  change Qpre 4=0 at qFourth
  change Qpre 5+carry Qpre (N-6)≤9 at qWindow
  change Ppre 5=2*Qpre 5+carry Qpre (N-6) at qEquation
  change Gpre 5=Ppre 5%10+1+carry Ppre (N-5) at gEquation
  change F 5=Gpre 5%10+8+carry Gpre (J-5) at fEquation
  change 11≤F 5 at fLower

  have forwardData := forward
  dsimp only [C14EightForwardAt] at forwardData
  obtain ⟨_lambda,_rThird,rRefFour,_qRefFour,_tFourth,
    sFourth,rFourth,_qUpper,_fThird,_oldBeta⟩ := forwardData
  change carry R (K-4)=1 at rRefFour
  change S 4=15+carry T (L-5) at sFourth
  change R 4=10+carry T (L-5) at rFourth

  have history := held.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroFourHistoryPortsAt] at history
  obtain ⟨rAd,rMap,_qModes,rModes⟩ := history
  change Admissible K R at rAd
  change (∀ j, nextColumns R K j=Qpre j) at rMap
  have rFlatData : carry R K=0 ∧ K=N ∧ carry R 4=0 := by
    rcases rModes with flat | growing
    · rcases flat with ⟨flat,width,_head,_ordOne,_refOne,alternatives⟩
      rcases alternatives with low | high
      · omega
      · rcases high with ⟨_qFourteen,_rSecond,_rThird,_ordTwo,_ordThree,
          _refTwo,_refThree,_thirdLower,_thirdUpper,ordFour,_tail⟩
        exact ⟨flat,width,ordFour⟩
    · omega
  obtain ⟨rFlat,rWidth,rOrdFour⟩ := rFlatData
  have rFive := actual_flat_cell R K 4 (Qpre 4) rAd
    (by omega) rFlat (rMap 4)
  rcases rFive with ⟨rFourBound,_rFourLo,_rFourHi,_rFiveLo,rFiveNext,
    rOrdFive,rRefFive,rEmitFive⟩
  have rForced :
      R 4=10 ∧ carry R (K-5)=0 ∧ carry R 5=1 := by
    exact ⟨by omega,by omega,by omega⟩
  have tNextZero : carry T (L-5)=0 := by omega
  have sFifteen : S 4=15 := by omega

  /- This is the original SAME two-seven-seven supplier, already
     inside held. Its growing S row is not freshly selected. -/
  have fourteen : TwoSevenSevenFourteenAt r :=
    (held.2 secondOne previous epsilonZero).2 alphaFourteen
  have growing : TwoSevenSevenGrowingAt r := fourteen.1.1
  dsimp only [TwoSevenSevenGrowingAt] at growing
  obtain ⟨_rRoom,sRoom,sWidth,sAd,sGrow,sMap,sHead,_sTail⟩ := growing
  change 5≤L at sRoom
  change L+1=K at sWidth
  change Admissible L S at sAd
  change carry S L=1 at sGrow
  change (∀ j, nextColumns S L j=R j) at sMap
  change S 0=11 at sHead
  have sSixRoom : 6≤L := by
    apply Classical.byContradiction
    intro notSix
    have five : L=5 := by omega
    have reflected := sAd.2.2.2.1 4 (by omega)
    have index : L-1-4=0 := by omega
    rw [index] at reflected
    omega

  have sFive := actual_grow_cell S L 4 (R 4) sAd
    (by omega) sGrow (sMap 4)
  have sSix := actual_grow_cell S L 5 (R 5) sAd
    (by omega) sGrow (sMap 5)
  have rSix := actual_flat_cell R K 5 (Qpre 5) rAd
    (by omega) rFlat (rMap 5)
  rcases sFive with ⟨_sFourBound,_sFourLo,_sFourHi,_sFiveLo,sFiveNext,
    sOrdFive,_sRefFour,sDelayFive,_sEmitFive⟩
  rcases sSix with ⟨_sBound,_sLo,_sHi,_sLoNext,_sNext,
    _sOrdSix,_sRefSix,_sDelaySix,sEmitSix⟩
  rcases rSix with ⟨rBound,_rLo,_rHi,_rLoNext,rNext,
    _rOrdSix,rRefSix,rEmitSix⟩
  have actualDelay :
      extended S L (L-5)=5+carry S (L-5) := by omega
  have rLower : 5≤R 5 := by omega
  have neutral :
      R 5=9 ∧ carry R (K-6)=0 ∧ Qpre 5=9 := by
    exact ⟨by omega,by omega,by omega⟩
  have qNextZero : carry Qpre (N-6)=0 := by omega
  have pEighteen : Ppre 5=18 := by omega

  /- Both reflected carries are derived at the exact index5.
     Their actual quotient equations force1; no neutral alias is
     selected before its original coupled equation is supplied. -/
  have pData := held.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroNinePortsAt] at pData
  have pAd : Admissible N Ppre := pData.2.2.1
  have pBits := carry_bounded Ppre N pAd.2.2.1
  have pCuts := folded_carry_transition Ppre N 5 (by omega) pAd.2.2.2.1
  have pIndex : N-1-5=N-6 := by omega
  rw [pIndex] at pCuts
  have pNext := pBits (N-6) (by omega)
  have pRefOne : carry Ppre (N-5)=1 := by
    have reflected := pCuts.2
    omega
  have gTen : Gpre 5=10 := by omega
  have zeroData := held.1.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroPortsAt] at zeroData
  obtain ⟨_room,_zetaZero,_dWidth,_dAd,_dFlat,_dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,_dOrdThree,_dRefThree,
    _eWidth,_eAd,_eFlat,_eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,_eOrdThree,_eRefThree,
    _fWidth,_fAd,_fFlat,_fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,_fRefThree,
    _gRoom,_gWidth,gAd,_gGrow,_gMap,_gHead,_gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,_gThird,_gOrdThree,_gDelayThree,
    _fFourth,_fFourthUpper,_dCell,_eCell,_fCell,
    _oldBetaZero,_gammaZero⟩ := zeroData
  change Admissible J Gpre at gAd
  have gBits := carry_bounded Gpre J gAd.2.2.1
  have gCuts := folded_carry_transition Gpre J 5 (by omega) gAd.2.2.2.1
  have gIndex : J-1-5=J-6 := by omega
  rw [gIndex] at gCuts
  have gNext := gBits (J-6) (by omega)
  have gRefOne : carry Gpre (J-5)=1 := by
    have reflected := gCuts.2
    omega
  have fNine : F 5=9 := by omega
  omega

end Direct196Nongrowth.ActualFourteenSixteenC14EightSixthExclusion
