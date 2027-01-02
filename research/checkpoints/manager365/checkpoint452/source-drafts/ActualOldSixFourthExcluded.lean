import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneNext

/- SOURCE_ONLY_UNCOMPILED.
The SAME original history excludes F-fourth6 by its genuine fifth maps.
The A18/xi1 F-fourth8 arm is kept distinct and uses the additive public
old-eight supplier from the selected d8c source. No A18-to-A8 cast,
new actual row, clock/width premise or original17 wrapper is introduced. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14EighteenLateOneFifth

open Lychrel196 DecimalDigits FoldedDecimal
open P196.Research.Actual196OuterTenTemporalEntry
open Direct196Nongrowth.TwoEntry1191ZeroFourteenSixteenImage
open Direct196Nongrowth.TwoEntry1191ZeroEightAncestor
open Direct196Nongrowth.TwoEntry1191ZeroEightZero
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroNine
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFlatFour
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourHistory
open Direct196Nongrowth.TwoEntry1191ZeroEightZeroFourFourteen
open Direct196Nongrowth.ActualFourteenSixteenC14Ports
open Direct196Nongrowth.ActualFourteenSixteenC14ForwardCuts
open Direct196Nongrowth.ActualFourteenSixteenC14EighteenZero
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneNext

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

theorem actual_old_six_fourth_impossible
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fSix : ActualColumns (u-13) 3=6) : False := by
  let H := ActualColumns (u-7)
  let C := ActualColumns (u-10)
  let D := ActualColumns (u-11)
  let E := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let G := ActualColumns (u-14)
  let P := ActualColumns (u-15)
  let V := ActualWidth (u-7)
  let M := ActualWidth (u-9)
  let J := ActualWidth (u-14)
  let N := ActualWidth (u-15)
  let beta := carry H (V-2)
  let gamma := carry H (V-3)
  let lambda := carry P (N-3)
  change F 3=6 at fSix
  have earlier := (same_original_earlier_fourth_ports u held secondOne
    previous epsilonZero).2
  dsimp only [EarlierFourthPortsAt] at earlier
  have oldCuts : beta=1 ∧ gamma=1 ∧ carry F (M-4)=1 := by
    rcases earlier with low | middle | high <;> omega

  have zeroData := held.1.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroPortsAt] at zeroData
  obtain ⟨room,_zetaZero,_dWidth,dAd,dFlat,dMap,
    _dHead,_dSecond,_dOrdOne,_dOrdTwo,_dRefOne,_dRefTwo,
    _dThird,dOrdThree,dRefThree,
    _eWidth,eAd,eFlat,eMap,_eHead,_eSecond,_eOrdOne,_eOrdTwo,
    _eRefOne,_eRefTwo,_eThird,eOrdThree,eRefThree,
    _fWidth,fAd,fFlat,fMap,_fHead,_fSecond,_fOrdOne,_fOrdTwo,
    _fRefOne,_fRefTwo,_fThird,_fOrdThree,fRefThree,
    gRoom,gWidth,gAd,gGrow,gMap,_gHead,_gSecond,_gOrdOne,_gOrdTwo,
    _gRefOne,_gRefTwo,_gThird,_gOrdThree,_gDelayThree,
    _fFourth,_fFourthUpper,dCell,eCell,fCell,_betaZero,_gammaZero⟩ := zeroData
  change 6≤M at room
  change Admissible M D at dAd
  change carry D M=0 at dFlat
  change (∀ j, nextColumns D M j=C j) at dMap
  change carry D 3=0 at dOrdThree
  change carry D (M-3)=1 at dRefThree
  change Admissible M E at eAd
  change carry E M=0 at eFlat
  change (∀ j, nextColumns E M j=D j) at eMap
  change carry E 3=0 at eOrdThree
  change carry E (M-3)=beta at eRefThree
  change Admissible M F at fAd
  change carry F M=0 at fFlat
  change (∀ j, nextColumns F M j=E j) at fMap
  change carry F (M-3)=0 at fRefThree
  change 5≤J at gRoom
  change J+1=M at gWidth
  change Admissible J G at gAd
  change carry G J=1 at gGrow
  change (∀ j, nextColumns G J j=F j) at gMap
  change C 3=D 3%10+(D 3+carry D (M-4))%10 ∧
    carry D 4=D 3/10 ∧
    carry D (M-3)=(D 3+carry D (M-4))/10 at dCell
  change D 3=E 3%10+(E 3+carry E (M-4))%10 ∧
    carry E 4=E 3/10 ∧
    carry E (M-3)=(E 3+carry E (M-4))/10 at eCell
  change E 3=(F 3+1)%10+(F 3+carry F (M-4))%10 ∧
    carry F 4=(F 3+1)/10 ∧
    carry F (M-3)=(F 3+carry F (M-4))/10 at fCell
  have dRefFour := carry_bounded D M dAd.2.2.1 (M-4) (by omega)
  have eRefFour := carry_bounded E M eAd.2.2.1 (M-4) (by omega)
  have dFourthBound := dAd.2.2.1 3 (by omega)
  have eFourth : E 3=14 ∧ carry E 4=1 ∧ carry E (M-4)=1 := by omega
  have dFourth : D 3=9 ∧ carry D 4=0 ∧ carry D (M-4)=1 := by omega
  have fOrdFour : carry F 4=0 := by omega

  have pData := held.1.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroNinePortsAt] at pData
  obtain ⟨pRoom,pWidth,pAd,pGrow,pMap,pHead,_pSecond,_pThird,
    _pOrdOne,_pOrdTwo,_pOrdThree,_pRefOne,_pRefTwo,
    _pDelayOne,_pDelayTwo,_pDelayThree,_gFourth,_pFourthOrdinary,
    _pRefFourth,pDelayFour,_fLower,_fUpper,gFourth,
    gOrdFour,_gRefThree,_fgBound,pOrdFour,pRelation⟩ := pData
  change 4≤N at pRoom
  change N+1=J at pWidth
  change Admissible N P at pAd
  change carry P N=1 at pGrow
  change (∀ j, nextColumns P N j=G j) at pMap
  change P 0=9 at pHead
  change extended P N (N-4)=(P 3+carry P (N-4))%10 at pDelayFour
  change G 3=F 3 at gFourth
  change carry G 4=0 at gOrdFour
  change carry P 4=lambda at pOrdFour
  change P 3+1=F 3+9*lambda at pRelation
  have lambdaBit : lambda≤1 :=
    carry_bounded P N pAd.2.2.1 (N-3) (by omega)
  have pFourthModes : (lambda=0 ∧ P 3=5) ∨ (lambda=1 ∧ P 3=14) := by omega
  have pWide : 5≤N := by
    by_cases four : N=4
    · have mirror := pAd.2.2.2.1 0 (by omega)
      rw [show N-1-0=3 by omega] at mirror
      rcases pFourthModes with low | high <;> omega
    · omega
  have gDelay := folded_delay_update G J 3 (by omega) gAd.2.2.2.1
  rw [show J-1-3=J-4 by omega] at gDelay
  have gRefFour := carry_bounded G J gAd.2.2.1 (J-4) (by omega)
  have actualGDelay : extended G J (J-4)=6+carry G (J-4) := by omega
  have pFive := actual_grow_cell P N 4 (G 4) pAd (by omega) pGrow (pMap 4)
  have gFive := actual_grow_cell G J 4 (F 4) gAd (by omega) gGrow (gMap 4)
  rcases pFive with ⟨pBound,pLo,pHi,pLoNext,pHiNext,pOrd,pRef,pDelayed,pOut⟩
  rcases gFive with ⟨gBound,gLo,gHi,gLoNext,gHiNext,gOrd,gRef,gDelayed,gOut⟩
  have gFifthUpper : G 4≤15 := by
    rcases pFourthModes with low | high <;> omega
  have fFifthUpper : F 4≤16 := by omega

  have fFive := actual_flat_cell F M 4 (E 4) fAd (by omega) fFlat (fMap 4)
  have eFive := actual_flat_cell E M 4 (D 4) eAd (by omega) eFlat (eMap 4)
  have dFive := actual_flat_cell D M 4 (C 4) dAd (by omega) dFlat (dMap 4)
  rcases fFive with ⟨fBound,fLo,fHi,fLoNext,fHiNext,fOrd,fRef,fOut⟩
  rcases eFive with ⟨eBound,eLo,eHi,eLoNext,eHiNext,eOrd,eRef,eOut⟩
  rcases dFive with ⟨dBound,dLo,dHi,dLoNext,dHiNext,dOrd,dRef,dOut⟩
  have eFifthUpper : E 4≤13 := by omega
  have dFifthUpper : D 4≤8 := by omega
  omega

end Direct196Nongrowth.ActualFourteenSixteenC14EighteenLateOneFifth
