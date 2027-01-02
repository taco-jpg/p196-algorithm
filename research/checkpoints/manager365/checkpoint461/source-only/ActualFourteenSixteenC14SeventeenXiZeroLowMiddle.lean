import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded

/- SOURCE_ONLY_UNCOMPILED.
The whole selected45d fifteen-input result remains first.
The retained low C reflected-sixth / low W reflected-seventh branch still
has P(u-15)6=3. Actual index8 cells give P(u-15)7=9 or10; the SAME older
growing/flat chain then gives old H(u-7)5=3. Existing OlderSixthAt yields
Qold(u-6)5=13 and Pold(u-5)4=11, with both next reflected cuts retained.
This is a necessary history restriction, not an exclusion of that branch.
The high P6=15 branch, low W-cut1 and guarded A4=9 remain unchanged.
The withdrawn W-cut1/P6<=8 assertion and rejected generic0edc are not used.
-/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroLowMiddle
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


open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenFifthExcluded



open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenHighRange

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenEarlierOneExcluded

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroWindow
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenLateOneExcluded

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroThreeExcluded

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroHighExcluded

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNineTarget

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroOneExcluded

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroZeroTarget

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNeutralTarget

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNext

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthNineExcluded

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

private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_representation (t : Nat) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 t) e (ActualWidth t) ∧
      (∀ i, i < ActualWidth t →
        columnSum e (ActualWidth t) i = ActualColumns t i) := by
  exact iterPairs_representation 196 SeedDigits (columnSum SeedDigits 3) 3 t
    seed_canonical (fun _ _ => rfl)

private theorem actual_column_alignment
    (s K : Nat) (v : Nat → Nat)
    (canonical : Canonical (orbit 196 s) v K) :
    K=ActualWidth s ∧
      ∀ j, j<K → columnSum v K j=ActualColumns s j := by
  obtain ⟨e,represented,columns⟩ := actual_representation s
  have same := SevenColumnKernel.PalindromeBridge.canonical_unique canonical represented
  refine ⟨same.1,?_⟩
  intro j room
  have reflectedRoom : K-1-j<K := by omega
  calc
    columnSum v K j=columnSum e K j := by
      simp only [columnSum,reflected]
      rw [same.2 j room,same.2 (K-1-j) reflectedRoom]
    _=columnSum e (ActualWidth s) j := by rw [same.1]
    _=ActualColumns s j := columns j (by omega)

private theorem same_actual_older_three_seventh
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fFour : ActualColumns (u-13) 3=4)
    (oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)
    (lambdaZero : carry (ActualColumns (u-15)) (ActualWidth (u-15)-3)=0)
    (pTen : ActualColumns (u-15) 4=10) :
    ActualColumns (u-15) 5=17 →
    ActualColumns (u-15) 6=3 →
    (ActualColumns (u-15) 7=9 ∨ ActualColumns (u-15) 7=10) →
    ActualColumns (u-7) 5=3 := by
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


  have bFifth : Bold 4=9 := by
    have ports := whole.2
    dsimp only [OlderFourFifthAt] at ports
    exact ports.2.2.2.2.2.2.1
  have cFive := actual_flat_cell Cold Z 4 (Bold 4) cAd
    (by omega) cFlat (cMap 4)
  have dFive := actual_flat_cell Dold Z 4 (Cold 4) dAd
    (by omega) dFlat (dMap 4)
  have eFive := actual_flat_cell Eold Z 4 (Dold 4) eAd
    (by omega) eFlat (eMap 4)
  have fFive := actual_flat_cell F Z 4 (Eold 4) fAd
    (by omega) fFlat (fMap 4)
  rcases cFive with ⟨_cFiveBound,_cFiveLo,_cFiveHi,_cFiveLoNext,cFiveHiNext,
    cFiveOrd,cFiveRef,cFiveEmit⟩
  rcases dFive with ⟨_dFiveBound,_dFiveLo,_dFiveHi,_dFiveLoNext,dFiveHiNext,
    dFiveOrd,dFiveRef,dFiveEmit⟩
  rcases eFive with ⟨_eFiveBound,_eFiveLo,_eFiveHi,_eFiveLoNext,eFiveHiNext,
    eFiveOrd,eFiveRef,eFiveEmit⟩
  rcases fFive with ⟨_fFiveBound,_fFiveLo,_fFiveHi,_fFiveLoNext,fFiveHiNext,
    fFiveOrd,fFiveRef,fFiveEmit⟩
  have fOrdFour : carry F 4=0 := by omega
  have cModes : Cold 4=9 ∨ Cold 4=14 := by omega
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

  change lambda=0 at lambdaZero
  have nRoomFive : 5≤N := by
    by_cases wide : 5≤N
    · exact wide
    · have narrow : N=4 := by omega
      have mirror := pAd.2.2.2.1 3 (by omega)
      rw [show N-1-3=0 by omega] at mirror
      omega
  have fFifthModes : F 4=4 ∨ F 4=7 ∨ F 4=8 ∨ F 4=9 := by
    rcases cModes with nine | fourteen <;> omega
  have pFive := actual_grow_cell Polder N 4 (Gold 4) pAd
    (by omega) pGrow (pMap 4)
  have gFive := actual_grow_cell Gold J 4 (F 4) gAd
    (by omega) gGrow (gMap 4)
  rcases pFive with ⟨pFiveBound,_pFiveLo,pFiveHi,_pFiveLoNext,pFiveHiNext,
    _pFiveOrd,pFiveRef,_pFiveDelay,pFiveEmit⟩
  rcases gFive with ⟨gFiveBound,_gFiveLo,gFiveHi,_gFiveLoNext,gFiveHiNext,
    _gFiveOrd,gFiveRef,_gFiveDelay,gFiveEmit⟩
  have gDelayFour := folded_delay_update Gold J 3 (by omega) gAd.2.2.2.1
  rw [show J-1-3=J-4 by omega] at gDelayFour
  have pDelayExact : extended Polder N (N-4)=3+rho := by omega
  have gDelayExact : extended Gold J (J-4)=4+carry Gold (J-4) := by omega
  have pBoundary : Polder 4=0 ∨ Polder 4=1 ∨ Polder 4=2 ∨
      Polder 4=9 ∨ Polder 4=10 ∨ Polder 4=11 ∨ Polder 4=18 := by
    rcases fFifthModes with four | seven | eight | nine <;> omega
  have nRoomSix : 6≤N := by
    by_cases wide : 6≤N
    · exact wide
    · have narrow : N=5 := by omega
      have mirror := pAd.2.2.2.1 3 (by omega)
      rw [show N-1-3=1 by omega] at mirror
      omega
  have pSix := actual_grow_cell Polder N 5 (Gold 5) pAd
    (by omega) pGrow (pMap 5)
  have gSix := actual_grow_cell Gold J 5 (F 5) gAd
    (by omega) gGrow (gMap 5)
  have bSix := actual_grow_cell Bold Z 5 (Aold 5) bAd
    (by omega) bGrow (bMap 5)
  have cSix := actual_flat_cell Cold Z 5 (Bold 5) cAd
    (by omega) cFlat (cMap 5)
  have dSix := actual_flat_cell Dold Z 5 (Cold 5) dAd
    (by omega) dFlat (dMap 5)
  have eSix := actual_flat_cell Eold Z 5 (Dold 5) eAd
    (by omega) eFlat (eMap 5)
  have fSix := actual_flat_cell F Z 5 (Eold 5) fAd
    (by omega) fFlat (fMap 5)
  rcases pSix with ⟨p6Bound,_p6Lo,p6Hi,_p6LoNext,p6HiNext,
    _p6Ord,p6Ref,_p6Delay,p6Emit⟩
  rcases gSix with ⟨g6Bound,_g6Lo,g6Hi,_g6LoNext,g6HiNext,
    _g6Ord,g6Ref,_g6Delay,g6Emit⟩
  rcases bSix with ⟨b6Bound,_b6Lo,b6Hi,_b6LoNext,b6HiNext,
    _b6Ord,b6Ref,_b6Delay,_b6Emit⟩
  rcases cSix with ⟨c6Bound,_c6Lo,c6Hi,_c6LoNext,c6HiNext,
    _c6Ord,c6Ref,c6Emit⟩
  rcases dSix with ⟨d6Bound,_d6Lo,d6Hi,_d6LoNext,d6HiNext,
    _d6Ord,d6Ref,d6Emit⟩
  rcases eSix with ⟨e6Bound,_e6Lo,e6Hi,_e6LoNext,e6HiNext,
    _e6Ord,e6Ref,e6Emit⟩
  rcases fSix with ⟨f6Bound,_f6Lo,f6Hi,_f6LoNext,f6HiNext,
    _f6Ord,f6Ref,f6Emit⟩
  have oldFifth := whole.2
  dsimp only [OlderFourFifthAt] at oldFifth
  have bRefFive : carry Bold (Z-5)=1 := by omega
  have bDelayFive := folded_delay_update Bold Z 4 (by omega) bAd.2.2.2.1
  rw [show Z-1-4=Z-5 by omega] at bDelayFive
  have bDelayFiveZero : extended Bold Z (Z-5)=0 := by omega
  change Polder 4=10 at pTen
  have gFifth : Gold 4=4 ∧ carry Gold 5=0 ∧
      extended Gold J (J-5)=4+carry Gold (J-5) := by omega
  have fFifth : F 4=8 := by omega
  have oldPorts :
      Eold 4=17 ∧ carry Eold 5=1 ∧ carry Eold (Z-5)=0 ∧
      Dold 4=14 ∧ carry Dold 5=1 ∧ carry Dold (Z-5)=1 ∧
      Cold 4=9 ∧ carry Cold 5=0 ∧ carry Cold (Z-5)=1 ∧
      carry F 5=0 ∧ carry F (Z-5)=1 := by
    rcases cModes with nine | fourteen <;> omega
  have cLower : 9≤Cold 5 := by omega
  have dLower : 14≤Dold 5 := by omega
  have eRange : 6≤Eold 5 ∧ Eold 5≤8 := by omega
  have fRange : F 5=13 ∨ F 5=14 := by omega
  have gUpper : Gold 5≤10 := by omega
  have gNeutral : Gold 5=9 := by omega
  intro pSeventeen pThree pNext
  change Polder 5=17 at pSeventeen
  change Polder 6=3 at pThree
  change Polder 7=9 ∨ Polder 7=10 at pNext
  have nRoomSeven : 7≤N := by
    by_cases wide : 7≤N
    · exact wide
    · have narrow : N=6 := by omega
      have mirror := pAd.2.2.2.1 5 (by omega)
      rw [show N-1-5=0 by omega] at mirror
      omega
  have nRoomEight : 8≤N := by
    by_cases wide : 8≤N
    · exact wide
    · have narrow : N=7 := by omega
      have mirror := pAd.2.2.2.1 6 (by omega)
      rw [show N-1-6=0 by omega] at mirror
      omega
  have bWidth : Z+1=V := _bWidth
  have previousRows := previous
  dsimp only [GrowingFifteenPreviousAt] at previousRows
  obtain ⟨_hRoom,_hAd,_hWidth,_hGrow,_hMap,_hHead,_hSecond,
    _hOrdTwo,_hThird,_hOrdThree,_hFourth,_hOrdFour,_hFifth,
    _aWidth,aAd,aFlat,aMap,_aHead,_aOrdOne,_aRefOne,_aSecond,
    _aOrdTwo,_aRefTwo,_aThird,_aOrdThree,_aRefThree,_aOrdFour,
    _aFourthModes⟩ := previousRows
  change Admissible V Aold at aAd
  change carry Aold V=0 at aFlat
  change (∀ j, nextColumns Aold V j=H j) at aMap
  /- Polder/Gold have widths N/J with N+1=J.
     F/Eold/Dold/Cold/Bold have width Z=J+1.
     Bold grows to Aold at width V=Z+1; Aold is flat into H.
     The Polder width7 reflection is excluded before index7. -/
  have pSeven := actual_grow_cell Polder N 6 (Gold 6) pAd
    (by omega) pGrow (pMap 6)
  have gSeven := actual_grow_cell Gold J 6 (F 6) gAd
    (by omega) gGrow (gMap 6)
  have fSeven := actual_flat_cell F Z 6 (Eold 6) fAd
    (by omega) fFlat (fMap 6)
  have eSeven := actual_flat_cell Eold Z 6 (Dold 6) eAd
    (by omega) eFlat (eMap 6)
  have dSeven := actual_flat_cell Dold Z 6 (Cold 6) dAd
    (by omega) dFlat (dMap 6)
  have cSeven := actual_flat_cell Cold Z 6 (Bold 6) cAd
    (by omega) cFlat (cMap 6)
  have bSeven := actual_grow_cell Bold Z 6 (Aold 6) bAd
    (by omega) bGrow (bMap 6)
  have aSix := actual_flat_cell Aold V 5 (H 5) aAd
    (by omega) aFlat (aMap 5)
  have aSeven := actual_flat_cell Aold V 6 (H 6) aAd
    (by omega) aFlat (aMap 6)
  rcases pSeven with ⟨p7Bound,_p7Lo,p7Hi,_p7LoNext,p7HiNext,
    p7Ord,p7Ref,p7Delay,p7Emit⟩
  rcases gSeven with ⟨g7Bound,_g7Lo,g7Hi,_g7LoNext,g7HiNext,
    g7Ord,g7Ref,g7Delay,g7Emit⟩
  rcases fSeven with ⟨f7Bound,_f7Lo,f7Hi,_f7LoNext,f7HiNext,
    f7Ord,f7Ref,f7Emit⟩
  rcases eSeven with ⟨e7Bound,_e7Lo,e7Hi,_e7LoNext,e7HiNext,
    e7Ord,e7Ref,e7Emit⟩
  rcases dSeven with ⟨d7Bound,_d7Lo,d7Hi,_d7LoNext,d7HiNext,
    d7Ord,d7Ref,d7Emit⟩
  rcases cSeven with ⟨c7Bound,_c7Lo,c7Hi,_c7LoNext,c7HiNext,
    c7Ord,c7Ref,c7Emit⟩
  rcases bSeven with ⟨b7Bound,_b7Lo,b7Hi,_b7LoNext,b7HiNext,
    b7Ord,b7Ref,b7Delay,b7Emit⟩
  rcases aSix with ⟨a6Bound,_a6Lo,a6Hi,_a6LoNext,a6HiNext,
    a6Ord,a6Ref,a6Emit⟩
  rcases aSeven with ⟨a7Bound,_a7Lo,a7Hi,_a7LoNext,a7HiNext,
    a7Ord,a7Ref,a7Emit⟩
  have pEight := actual_grow_cell Polder N 7 (Gold 7) pAd
    (by omega) pGrow (pMap 7)
  have gEight := actual_grow_cell Gold J 7 (F 7) gAd
    (by omega) gGrow (gMap 7)
  have fEight := actual_flat_cell F Z 7 (Eold 7) fAd
    (by omega) fFlat (fMap 7)
  have eEight := actual_flat_cell Eold Z 7 (Dold 7) eAd
    (by omega) eFlat (eMap 7)
  have dEight := actual_flat_cell Dold Z 7 (Cold 7) dAd
    (by omega) dFlat (dMap 7)
  rcases pEight with ⟨p8Bound,_p8Lo,p8Hi,_p8LoNext,p8HiNext,
    p8Ord,p8Ref,p8Delay,p8Emit⟩
  rcases gEight with ⟨g8Bound,_g8Lo,g8Hi,_g8LoNext,g8HiNext,
    g8Ord,g8Ref,g8Delay,g8Emit⟩
  rcases fEight with ⟨f8Bound,_f8Lo,f8Hi,_f8LoNext,f8HiNext,
    f8Ord,f8Ref,f8Emit⟩
  rcases eEight with ⟨e8Bound,_e8Lo,e8Hi,_e8LoNext,e8HiNext,
    e8Ord,e8Ref,e8Emit⟩
  rcases dEight with ⟨d8Bound,_d8Lo,d8Hi,_d8LoNext,d8HiNext,
    d8Ord,d8Ref,d8Emit⟩
  have pSixPorts :
      carry Polder 6=1 ∧ carry Polder (N-5)=1 ∧
      carry Polder (N-6)=0 ∧ extended Polder N (N-6)=7 ∧
      carry Polder 7=0 := by omega
  have gSixPorts :
      Gold 6=11 ∧ carry Gold (J-6)=1 ∧ carry Gold (J-5)=1 ∧
      carry Gold 6=0 ∧ extended Gold J (J-6)=0 ∧ carry Gold 7=1 := by omega
  have fSixPorts :
      F 5=14 ∧ F 6=1 ∧ carry F 6=1 ∧ carry F 7=0 := by omega
  have pDelaySeven :
      extended Polder N (N-7)=3+carry Polder (N-7) := by omega
  have sevenths :
      (Polder 7=9 ∧ Gold 7=12+carry Polder (N-7) ∧
        carry Gold (J-7)=1 ∧ F 7=5+carry Polder (N-7)) ∨
      (Polder 7=10 ∧ carry Polder (N-7)=1 ∧ Gold 7=4 ∧
        carry Gold (J-7)=0 ∧ F 7=6) := by
    rcases pNext with nine | ten
    · left
      have goldHigh : carry Gold (J-7)=1 := by omega
      exact ⟨nine,by omega,goldHigh,by omega⟩
    · right
      exact ⟨ten,by omega,by omega,by omega,by omega⟩
  have fSevenRange : 5≤F 7 ∧ F 7≤6 := by
    rcases sevenths with nine | ten <;> omega
  have fNextRef : carry F (Z-7)=0 := by omega
  have eSixPorts :
      Eold 5=8 ∧ carry Eold 6=0 ∧ Eold 6=3 ∧
      carry Eold (Z-6)=0 ∧ carry Eold 7=0 := by omega
  have eSevenRange : 10≤Eold 7 ∧ Eold 7≤13 := by omega
  have eNextRef : carry Eold (Z-7)=1 := by omega
  have dSixPorts :
      Dold 5=17 ∧ carry Dold 6=1 ∧ Dold 6=7 ∧
      carry Dold (Z-6)=0 ∧ carry Dold 7=0 := by omega
  have dSevenUpper : Dold 7≤7 := by omega
  have dNextRef : carry Dold (Z-7)=0 := by omega
  have cSixPorts :
      Cold 5=15 ∧ carry Cold 6=1 ∧ Cold 6=15 ∧
      carry Cold (Z-6)=1 := by omega
  have bSixPorts :
      Bold 5=11 ∧ carry Bold 6=1 ∧
      Bold 6=11+carry Cold (Z-7) ∧ carry Bold (Z-6)=1 ∧
      extended Bold Z (Z-6)=2 := by omega
  have aSixPorts :
      Aold 5=1 ∧ carry Aold 5=1 ∧
      Aold 6=4+carry Cold (Z-7) ∧ carry Aold (V-6)=0 := by omega
  change H 5=3
  omega

def C14XiZeroLowMiddleAt (u : Nat) : Prop :=
  let P := ActualColumns (u-15)
  let Q := ActualColumns (u-16)
  let N := ActualWidth (u-15)
  let H := ActualColumns (u-7)
  let Qold := ActualColumns (u-6)
  let Pold := ActualColumns (u-5)
  let V := ActualWidth (u-7)
  let Jold := ActualWidth (u-5)
  P 6=3 ∧ P 7=9+carry Q (N-8) ∧ H 5=3 ∧
  carry H (V-4)=0 ∧ carry H (V-5)=0 ∧ carry H 6=0 ∧
  Qold 5=13 ∧ carry Qold (Jold-5)=1 ∧ carry Qold 6=1 ∧
  Pold 4=11 ∧ Pold 5=6+carry Qold (Jold-6) ∧
  carry Qold (Jold-6)≤1

theorem same_supplied_c14_seventeen_zero_low_middle(u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (K J : Nat) (v w c : Nat → Nat)
    (rows : C14SuppliedRows (u-20) K J v w c) :
    (((((((((((((((((((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
          (columnSum v K) (columnSum w K) (columnSum c J)))) ∧ ActualColumns (u-7) 5≠18) ∧ OlderSeventeenBoundsAt u) ∧ ActualColumns (u-7) 5≤16) ∧ ActualColumns (u-7) 5≤14) ∧ ActualColumns (u-15) 4≠1) ∧
    C14XiZeroSourcePortsAt K J (columnSum v K) (columnSum w K) (columnSum c J)) ∧ columnSum c J 3=12) ∧ (columnSum c J 4=6 ∨ columnSum c J 4=7) ∧
      carry (columnSum c J) (J-4)=0 ∧ carry (columnSum c J) 5=0) ∧
      (columnSum v K 4=9 → C14XiZeroNineTargetAt u K J v c)) ∧ columnSum v K 4≠1) ∧
      (columnSum v K 4=0 → C14XiZeroZeroTargetAt u K J v c)) ∧
      (columnSum v K 4=0 → C14XiZeroZeroNeutralAt u K J v w c)) ∧
      (columnSum v K 4=0 → C14XiZeroZeroNextAt u K J v w c)) ∧
      (columnSum v K 4=0 → ActualColumns (u-15) 6≠9)) ∧
      (columnSum v K 4=0 →
        carry (columnSum c J) (J-6)=0 →
        carry (columnSum w K) (K-7)=0 →
        C14XiZeroLowMiddleAt u) := by
  have whole := same_supplied_c14_seventeen_zero_sixth_nine_excluded u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero K J v w c rows
  refine ⟨whole,?_⟩
  intro targetZero sourceCut middleCut
  have neutralParent := whole.1.1
  have neutralData := neutralParent.2 targetZero
  dsimp only [C14XiZeroZeroNeutralAt] at neutralData
  have zeroTarget := neutralParent.1.2 targetZero
  dsimp only [C14XiZeroZeroTargetAt] at zeroTarget
  obtain ⟨pTen,pSeventeen,pNextNot,aNine,sourceFifth,cEleven,cSeventh⟩ := zeroTarget
  have lowWhole := same_original_c14_seventeen_zero_d8_low u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero
  let A := ActualColumns (u-20)
  let T := ActualColumns (u-19)
  let S := ActualColumns (u-18)
  let R := ActualColumns (u-17)
  let Q := ActualColumns (u-16)
  let P := ActualColumns (u-15)
  let L := ActualWidth (u-20)
  let M := ActualWidth (u-18)
  let Rwidth := ActualWidth (u-17)
  let N := ActualWidth (u-15)
  have originalSeventeen := seventeen
  have originalXiZero := xiZero
  simp only [Nat.sub_sub] at zero seventeen xiZero
  change carry S (M-2)=0 at zero
  change A 3=17 at seventeen
  change carry T (M-4)=0 at xiZero
  change Q 1=14 at alphaFourteen

  have old := lowWhole.1.1.1
  have forward := old.1.2.2.1
  dsimp only [C14HighForwardCutsAt] at forward
  simp only [Nat.sub_sub] at forward
  have selected := forward.1 seventeen
  have lambdaZero : carry P (N-3)=0 := selected.1
  have rFourth : R 3=5 := by omega
  have selectedCuts := old.1.2.2.2.1 originalSeventeen
  have qRefFourth : carry Q (N-4)=0 := selectedCuts.1
  have rRefFourth : carry R (Rwidth-4)=1 := (selectedCuts.2 originalXiZero).1

  have fourData := held.1.1.1.2 secondOne previous epsilonZero
  dsimp only [EightZeroFlatFourPortsAt] at fourData
  obtain ⟨_qRoom,_qWidth,qAd,qFlat,qMap,_qHead,_qOrdOne,_qRefOne,
    _qRefTwo,_qOrdThree,_qFourthCell,qModes⟩ := fourData
  change Admissible N Q at qAd
  change carry Q N=0 at qFlat
  change (∀ j, nextColumns Q N j=P j) at qMap
  have qOrdFour : carry Q 4=1 := by
    rcases qModes with nine | fourteen <;> omega

  have full := held.2 secondOne previous epsilonZero
  have rHistory := full.1.1
  dsimp only [EightZeroFourHistoryPortsAt] at rHistory
  obtain ⟨rAd,rMap,_qRanges,rModes⟩ := rHistory
  change Admissible Rwidth R at rAd
  change (∀ j, nextColumns R Rwidth j=Q j) at rMap
  have rFlatData : carry R Rwidth=0 ∧ Rwidth=N ∧ carry R 4=0 := by
    rcases rModes with flat | growing
    · obtain ⟨flat,width,_head,_ordOne,_refOne,modes⟩ := flat
      rcases modes with nine | fourteen <;> omega
    · omega
  obtain ⟨rFlat,rWidth,rOrdFour⟩ := rFlatData
  have rAdN : Admissible N R := by simpa only [rWidth] using rAd
  have rMapN : ∀ j, nextColumns R N j=Q j := by
    simpa only [rWidth] using rMap
  have rFlatN : carry R N=0 := by simpa only [rWidth] using rFlat
  have rRefFourN : carry R (N-4)=1 := by
    simpa only [rWidth] using rRefFourth

  have fourteen := full.2 alphaFourteen
  have sHistory := fourteen.1.1
  have sSecond := fourteen.1.2.2
  have tHistory := fourteen.2.1
  have fourthHistory := fourteen.2.2.1
  dsimp only [TwoSevenSevenGrowingAt] at sHistory
  dsimp only [ElevenFiveFourteenPortsAt] at tHistory
  dsimp only [GrowingFourteenFourthAt] at fourthHistory
  simp only [Nat.sub_sub] at sHistory sSecond tHistory fourthHistory
  change S 1=5 at sSecond
  obtain ⟨_rRoom,mRoom,mWidth,sAd,sGrow,sMap,_sHead,_sOrdOne,
    _alphaBit,_betaBit,_etaBit,_sSecond,_sOrdTwo,_sOrdThree,sOrdFour,
    _sDelayOne,_sDelayTwo,_sRefFourth,sDelayFour,sModes⟩ := sHistory
  change 5≤M at mRoom
  change M+1=Rwidth at mWidth
  change Admissible M S at sAd
  change carry S M=1 at sGrow
  change (∀ j, nextColumns S M j=R j) at sMap
  change carry S 4=carry S (M-3) at sOrdFour
  change extended S M (M-4)=(S 3+carry S (M-4))%10 at sDelayFour
  have etaZero : carry S (M-3)=0 := by omega
  have sOrdFourZero : carry S 4=0 := by omega
  have sFourth : S 3=3 := by
    rcases sModes with low | firstHigh | secondHigh <;> omega
  have mRoomSix : 6≤M := by
    by_cases wide : 6≤M
    · exact wide
    · have narrow : M=5 := by omega
      have mirror := sAd.2.2.2.1 1 (by omega)
      rw [show M-1-1=3 by omega] at mirror
      omega

  change P 4=10 at pTen
  change P 5=17 at pSeventeen
  change P 6≠0 at pNextNot
  have sameSeventeen : ActualColumns (u-20) 3=17 := seventeen
  have bounded := same_actual_c14_seventeen_fifth_le_nine
    (u-20) K J v w c rows sameSeventeen
  have aligned := actual_column_alignment (u-20) K v rows.aCanonical
  have aWidth : K=L := bounded.2.1
  have sourceRoom := bounded.1.2.sourceRoom
  have targetWidth := rows.width
  have aRoom : 8≤L := by omega
  have aZero : A 4=0 := by
    have same := aligned.2 4 (by omega)
    omega
  have aFifthSame : columnSum v K 5=A 5 := aligned.2 5 (by omega)
  have aNineActual : A 5=9 := by omega
  have aSixthSame : columnSum v K 6=A 6 := aligned.2 6 (by omega)
  let C := columnSum c J
  let W := columnSum w K
  have cAd : Admissible J C :=
    NormalizationBridge.canonical_admissible _ _ _ rows.cCanonical
  have wAd : Admissible K W :=
    NormalizationBridge.canonical_admissible _ _ _ rows.wCanonical
  have highWhole := neutralParent.1.1.1.1
  have ports := highWhole.1.1.2
  dsimp only [C14XiZeroSourcePortsAt] at ports
  obtain ⟨_sourceRoom,_cThirdModes,_targetModes,epsilonBit,etaBit,zetaBit,
    tauBit,cSixthBound,paired,sourceReflected,sourceOrdinary,
    sourceDelayed,joined,middleReflected,middleOrdinary,targetJoined,
    zeroRange,_oneRange,_nineRange,_notNine,_notEighteen⟩ := ports
  have sourceFourth : C 3=12 := highWhole.1.2
  have sourceRefFour : carry C (J-4)=0 := highWhole.2.2.1
  have sourceOrdFive : carry C 5=0 := highWhole.2.2.2
  have selectedMiddle :
      W 4=10 ∧ carry W 5=1 ∧ carry W (K-5)=0 ∧ C 4=7 := by
    rcases paired with low | nine <;> omega
  have zeroAllowed := zeroRange targetZero
  change C 4=7 at sourceFifth
  change C 5=11 at cEleven
  change (C 6=0 ∧ carry C (J-6)=0) ∨
    (C 6=9 ∧ (carry C (J-6)=0 ∨ carry C (J-6)=1)) at cSeventh
  have cNine : C 6=9 := neutralData.1
  have nextData := whole.1.2 targetZero
  dsimp only [C14XiZeroZeroNextAt] at nextData
  have sourceNextUpper : C 7≤9 := nextData.1
  have sourceWide : 10≤J := by
    have cHead : C 0=16 := rows.cHead
    have cThird : C 2=14 := rows.cThird
    by_cases wide : 10≤J
    · exact wide
    · by_cases seven : J=7
      · have mirror := cAd.2.2.2.1 6 (by omega)
        rw [show J-1-6=0 by omega] at mirror
        omega
      · by_cases eight : J=8
        · have mirror := cAd.2.2.2.1 5 (by omega)
          rw [show J-1-5=2 by omega] at mirror
          omega
        · have nine : J=9 := by omega
          have mirror := cAd.2.2.2.1 5 (by omega)
          rw [show J-1-5=3 by omega] at mirror
          omega
  have canonicalNext : 1≤C 7 ∧ C 7≤9 := ⟨neutralData.2.1,sourceNextUpper⟩
  have aSeventhSame : columnSum v K 7=A 7 := aligned.2 7 (by omega)

  obtain ⟨_mRoom,tWidth,_lRoom,lWidth,tAd,tFlat,tMap,_tHead,_tOrdOne,
    _tRefOne,_tSecond,_tOrdTwo,_tRefTwo,_tThird,_tOrdThree,_tRefThree,
    aAd,aGrow,aMap,_aHead,_aOrdOne,_epsilonBit,deltaBit,_zetaBit,
    _kappaBit,_xiBit,_aSecond,_aOrdTwo,_aDelayOne,_aDelayTwo,_aThird,
    _aOrdThree,_aDelayThree,_sFourth,_tOrdFour,_tRefFourth,_tFourth,
    aOrdFour,_aRefThree,aDelayFour⟩ := tHistory
  change L+1=M at lWidth
  change Admissible M T at tAd
  change carry T M=0 at tFlat
  change (∀ j, nextColumns T M j=S j) at tMap
  change Admissible L A at aAd
  change carry A L=1 at aGrow
  change (∀ j, nextColumns A L j=T j) at aMap
  change carry A (L-2)≤1 at deltaBit
  change carry A 4=(A 3+carry A (L-2))/10 at aOrdFour
  change extended A L (L-4)=(A 3+carry A (L-4))%10 at aDelayFour
  have aOrdFourOne : carry A 4=1 := by omega
  have tOrdFourOne : carry T 4=1 := by omega
  have sDelayFourExact : extended S M (M-4)=3+carry S (M-4) := by omega
  have aRefFourBit := carry_bounded A L aAd.2.2.1 (L-4) (by omega)
  have aDelayFourExact : extended A L (L-4)=7+carry A (L-4) := by omega

  have aFive := actual_grow_cell A L 4 (T 4) aAd
    (by omega) aGrow (aMap 4)
  have aSix := actual_grow_cell A L 5 (T 5) aAd
    (by omega) aGrow (aMap 5)
  have tFive := actual_flat_cell T M 4 (S 4) tAd
    (by omega) tFlat (tMap 4)
  have tSix := actual_flat_cell T M 5 (S 5) tAd
    (by omega) tFlat (tMap 5)
  have sFive := actual_grow_cell S M 4 (R 4) sAd
    (by omega) sGrow (sMap 4)
  have sSix := actual_grow_cell S M 5 (R 5) sAd
    (by omega) sGrow (sMap 5)
  have rFive := actual_flat_cell R N 4 (Q 4) rAdN
    (by omega) rFlatN (rMapN 4)
  have rSix := actual_flat_cell R N 5 (Q 5) rAdN
    (by omega) rFlatN (rMapN 5)
  have qFive := actual_flat_cell Q N 4 (P 4) qAd
    (by omega) qFlat (qMap 4)
  have qSix := actual_flat_cell Q N 5 (P 5) qAd
    (by omega) qFlat (qMap 5)
  rcases aFive with ⟨a5Bound,_a5Lo,a5Hi,_a5LoNext,a5HiNext,
    a5Ord,a5Ref,a5Delay,a5Emit⟩
  rcases aSix with ⟨a6Bound,_a6Lo,a6Hi,_a6LoNext,a6HiNext,
    a6Ord,a6Ref,_a6Delay,a6Emit⟩
  rcases tFive with ⟨t5Bound,_t5Lo,t5Hi,_t5LoNext,t5HiNext,
    t5Ord,t5Ref,t5Emit⟩
  rcases tSix with ⟨t6Bound,_t6Lo,t6Hi,_t6LoNext,t6HiNext,
    t6Ord,t6Ref,t6Emit⟩
  rcases sFive with ⟨s5Bound,_s5Lo,s5Hi,_s5LoNext,s5HiNext,
    s5Ord,s5Ref,s5Delay,s5Emit⟩
  rcases sSix with ⟨s6Bound,_s6Lo,s6Hi,_s6LoNext,s6HiNext,
    s6Ord,s6Ref,_s6Delay,s6Emit⟩
  rcases rFive with ⟨r5Bound,_r5Lo,r5Hi,_r5LoNext,r5HiNext,
    r5Ord,r5Ref,r5Emit⟩
  rcases rSix with ⟨r6Bound,_r6Lo,r6Hi,_r6LoNext,r6HiNext,
    r6Ord,r6Ref,_r6Emit⟩
  rcases qFive with ⟨q5Bound,_q5Lo,q5Hi,_q5LoNext,q5HiNext,
    q5Ord,q5Ref,q5Emit⟩
  rcases qSix with ⟨q6Bound,_q6Lo,q6Hi,_q6LoNext,q6HiNext,
    _q6Ord,q6Ref,_q6Emit⟩

  have aToT :
      carry A (L-4)=0 ∧ T 4=8 ∧ carry A 5=0 ∧
      extended A L (L-5)=carry A (L-5) := by omega
  have tToS :
      carry T (M-5)=1 ∧ carry T 5=0 ∧ S 4=18 ∧
      carry S 5=1 ∧ R 4=12 ∧ carry R 5=1 ∧ carry Q 5=0 := by omega
  have sDelayFive :
      extended S M (M-5)=8+carry S (M-5) := by omega
  have tNextModes : T 5=9 ∨ T 5=10 := by omega
  have sNextModes : S 5=0 ∨ S 5=1 ∨ S 5=9 := by
    rcases tNextModes with nine | ten <;> omega
  have forwardSixth :
      T 5=9 ∧ carry T 6=0 ∧ carry T (M-6)=1 ∧
      S 5=9 ∧ carry S 6=1 ∧ carry S (M-5)=0 ∧
      carry S (M-6)=0 ∧ extended S M (M-6)=9 ∧
      R 5=8 ∧ carry R 6=0 ∧ carry R (N-6)=1 ∧
      Q 5=18 ∧ carry Q 6=1 ∧ carry Q (N-6)=1 := by
    rcases sNextModes with zero | one | nine <;> omega
  have cSeven := actual_grow_cell C J 6 (W 6) cAd
    (by omega) rows.cGrow (rows.cMap.columns 6 (by omega))
  have wSeven := actual_flat_cell W K 6 (columnSum v K 6) wAd
    (by omega) rows.wFlat (rows.wMap.columns 6 (by omega))
  have aSeven := actual_grow_cell A L 6 (T 6) aAd
    (by omega) aGrow (aMap 6)
  have tSeven := actual_flat_cell T M 6 (S 6) tAd
    (by omega) tFlat (tMap 6)
  have sSeven := actual_grow_cell S M 6 (R 6) sAd
    (by omega) sGrow (sMap 6)
  have rSeven := actual_flat_cell R N 6 (Q 6) rAdN
    (by omega) rFlatN (rMapN 6)
  have qSeven := actual_flat_cell Q N 6 (P 6) qAd
    (by omega) qFlat (qMap 6)
  rcases cSeven with ⟨c7Bound,c7Lo,c7Hi,c7LoNext,c7HiNext,
    c7Ord,c7Ref,c7Delay,c7Emit⟩
  rcases wSeven with ⟨w7Bound,w7Lo,w7Hi,w7LoNext,w7HiNext,
    w7Ord,w7Ref,w7Emit⟩
  rcases aSeven with ⟨a7Bound,a7Lo,a7Hi,a7LoNext,a7HiNext,
    a7Ord,a7Ref,a7Delay,a7Emit⟩
  rcases tSeven with ⟨t7Bound,t7Lo,t7Hi,t7LoNext,t7HiNext,
    t7Ord,t7Ref,t7Emit⟩
  rcases sSeven with ⟨s7Bound,s7Lo,s7Hi,s7LoNext,s7HiNext,
    s7Ord,s7Ref,s7Delay,s7Emit⟩
  rcases rSeven with ⟨r7Bound,r7Lo,r7Hi,r7LoNext,r7HiNext,
    r7Ord,r7Ref,r7Emit⟩
  rcases qSeven with ⟨q7Bound,q7Lo,q7Hi,q7LoNext,q7HiNext,
    q7Ord,q7Ref,q7Emit⟩
  have wFifth : W 5=9 ∧ carry W 6=1 ∧ carry W (K-6)=0 := by omega
  have aNextPorts :
      carry A (L-5)=0 ∧ carry A (L-6)=0 ∧
      carry A 6=0 ∧ extended A L (L-6)=9 := by omega
  have aRange : 1≤A 6 ∧ A 6≤5 := by omega
  have wUpper : W 6≤2 := by omega
  have sLower : 5≤S 6 := by omega
  have wRange : 1≤W 6 ∧ W 6≤2 := by omega
  /- The canonical C source has width J>=9. Its flat W target uses K=J+1.
     The original actual A/T/S/R rows use L=K, M=L+1 and N=M+1.
     Each source and each target index7 domain is discharged separately. -/
  have cEight := actual_grow_cell C J 7 (W 7) cAd
    (by omega) rows.cGrow (rows.cMap.columns 7 (by omega))
  have wEight := actual_flat_cell W K 7 (columnSum v K 7) wAd
    (by omega) rows.wFlat (rows.wMap.columns 7 (by omega))
  have aEight := actual_grow_cell A L 7 (T 7) aAd
    (by omega) aGrow (aMap 7)
  have tEight := actual_flat_cell T M 7 (S 7) tAd
    (by omega) tFlat (tMap 7)
  have sEight := actual_grow_cell S M 7 (R 7) sAd
    (by omega) sGrow (sMap 7)
  have rEight := actual_flat_cell R N 7 (Q 7) rAdN
    (by omega) rFlatN (rMapN 7)
  rcases cEight with ⟨c8Bound,c8Lo,c8Hi,c8LoNext,c8HiNext,
    c8Ord,c8Ref,c8Delay,c8Emit⟩
  rcases wEight with ⟨w8Bound,w8Lo,w8Hi,w8LoNext,w8HiNext,
    w8Ord,w8Ref,w8Emit⟩
  rcases aEight with ⟨a8Bound,a8Lo,a8Hi,a8LoNext,a8HiNext,
    a8Ord,a8Ref,a8Delay,a8Emit⟩
  rcases tEight with ⟨t8Bound,t8Lo,t8Hi,t8LoNext,t8HiNext,
    t8Ord,t8Ref,t8Emit⟩
  rcases sEight with ⟨s8Bound,s8Lo,s8Hi,s8LoNext,s8HiNext,
    s8Ord,s8Ref,s8Delay,s8Emit⟩
  rcases rEight with ⟨r8Bound,r8Lo,r8Hi,r8LoNext,r8HiNext,
    r8Ord,r8Ref,r8Emit⟩
  have qEight := actual_flat_cell Q N 7 (P 7) qAd
    (by omega) qFlat (qMap 7)
  rcases qEight with ⟨q8Bound,q8Lo,q8Hi,q8LoNext,q8HiNext,
    q8Ord,q8Ref,q8Emit⟩
  change carry C (J-6)=0 at sourceCut
  change carry W (K-7)=0 at middleCut
  have aEighthSame : columnSum v K 8=A 8 := aligned.2 8 (by omega)
  /- This is the retained low C-cut / low W-cut branch.
     Its original P6=3 is preserved. Index8 is now supplied separately
     on C(J), W(K), A(L=K), T/S(M=L+1), and R(N=M+1). -/
  have cNinth := actual_grow_cell C J 8 (W 8) cAd
    (by omega) rows.cGrow (rows.cMap.columns 8 (by omega))
  have wNinth := actual_flat_cell W K 8 (columnSum v K 8) wAd
    (by omega) rows.wFlat (rows.wMap.columns 8 (by omega))
  have aNinth := actual_grow_cell A L 8 (T 8) aAd
    (by omega) aGrow (aMap 8)
  have tNinth := actual_flat_cell T M 8 (S 8) tAd
    (by omega) tFlat (tMap 8)
  have sNinth := actual_grow_cell S M 8 (R 8) sAd
    (by omega) sGrow (sMap 8)
  have rNinth := actual_flat_cell R N 8 (Q 8) rAdN
    (by omega) rFlatN (rMapN 8)
  rcases cNinth with ⟨c9Bound,c9Lo,c9Hi,c9LoNext,c9HiNext,
    c9Ord,c9Ref,c9Delay,c9Emit⟩
  rcases wNinth with ⟨w9Bound,w9Lo,w9Hi,w9LoNext,w9HiNext,
    w9Ord,w9Ref,w9Emit⟩
  rcases aNinth with ⟨a9Bound,a9Lo,a9Hi,a9LoNext,a9HiNext,
    a9Ord,a9Ref,a9Delay,a9Emit⟩
  rcases tNinth with ⟨t9Bound,t9Lo,t9Hi,t9LoNext,t9HiNext,
    t9Ord,t9Ref,t9Emit⟩
  rcases sNinth with ⟨s9Bound,s9Lo,s9Hi,s9LoNext,s9HiNext,
    s9Ord,s9Ref,s9Delay,s9Emit⟩
  rcases rNinth with ⟨r9Bound,r9Lo,r9Hi,r9LoNext,r9HiNext,
    r9Ord,r9Ref,r9Emit⟩
  have cLowPorts :
      carry C 6=1 ∧ carry C 7=1 ∧ carry C (J-7)=0 ∧
      extended C J (J-7)=9 ∧ W 6=1 := by omega
  have middleNext :
      C 7=9 ∧ carry C 8=1 ∧ carry C (J-8)=0 ∧
      extended C J (J-8)=9 ∧
      W 7=9 ∧ carry W 7=0 ∧ carry W 8=0 ∧
      carry W (K-8)=0 := by omega
  have sourceEighth :
      C 8=9 ∧ W 8=9 ∧ carry W (K-9)=0 ∧ A 8=18 := by omega
  have aNext :
      A 6=3 ∧ carry A 7=0 ∧ A 7=18 ∧
      carry A (L-7)=1 ∧ carry A 8=1 ∧ carry A (L-8)=1 ∧
      extended A L (L-7)=4 ∧ extended A L (L-8)=9 := by omega
  have tNext :
      T 6=12 ∧ carry T 7=1 ∧ T 7=12 ∧ carry T 8=1 ∧
      T 8=18 ∧ carry T (M-7)=1 ∧ carry T (M-8)=1 := by omega
  have sNext :
      S 6=5 ∧ carry S 7=0 ∧ S 7=6 ∧ carry S 8=0 ∧
      17≤S 8 ∧ S 8≤18 ∧ carry S (M-7)=0 ∧ carry S (M-8)=1 ∧
      extended S M (M-7)=5 ∧ extended S M (M-8)=7 := by omega
  have rNext :
      R 6=15 ∧ carry R 7=1 ∧ R 7=11 ∧
      14≤R 8 ∧ R 8≤15 ∧ carry R (N-7)=1 ∧ carry R (N-8)=1 := by omega
  have qNext :
      Q 6=11 ∧ carry Q 7=1 ∧ Q 7=4 ∧ carry Q (N-7)=0 := by omega
  have pSix : P 6=3 := by omega
  have pNextEquation : P 7=9+carry Q (N-8) := by omega
  have pNextModes : P 7=9 ∨ P 7=10 := by omega
  have fFour : ActualColumns (u-13) 3=4 :=
    (selectedCuts.2 originalXiZero).2
  have oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1 :=
    old.2 originalSeventeen
  have olderThree := same_actual_older_three_seventh u held secondOne previous
    epsilonZero fFour oldOne lambdaZero pTen pSeventeen pSix pNextModes

  /- This is old H at u-7, not the canonical ancestry H at u-27.
     The existing OlderSixthAt record supplies the actual H/Qold/Pold join. -/
  let H := ActualColumns (u-7)
  let Qold := ActualColumns (u-6)
  let Pold := ActualColumns (u-5)
  let V := ActualWidth (u-7)
  let Jold := ActualWidth (u-5)
  change H 5=3 at olderThree
  have sixth := lowWhole.1.2
  dsimp only [OlderSixthAt] at sixth
  have olderBounds : OlderSeventeenBoundsAt u :=
    whole.1.1.1.1.1.1.1.1.1.1.1.1.2
  have hAd : Admissible V H := previous.2.1
  have qOldAd : Admissible Jold Qold := olderBounds.qAdmissible
  have hNextBit := carry_bounded H V hAd.2.2.1 (V-6) (by omega)
  have qNextBit := carry_bounded Qold Jold qOldAd.2.2.1 (Jold-6) (by omega)
  have exactOlder :
      carry H (V-4)=0 ∧ carry H (V-5)=0 ∧ carry H 6=0 ∧
      Qold 5=13 ∧ carry Qold (Jold-5)=1 ∧ carry Qold 6=1 ∧
      Pold 4=11 ∧ Pold 5=6+carry Qold (Jold-6) := by omega
  change C14XiZeroLowMiddleAt u
  dsimp only [C14XiZeroLowMiddleAt]
  exact ⟨pSix,pNextEquation,olderThree,exactOlder.1,exactOlder.2.1,
    exactOlder.2.2.1,exactOlder.2.2.2.1,exactOlder.2.2.2.2.1,
    exactOlder.2.2.2.2.2.1,exactOlder.2.2.2.2.2.2.1,
    exactOlder.2.2.2.2.2.2.2,qNextBit⟩

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroLowMiddle
