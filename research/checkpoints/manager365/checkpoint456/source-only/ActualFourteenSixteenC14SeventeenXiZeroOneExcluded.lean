import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroNineTarget

/- SOURCE_ONLY_UNCOMPILED.
The SAME supplied A17/xi0 record excludes target index4=1.
The old P index5=9 ordinary-wrap alias is retained with 8 and 17.
Only the true forward maps remove 8/9; the surviving 17 case invokes
the existing canonical A4=1/A5=0 supplier at its exact index6.
The whole prior record is retained first; A4=0 and guarded A4=9 remain.
-/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroOneExcluded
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

private theorem same_actual_older_zero_carry_p_next
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fFour : ActualColumns (u-13) 3=4)
    (oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)
    (lambdaZero : carry (ActualColumns (u-15)) (ActualWidth (u-15)-3)=0) :
    (ActualColumns (u-15) 4=0 ∨ ActualColumns (u-15) 4=1 ∨
      ActualColumns (u-15) 4=2 ∨ ActualColumns (u-15) 4=9 ∨
      ActualColumns (u-15) 4=10 ∨ ActualColumns (u-15) 4=11 ∨
      ActualColumns (u-15) 4=18) ∧
    (ActualColumns (u-15) 4=9 → ActualColumns (u-15) 5≠18) ∧
    (ActualColumns (u-15) 4=10 → ActualColumns (u-15) 5≠9) ∧
    (ActualColumns (u-15) 4=11 →
      ActualColumns (u-15) 5=8 ∨ ActualColumns (u-15) 5=9 ∨
      ActualColumns (u-15) 5=17) := by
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
  refine ⟨pBoundary,?_,?_,?_⟩
  · intro pNine pEighteen
    change Polder 4=9 at pNine
    change Polder 5=18 at pEighteen
    have gValues : Gold 4=13 ∧ Gold 5=8 ∧ carry Gold 5=1 ∧
        carry Gold (J-5)=0 ∧ extended Gold J (J-5)=3 := by omega
    have fValues : F 4=8 ∧ F 5=12 := by omega
    have oldPorts :
        Eold 4=17 ∧ carry Eold 5=1 ∧ carry Eold (Z-5)=0 ∧
        Dold 4=14 ∧ carry Dold 5=1 ∧ carry Dold (Z-5)=1 ∧
        Cold 4=9 ∧ carry Cold 5=0 ∧ carry Cold (Z-5)=1 ∧
        carry F 5=0 ∧ carry F (Z-5)=1 := by
      rcases cModes with nine | fourteen <;> omega
    have eUpper : Eold 5≤5 := by omega
    have dUpper : Dold 5≤12 := by omega
    have cUpper : Cold 5≤6 := by omega
    have cLower : 9≤Cold 5 := by omega
    omega
  · intro pTen pNine
    change Polder 4=10 at pTen
    change Polder 5=9 at pNine
    have gValues : Gold 4=4 ∧ Gold 5≤1 ∧ carry Gold 5=0 ∧
        carry Gold (J-5)=0 ∧ extended Gold J (J-5)=4 := by omega
    have fValues : F 4=8 ∧ F 5≤5 := by omega
    have fRefFive : carry F (Z-5)=1 := by
      rcases cModes with nine | fourteen <;> omega
    omega
  · intro pEleven
    change Polder 4=11 at pEleven
    have gFifth : Gold 4=5 ∧ carry Gold 5=0 ∧
        extended Gold J (J-5)=5+carry Gold (J-5) := by omega
    have fFifth : F 4=9 := by omega
    have oldPorts :
        Eold 4=18 ∧ carry Eold 5=1 ∧ carry Eold (Z-5)=1 ∧
        Dold 4=17 ∧ carry Dold 5=1 ∧ carry Dold (Z-5)=0 ∧
        Cold 4=14 ∧ carry Cold 5=1 ∧ carry Cold (Z-5)=1 ∧
        carry F 5=0 ∧ carry F (Z-5)=0 := by
      rcases cModes with nine | fourteen <;> omega
    have bLower : 9≤Bold 5 := by omega
    have cLower : 14≤Cold 5 := by omega
    have dRange : 6≤Dold 5 ∧ Dold 5≤8 := by omega
    have eRange : Eold 5=12 ∨ Eold 5=13 := by omega
    have fSixth : F 5=6 := by omega
    /- Gold5=1 is the genuine P5=9 ordinary-wrap case.
       It is retained alongside Gold5=10 until the forward consumer. -/
    have gAliases : Gold 5=1 ∨ Gold 5=10 := by omega
    change Polder 5=8 ∨ Polder 5=9 ∨ Polder 5=17
    rcases gAliases with one | ten <;> omega


theorem same_supplied_c14_seventeen_one_excluded
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (K J : Nat) (v w c : Nat → Nat)
    (rows : C14SuppliedRows (u-20) K J v w c) :
    ((((((((((((((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
      (columnSum v K 4=9 → C14XiZeroNineTargetAt u K J v c)) ∧ columnSum v K 4≠1 := by
  have whole := same_supplied_c14_seventeen_nine_target u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero K J v w c rows
  refine ⟨whole,?_⟩
  intro targetOne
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

  have fFour : ActualColumns (u-13) 3=4 :=
    (selectedCuts.2 originalXiZero).2
  have oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1 :=
    old.2 originalSeventeen
  have nextPorts := same_actual_older_zero_carry_p_next u held secondOne
    previous epsilonZero fFour oldOne lambdaZero
  have pModes := nextPorts.1
  change P 4=0 ∨ P 4=1 ∨ P 4=2 ∨ P 4=9 ∨
    P 4=10 ∨ P 4=11 ∨ P 4=18 at pModes
  have pNineNot := nextPorts.2.1
  have pTenNot := nextPorts.2.2.1
  have pElevenNext := nextPorts.2.2.2
  change (P 4=9 → P 5≠18) at pNineNot
  change (P 4=10 → P 5≠9) at pTenNot
  change (P 4=11 → P 5=8 ∨ P 5=9 ∨ P 5=17) at pElevenNext

  have sameSeventeen : ActualColumns (u-20) 3=17 := seventeen
  have bounded := same_actual_c14_seventeen_fifth_le_nine
    (u-20) K J v w c rows sameSeventeen
  have aligned := actual_column_alignment (u-20) K v rows.aCanonical
  have aWidth : K=L := bounded.2.1
  have sourceRoom := bounded.1.2.sourceRoom
  have targetWidth := rows.width
  have aRoom : 8≤L := by omega
  have aOne : A 4=1 := by
    have same := aligned.2 4 (by omega)
    omega
  have aFifthSame : columnSum v K 5=A 5 := aligned.2 5 (by omega)
  have canonicalSeventeen : columnSum v K 3=17 := by
    have same := aligned.2 3 (by omega)
    omega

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
      carry A (L-4)=0 ∧ T 4=9 ∧ carry A 5=0 ∧
      extended A L (L-5)=1+carry A (L-5) := by omega
  have tToS :
      carry T (M-5)=0 ∧ carry T 5=1 ∧ S 4=9 := by omega
  have sToR :
      carry S (M-4)=0 ∧ carry S (M-5)=0 ∧
      carry S 5=0 ∧ extended S M (M-5)=9 ∧
      R 4=12 ∧ carry R 5=1 ∧ carry Q 5=0 := by
    rcases pModes with p0 | p1 | p2 | p9 | p10 | p11 | p18 <;> omega
  have pThree : P 4=9 ∨ P 4=10 ∨ P 4=11 := by
    rcases pModes with p0 | p1 | p2 | p9 | p10 | p11 | p18 <;> omega
  have pEleven : P 4=11 := by
    rcases pThree with nine | ten | eleven
    · have rLow : carry R (N-5)=0 ∧ carry Q (N-5)=0 := by omega
      have rNeutral : R 5=9 ∧ carry R (N-6)=0 := by omega
      have qNeutral : Q 5=9 ∧ carry Q (N-6)=0 := by omega
      have pEighteen : P 5=18 := by omega
      exact False.elim (pNineNot nine pEighteen)
    · have rLow : carry R (N-5)=0 ∧ carry Q (N-5)=1 := by omega
      have rNeutral : R 5=9 ∧ carry R (N-6)=0 := by omega
      have qNeutral : Q 5=9 ∧ carry Q (N-6)=1 := by omega
      have pNine : P 5=9 := by omega
      exact False.elim (pTenNot ten pNine)
    · exact eleven
  have pNext := pElevenNext pEleven
  have rHigh : carry R (N-5)=1 ∧ carry Q (N-5)=0 := by omega
  /- The P5=9 ordinary-wrap alternative is not dropped: like P5=8,
     its true Q/R/S/T cells force T5=0, below A's delayed inlet. -/
  have pSeventeen : P 5=17 := by
    rcases pNext with eight | nine | high
    · have lowProfile : Q 5=4 ∧ R 5=11 ∧ S 5=2 ∧ T 5=0 := by omega
      omega
    · have lowProfile : Q 5=4 ∧ R 5=11 ∧ S 5=2 ∧ T 5=0 := by omega
      omega
    · exact high
  have forwardSixth :
      Q 5=8 ∧ R 5=13 ∧ S 5=4 ∧ T 5=1 ∧
      carry T (M-6)=1 ∧ A 5=0 ∧ carry A 6=0 ∧
      extended A L (L-6)=carry A (L-6) := by omega
  have canonicalZero : columnSum v K 5=0 := by omega
  have canonicalPorts := same_c14_seventeen_one_zero
    (u-20) K J v w c rows canonicalSeventeen targetOne canonicalZero
  let C := columnSum c J
  let W := columnSum w K
  have cAd : Admissible J C :=
    NormalizationBridge.canonical_admissible _ _ _ rows.cCanonical
  have wAd : Admissible K W :=
    NormalizationBridge.canonical_admissible _ _ _ rows.wCanonical
  have sourceSixth := canonicalPorts.2.sourceSixth
  have middleSixth := canonicalPorts.2.middleSixth
  change C 5=2+9*carry C (J-5) ∧ carry C 6=carry C (J-5) ∧
    extended C J (J-6)+carry C (J-5)=2+carry C (J-6) at sourceSixth
  change W 5=9 ∧ carry W 6=1 ∧ carry W (K-6)=1 at middleSixth
  have cNextBit := carry_bounded C J cAd.2.2.1 (J-6) (by omega)
  have cDelayUpper : extended C J (J-6)≤3 := by omega
  /- Source-domain room is checked separately from each target-domain
     SameIncomingDigits.columns argument. No coefficient bound is shifted. -/
  have cSeven := actual_grow_cell C J 6 (W 6) cAd
    (by omega) rows.cGrow (rows.cMap.columns 6 (by omega))
  have wSeven := actual_flat_cell W K 6 (columnSum v K 6) wAd
    (by omega) rows.wFlat (rows.wMap.columns 6 (by omega))
  have aSeven := actual_grow_cell A L 6 (T 6) aAd
    (by omega) aGrow (aMap 6)
  have tSeven := actual_flat_cell T M 6 (S 6) tAd
    (by omega) tFlat (tMap 6)
  rcases cSeven with ⟨c7Bound,_c7Lo,c7Hi,_c7LoNext,c7HiNext,
    _c7Ord,c7Ref,_c7Delay,c7Emit⟩
  rcases wSeven with ⟨w7Bound,_w7Lo,w7Hi,_w7LoNext,w7HiNext,
    _w7Ord,w7Ref,w7Emit⟩
  rcases aSeven with ⟨a7Bound,_a7Lo,a7Hi,_a7LoNext,a7HiNext,
    _a7Ord,a7Ref,_a7Delay,a7Emit⟩
  rcases tSeven with ⟨t7Bound,_t7Lo,t7Hi,_t7LoNext,t7HiNext,
    _t7Ord,t7Ref,_t7Emit⟩
  have wUpper : W 6≤12 := by omega
  /- W6=9 has ordinary and reflected inlets1 and emits0.
     The genuine wrap is included in this upper bound. -/
  have canonicalUpper : columnSum v K 6≤6 := by omega
  have aUpper : A 6≤6 := by
    have same := aligned.2 6 (by omega)
    omega
  have tUpper : T 6≤7 := by omega
  have tLower : 9≤T 6 := by omega
  omega

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroOneExcluded
