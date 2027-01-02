import P196.Direct196Nongrowth.ActualFourteenSixteenC14EighteenOlderOne

/- SOURCE_ONLY_UNCOMPILED.
The SAME retained twelve/sixteen tail gives an intrinsic fifth bound.
It is used only to remove old-B next-cut0 in the guarded A18/xi0 arm.
The A17 lambda0 inlet, A18 xi1, and other original alternatives are retained.
No original17 caller transport, new selection, return or whole C14 claim. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14EighteenNextCut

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

private theorem seed_canonical : Canonical 196 SeedDigits 3 := by
  have hb : ∀ i : Fin 3, SeedDigits i.val ≤ 9 := by decide
  refine ⟨by decide, ?_, by decide, by decide⟩
  intro i hi
  exact hb ⟨i,hi⟩

private theorem actual_admissible (t : Nat) :
    Admissible (ActualWidth t) (ActualColumns t) := by
  exact CarryHistory.iterPairs_admissible (columnSum SeedDigits 3) 3 t
    (NormalizationBridge.canonical_admissible 196 SeedDigits 3 seed_canonical)

private theorem actual_previous (u : Nat) (positive : 0<u) :
    u=(u-1)+1 ∧
    Admissible (ActualWidth (u-1)) (ActualColumns (u-1)) ∧
    (∀ j : Nat,
      nextColumns (ActualColumns (u-1)) (ActualWidth (u-1)) j=
        ActualColumns u j) ∧
    ActualWidth u=
      nextWidth (ActualColumns (u-1)) (ActualWidth (u-1)) := by
  have clock : u=(u-1)+1 := by omega
  refine ⟨clock,actual_admissible (u-1),?_,?_⟩
  · intro j
    have actual :
        nextColumns (ActualColumns (u-1)) (ActualWidth (u-1)) j=
          ActualColumns ((u-1)+1) j := rfl
    exact actual.trans (congrArg (fun v => ActualColumns v j) clock.symm)
  · have actual :
        ActualWidth ((u-1)+1)=
          nextWidth (ActualColumns (u-1)) (ActualWidth (u-1)) := rfl
    exact (congrArg ActualWidth clock).trans actual

private theorem actual_representation (t : Nat) :
    ∃ e : Nat → Nat,
      Canonical (orbit 196 t) e (ActualWidth t) ∧
      (∀ i, i < ActualWidth t →
        columnSum e (ActualWidth t) i = ActualColumns t i) := by
  exact iterPairs_representation 196 SeedDigits (columnSum SeedDigits 3) 3 t
    seed_canonical (fun _ _ => rfl)

private theorem actual_fourteen_flat_previous
    (r : Nat) (positive : 0<r) (head : ActualHead r=14) :
    ActualWidth (r-1)=ActualWidth r ∧ ActualGrowth (r-1)=0 ∧
    ActualHead (r-1)=7 ∧
    carry (ActualColumns (r-1)) (ActualWidth (r-1)-1)=0 := by
  obtain ⟨w,before,beforeColumns⟩ := actual_representation (r-1)
  obtain ⟨z,after,afterColumns⟩ := actual_representation r
  have targetHead : columnSum z (ActualWidth r) 0=14 := by
    rw [afterColumns 0 after.1]
    exact head
  have clock : r-1+1=r := by omega
  have stepEquation : step (orbit 196 (r-1))=orbit 196 r := by
    calc
      step (orbit 196 (r-1))=orbit 196 (r-1+1) := rfl
      _=orbit 196 r := by rw [clock]
  obtain ⟨_edge,width,flat,seven,reflected,_units,_leading⟩ :=
    canonical_fourteen_image (orbit 196 (r-1)) (orbit 196 r)
      (ActualWidth (r-1)) (ActualWidth r) w z
      before after stepEquation targetHead
  have endSame := carry_congr_upto
    (columnSum w (ActualWidth (r-1))) (ActualColumns (r-1))
    (ActualWidth (r-1)) beforeColumns (ActualWidth (r-1)) (Nat.le_refl _)
  have reflectedSame := carry_congr_upto
    (columnSum w (ActualWidth (r-1))) (ActualColumns (r-1))
    (ActualWidth (r-1)) beforeColumns (ActualWidth (r-1)-1) (by omega)
  exact ⟨width,endSame.symm.trans flat,
    (beforeColumns 0 before.1).symm.trans seven,
    reflectedSame.symm.trans reflected⟩

theorem same_twelve_sixteen_fifth_bound
    (u : Nat) (held : FourteenOneSixteenAt u)
    (secondOne : ActualColumns (u-2) 1=1) :
    FourteenOneSixteenAt u ∧ ActualColumns (u-5) 4≤13 := by
  refine ⟨held,?_⟩
  let P := ActualColumns (u-5)
  let V := ActualColumns (u-4)
  let S := ActualColumns (u-3)
  let T := ActualColumns (u-2)
  let X := ActualColumns (u-1)
  let U := ActualColumns u
  let J := ActualWidth (u-5)
  let N := ActualWidth (u-2)
  have earlier : TwelveOneEarlierAt u := held.1.2 secondOne
  have pAd := earlier.source_admissible
  have pWidth := earlier.source_width
  have pGrow := earlier.source_growing
  have pMap := earlier.source_map
  have pHead := earlier.source_head
  have nRoom := earlier.target_room
  change Admissible J P at pAd
  change J+1=N at pWidth
  change carry P J=1 at pGrow
  change (∀ j, nextColumns P J j=V j) at pMap
  change 7≤N at nRoom
  have time : 6≤u := by
    have seedHead : ActualHead 0=7 := by decide
    by_cases small : u≤5
    · have atZero : u-5=0 := by omega
      rw [atZero] at pHead
      omega
    · omega
  change P 0=12 at pHead
  obtain ⟨pSecond,pRefTwo,pRefThree,pThird,pFourth,pOrdFour,tFourthCases⟩ :=
    held.2 secondOne
  change P 1=16 at pSecond
  change carry P (J-2)=1 at pRefTwo
  change carry P (J-3)=1 at pRefThree
  change P 2=10 at pThird
  change P 3=18 at pFourth
  change carry P 4=1 at pOrdFour
  change T 3=2 ∨ T 3=3 at tFourthCases
  have pOrdTwo : carry P 2=1 := by
    have modes := earlier.second_modes
    change (P 1=7 ∧ carry P 2=0 ∧ carry P (J-1)=0) ∨
      (P 1=16 ∧ carry P 2=1 ∧ carry P (J-1)=1) at modes
    rcases modes with low | high <;> omega
  have pOrdThree : carry P 3=1 := by
    have ordinary := earlier.ordinary_third
    change carry P 3=carry P (J-2) at ordinary
    omega
  have first := held.1.1.1.2 secondOne
  change T 2=16 ∧ carry T (N-3)=0 at first
  have original : UGrowingFourteenAt u := held.1.1.1.1
  obtain ⟨_oldTime,_oldRoom,tAd,uWidth,tGrow,tMap,tHead,_tOrdOne,
    _uSecond,_uThird,_tSecond,_tThird,_tOrdThree,tOrdFour,
    _tRefTwoBound,_tRefThreeBound,_tRefFourBound,tFourth⟩ := original
  change Admissible N T at tAd
  change ActualWidth u=N+1 at uWidth
  change carry T N=1 at tGrow
  change (∀ j, nextColumns T N j=X j) at tMap
  change carry T 4=carry T (N-3) at tOrdFour
  change T 1=1 at secondOne

  /- Actual S(u-3) is the flat head7 image predecessor of T(u-2).
     The original canonical image theorem supplies equal physical widths. -/
  obtain ⟨sWidth,sFlat,sHead,sHighOne⟩ :=
    actual_fourteen_flat_previous (u-2) (by omega) tHead
  have sIndex : (u-2)-1=u-3 := by omega
  rw [sIndex] at sWidth sFlat sHead sHighOne
  obtain ⟨_sClock,sAd,sMap,_sWidthRaw⟩ := actual_previous (u-2) (by omega)
  rw [sIndex] at sAd sMap
  change ActualWidth (u-3)=N at sWidth
  change Admissible (ActualWidth (u-3)) S at sAd
  change carry S (ActualWidth (u-3))=0 at sFlat
  change (∀ j, nextColumns S (ActualWidth (u-3)) j=T j) at sMap
  change S 0=7 at sHead
  change carry S (ActualWidth (u-3)-1)=0 at sHighOne
  rw [sWidth] at sAd sFlat sMap sHighOne
  have sOrdOne : carry S 1=0 := by
    change (S 0+carry S 0)/10=0
    rw [sHead]
    rfl
  have sOne := actual_flat_cell S N 1 1 sAd (by omega) sFlat
    ((sMap 1).trans secondOne)
  have sTwo := actual_flat_cell S N 2 16 sAd (by omega) sFlat
    ((sMap 2).trans first.1)
  have sSecond : S 1=0 ∧ carry S 2=0 ∧ carry S (N-2)=1 := by
    rcases sOne with ⟨_a,_lo,_hi,_loNext,hiNext,ordinary,reflected,emitted⟩
    omega
  have sThird : S 2=18 ∧ carry S 3=1 ∧ carry S (N-3)=0 := by
    rcases sTwo with ⟨_a,_lo,_hi,_loNext,hiNext,ordinary,reflected,emitted⟩
    omega

  /- P(u-5) grows to V(u-4); every later target width is derived
     before its fifth physical cell is used. -/
  have pClock : (u-5)+1=u-4 := by omega
  have vWidth : ActualWidth (u-4)=N := by
    have raw : ActualWidth ((u-5)+1)=nextWidth P J := rfl
    rw [pClock] at raw
    have grown : ActualWidth (u-4)=J+1 := by
      simpa only [nextWidth,pGrow,Nat.one_ne_zero,if_false] using raw
    omega
  have vAd := actual_admissible (u-4)
  change Admissible (ActualWidth (u-4)) V at vAd
  rw [vWidth] at vAd
  have vMap : ∀ j, nextColumns V N j=S j := by
    intro j
    have raw : nextColumns (ActualColumns (u-4)) (ActualWidth (u-4)) j=
        ActualColumns ((u-4)+1) j := rfl
    rw [vWidth,show (u-4)+1=u-3 by omega] at raw
    exact raw
  have pZero := actual_grow_cell P J 0 (V 0) pAd (by omega) pGrow (pMap 0)
  have pInitial : carry P 0=0 := rfl
  have pTerminal : extended P J J=1 := by
    simp only [extended,Nat.lt_irrefl,if_false,pGrow]
  have vHead : V 0=3 := by
    have emitted := pZero.emitted
    simp only [Nat.sub_zero,pInitial,Nat.add_zero] at emitted
    omega
  have vHighOne := carry_bounded V N vAd.2.2.1 (N-1) (by omega)
  have vLast := (folded_carry_transition V N 0 (by omega) vAd.2.2.2.1).2
  simp only [Nat.sub_zero] at vLast
  have vFlat : carry V N=0 := by omega
  have pDelayTwo := folded_delay_update P J 1 (by omega) pAd.2.2.2.1
  have pDelayThree := folded_delay_update P J 2 (by omega) pAd.2.2.2.1
  rw [show J-1-1=J-2 by omega] at pDelayTwo
  rw [show J-1-2=J-3 by omega] at pDelayThree
  have pTwo := actual_grow_cell P J 2 (V 2) pAd (by omega) pGrow (pMap 2)
  have pThree := actual_grow_cell P J 3 (V 3) pAd (by omega) pGrow (pMap 3)
  have vThird : V 2=8 := by
    have emitted := pTwo.emitted
    omega
  have vFourth : V 3=10 := by
    have emitted := pThree.emitted
    omega
  have vOrdTwo := carry_bounded V N vAd.2.2.1 2 (by omega)
  have vOrdThird := (folded_carry_transition V N 2 (by omega) vAd.2.2.2.1).1
  have vOrdThree : carry V 3=0 := by omega
  have vOrdFourth := (folded_carry_transition V N 3 (by omega) vAd.2.2.2.1).1
  have vOrdFour : carry V 4=1 := by omega

  change P 4≤13
  apply Classical.byContradiction
  intro tooLarge
  have pLower : 14≤P 4 := by omega
  have pFive := actual_grow_cell P J 4 (V 4) pAd (by omega) pGrow (pMap 4)
  rcases pFive with ⟨pBound,_pLo,_pHi,_pLoNext,pNext,_pOrd,pRef,_pDelay,pEmit⟩
  have pRefFour : carry P (J-4)=1 := by omega
  have pDelayed := folded_delay_update P J 3 (by omega) pAd.2.2.2.1
  rw [show J-1-3=J-4 by omega] at pDelayed
  have pDelayFour : extended P J (J-4)=9 := by omega
  have vWindow : 14≤V 4 ∧ V 4≤18 := by omega
  have vThreeCell := actual_flat_cell V N 3 (S 3) vAd (by omega) vFlat (vMap 3)
  have vFiveCell := actual_flat_cell V N 4 (S 4) vAd (by omega) vFlat (vMap 4)
  rcases vFiveCell with ⟨_vBound,_vLo,_vHi,_vLoNext,vNext,_vOrd,vRef,vEmit⟩
  have vRefFour : carry V (N-4)=1 := by omega
  have sFourth : S 3=1 := by
    have emitted := vThreeCell.emitted
    omega
  have sLower : 9≤S 4 := by omega
  have sThree := actual_flat_cell S N 3 (T 3) sAd (by omega) sFlat (sMap 3)
  have sFourCuts : T 3=3 ∧ carry S 4=0 ∧ carry S (N-4)=0 := by
    have next := sThree.hiNextBound
    have ordinary := sThree.ordinary
    have emitted := sThree.emitted
    omega
  have sFive := actual_flat_cell S N 4 (T 4) sAd (by omega) sFlat (sMap 4)
  have tFifth : S 4=9 ∧ carry S (N-5)=0 ∧ T 4=18 := by
    have next := sFive.hiNextBound
    have reflected := sFive.reflected
    have emitted := sFive.emitted
    omega

  /- Neutral S-fifth9 keeps its true next reflected0. It forces
     T-fifth18, then X-fifth12 against the original U-fourth0 port. -/
  have tFive := actual_grow_cell T N 4 (X 4) tAd (by omega) tGrow (tMap 4)
  have tRefFour : carry T (N-4)=1 := by
    have next := tFive.hiNextBound
    have reflected := tFive.reflected
    omega
  have tDelayed := folded_delay_update T N 3 (by omega) tAd.2.2.2.1
  rw [show N-1-3=N-4 by omega] at tDelayed
  have xFifth : X 4=12 := by
    have emitted := tFive.emitted
    omega
  have terminal : U 3=0 ∧ X 3=10 := by
    rcases tFourth with low | high
    · exact ⟨low.1,low.2.1⟩
    · rcases high.2 with firstMode | secondMode <;> omega
  have xWidth : ActualWidth (u-1)=N+1 := by
    have raw : ActualWidth ((u-2)+1)=nextWidth T N := rfl
    rw [show (u-2)+1=u-1 by omega] at raw
    simpa only [nextWidth,tGrow,Nat.one_ne_zero,if_false] using raw
  obtain ⟨_uClock,xAd,xMap,xWidthRaw⟩ := actual_previous u (by omega)
  change Admissible (ActualWidth (u-1)) X at xAd
  change (∀ j, nextColumns X (ActualWidth (u-1)) j=U j) at xMap
  change ActualWidth u=nextWidth X (ActualWidth (u-1)) at xWidthRaw
  rw [xWidth] at xAd xMap xWidthRaw
  rw [uWidth] at xWidthRaw
  have xFlat : carry X (N+1)=0 := by
    by_cases flat : carry X (N+1)=0
    · exact flat
    · have impossible : N+1=N+1+1 := by
        simpa only [nextWidth,flat,if_false] using xWidthRaw
      omega
  have xThree := actual_flat_cell X (N+1) 3 (U 3) xAd (by omega) xFlat (xMap 3)
  have xRefFour : carry X ((N+1)-4)=0 := by
    have inlet := xThree.loBound
    have next := xThree.hiNextBound
    have emitted := xThree.emitted
    omega
  have xFive := actual_flat_cell X (N+1) 4 (U 4) xAd (by omega) xFlat (xMap 4)
  have reflected := xFive.reflected
  omega

private theorem original_eighteen_old_next_zero_impossible
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (profile : C14EighteenZeroOlderAt u)
    (nextZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-5)=0) :
    False := by
  let H := ActualColumns (u-7)
  let Aold := ActualColumns (u-8)
  let Cold := ActualColumns (u-10)
  let Q := ActualColumns (u-6)
  let P := ActualColumns (u-5)
  let V := ActualWidth (u-7)
  let Z := ActualWidth (u-9)
  let J := ActualWidth (u-5)
  have eleven : FourteenSixteenSecondElevenAt u :=
    held.1.1.1.1.1.1.1
  have image : FourteenSixteenImageAt u := eleven.1.1
  have endpoint := (same_twelve_sixteen_fifth_bound u image.1 secondOne).2
  change P 4≤13 at endpoint
  have oldAlphaOne := eleven.2 previous
  change carry H (V-1)=1 at oldAlphaOne
  have older := profile
  dsimp only [C14EighteenZeroOlderAt] at older
  obtain ⟨oldBetaOne,oldGammaOne,_fFourth,_fLower,_fUpper,_fRefFour,
    _bFourth,_bOrdFour,_bRefFour,_bDelay,next⟩ := older
  change carry H (V-2)=1 at oldBetaOne
  change carry H (V-3)=1 at oldGammaOne
  have joined := next nextZero
  obtain ⟨_fFifth,_eFifth,_dFifth,_cFifth,_fNext,_eNext,_dNext,
    _bFifth,aFifth⟩ := joined
  change Aold 4=carry Cold (Z-5) at aFifth
  have eight := held.1.1.1.1.1.1.2 secondOne previous
  dsimp only [EightPredecessorPortsAt] at eight
  have cAd : Admissible Z Cold := eight.2.1
  have nuBound := carry_bounded Cold Z cAd.2.2.1 (Z-5) (by omega)
  have old := previous
  dsimp only [GrowingFifteenPreviousAt] at old
  obtain ⟨vRoom,hAd,_hWidth,_hGrow,_hMap,_hHead,_hSecond,_hOrdTwo,
    _hThird,_hOrdThree,_hFourth,_hOrdFour,hFifth,
    _aWidth,aAd,aFlat,aMap,_aHead,_aOrdOne,_aRefOne,
    _aSecond,_aOrdTwo,_aRefTwo,_aThird,_aOrdThree,_aRefThree,
    aOrdFour,aFourthModes⟩ := old
  change 7≤V at vRoom
  change Admissible V H at hAd
  change Admissible V Aold at aAd
  change carry Aold V=0 at aFlat
  change (∀ j, nextColumns Aold V j=H j) at aMap
  change carry Aold 4=carry H (V-2) at aOrdFour
  change
    (carry H (V-1)=0 ∧
      Aold 3=3+10*carry H (V-2)+4*carry H (V-3) ∧
      carry Aold (V-4)=carry H (V-3)) ∨
    (carry H (V-1)=1 ∧
      Aold 3=2+10*carry H (V-2)+5*carry H (V-3) ∧
      carry Aold (V-4)+carry H (V-3)=1) at aFourthModes
  have aRefFour : carry Aold (V-4)=0 := by
    rcases aFourthModes with low | high <;> omega
  have aFive := actual_flat_cell Aold V 4 (H 4) aAd (by omega) aFlat (aMap 4)
  have hWindow : 1≤H 4 ∧ H 4≤4 := by
    have next := aFive.hiNextBound
    have emitted := aFive.emitted
    omega
  change Q 4+carry H (V-3)=
      (H 4+carry H (V-3))%10+6+carry H (V-4) ∧
    carry H (V-4)=(H 4+carry H (V-5))/10 ∧
    carry H 5=(H 4+carry H (V-3))/10 at hFifth
  have hNext := carry_bounded H V hAd.2.2.1 (V-5) (by omega)
  have hRefFour : carry H (V-4)=0 := by omega
  have qLower : 7≤Q 4 := by omega
  have actualHistory := image.2 secondOne
  dsimp only [TwelveSixteenHistoryAt] at actualHistory
  obtain ⟨_jRoom,_qWidth,_qAd,_qFlat,_qMap,_qHead,_qSecond,_qThird,
    _qFourth,_qOrdOne,_qOrdTwo,_qOrdThree,_qOrdFour,
    _qRefOne,_qRefTwo,_qRefThree,_qRefFour,
    _qFifthUpper,_qOrdFive,pFifth,_hModes⟩ := actualHistory
  change P 4=2*Q 4+carry Q (J-5) at pFifth
  omega

theorem same_original_c14_eighteen_next_cut_one
(u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (eighteen : ActualColumns ((u-17)-3) 3=18)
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
    C14EighteenZeroOlderAt u) ∧
    carry (ActualColumns (u-9)) (ActualWidth (u-9)-5)=1 := by
  have whole := same_original_c14_eighteen_zero_older u held secondOne
    previous epsilonZero alphaFourteen zero eighteen xiZero
  refine ⟨whole,?_⟩
  have bAd := actual_admissible (u-9)
  have nextBound := carry_bounded (ActualColumns (u-9)) (ActualWidth (u-9))
    bAd.2.2.1 (ActualWidth (u-9)-5) (by omega)
  by_cases nextZero :
      carry (ActualColumns (u-9)) (ActualWidth (u-9)-5)=0
  · exact False.elim (original_eighteen_old_next_zero_impossible u held
      secondOne previous epsilonZero whole.2 nextZero)
  · omega

end Direct196Nongrowth.ActualFourteenSixteenC14EighteenNextCut
