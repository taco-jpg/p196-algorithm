import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroLowMiddle

/- SOURCE_ONLY_UNCOMPILED.
Whole75d/original15 remains first. The low C-cut0 / low W-cut0 arm keeps
P(u-15)6=3. Its SAME old Pold(u-5) sixth coefficient6 is excluded by the
original actual callback Pold->T->S->R->V->U, with U3=0/9 retained.
The survivor is Pold5=7, Qold reflected6=1, U3=0 and U4=9.
The two true neutral9 outlets in T/S are derived at their own indices.
HighP6=15, lowWcut1 and guardedA4=9 remain unchanged. No whole-arm closure.
-/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroLowCallback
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

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroLowMiddle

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

def C14XiZeroLowCallbackAt (u : Nat) : Prop :=
  let Pold := ActualColumns (u-5)
  let Qold := ActualColumns (u-6)
  let T := ActualColumns (u-4)
  let S := ActualColumns (u-3)
  let R := ActualColumns (u-2)
  let V := ActualColumns (u-1)
  let U := ActualColumns u
  let J := ActualWidth (u-5)
  let K := ActualWidth (u-2)
  Pold 5=7 ∧ carry Qold (J-6)=1 ∧
  T 5=9 ∧ carry T (K-6)=0 ∧
  S 5=9 ∧ carry S (K-6)=0 ∧
  R 4=6 ∧ V 4=9 ∧ U 3=0 ∧ U 4=9

private theorem same_actual_low_middle_callback
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (lowMiddle : C14XiZeroLowMiddleAt u) :
    C14XiZeroLowCallbackAt u := by
  have original : FourteenOneSixteenAt u :=
    held.1.1.1.1.1.1.1.1.1.1
  have survivor : FourteenOneSurvivorAt u := original.1
  have ports : TwelveOneEarlierAt u := survivor.2 secondOne
  have fourteen : UGrowingFourteenAt u := survivor.1.1.1
  have first := survivor.1.1.2 secondOne
  have retained := original.2 secondOne
  let U := ActualColumns u
  let V := ActualColumns (u-1)
  let R := ActualColumns (u-2)
  let S := ActualColumns (u-3)
  let T := ActualColumns (u-4)
  let Pold := ActualColumns (u-5)
  let Qold := ActualColumns (u-6)
  let J := ActualWidth (u-5)
  let K := ActualWidth (u-2)
  let M := ActualWidth u
  change R 1=1 at secondOne
  change R 2=16 ∧ carry R (K-3)=0 at first
  change Pold 1=16 ∧ carry Pold (J-2)=1 ∧
    carry Pold (J-3)=1 ∧ Pold 2=10 ∧ Pold 3=18 ∧
    carry Pold 4=1 ∧ (R 3=2 ∨ R 3=3) at retained
  have pAd : Admissible J Pold := ports.source_admissible
  have pGrow : carry Pold J=1 := ports.source_growing
  have pMap : ∀ j, nextColumns Pold J j=T j := ports.source_map
  have pWidth : J+1=K := ports.source_width
  have room : 6≤J := by have targetRoom := ports.target_room; omega
  have pHead : Pold 0=12 := ports.source_head
  have time : 6≤u := by
    by_cases later : 6≤u
    · exact later
    · have seedIndex : u-5=0 := by omega
      have seedHead : ActualColumns 0 0=7 := by rfl
      change ActualColumns (u-5) 0=12 at pHead
      rw [seedIndex] at pHead
      omega
  have pOrdTwo : carry Pold 2=1 := by
    have modes := ports.second_modes
    rcases modes with seven | sixteen <;> omega
  have pOrdThree : carry Pold 3=1 := by
    have ordinary := ports.ordinary_third
    omega

  dsimp only [UGrowingFourteenAt] at fourteen
  obtain ⟨_uRoom,_rRoom,rAd,uWidth,rGrow,rMap,_rHead,_rOrdOne,
    _uSecond,_uThird,rSecondModes,_rThird,rOrdThree,rOrdFour,
    _rRefTwoBit,_rRefThreeBit,_rRefFourBit,uModes⟩ := fourteen
  change Admissible K R at rAd
  change M=K+1 at uWidth
  change carry R K=1 at rGrow
  change (∀ j, nextColumns R K j=V j) at rMap
  change carry R 3=carry R (K-2) at rOrdThree
  change carry R 4=carry R (K-3) at rOrdFour
  have rOrdTwo : carry R 2=0 := by
    rcases rSecondModes with one | ten <;> omega
  have rOrdThreeOne : carry R 3=1 := by omega
  have rOrdFourZero : carry R 4=0 := by omega
  have uFourthModes : U 3=0 ∨ U 3=9 := by
    rcases uModes with zero | nine
    · exact Or.inl zero.1
    · exact Or.inr nine.1

  /- Recover only the actual adjacent maps already fixed by u.
     The grown Pold and grown R widths, plus the retained endpoint widths,
     force both intervening flat maps and the final V->U flat map. -/
  obtain ⟨_pClock,_pAd,_pMap,tWidthRaw⟩ := actual_previous (u-4) (by omega)
  have pIndex : (u-4)-1=u-5 := by omega
  rw [pIndex] at tWidthRaw
  change ActualWidth (u-4)=nextWidth Pold J at tWidthRaw
  have tWidth : ActualWidth (u-4)=K := by
    simp only [nextWidth,pGrow,Nat.one_ne_zero,if_false] at tWidthRaw
    omega
  obtain ⟨_tClock,tAd,tMap,sWidthRaw⟩ := actual_previous (u-3) (by omega)
  have tIndex : (u-3)-1=u-4 := by omega
  rw [tIndex] at tAd tMap sWidthRaw
  change Admissible (ActualWidth (u-4)) T at tAd
  change (∀ j, nextColumns T (ActualWidth (u-4)) j=S j) at tMap
  change ActualWidth (u-3)=nextWidth T (ActualWidth (u-4)) at sWidthRaw
  rw [tWidth] at tAd tMap sWidthRaw
  obtain ⟨_sClock,sAd,sMap,rWidthRaw⟩ := actual_previous (u-2) (by omega)
  have sIndex : (u-2)-1=u-3 := by omega
  rw [sIndex] at sAd sMap rWidthRaw
  change Admissible (ActualWidth (u-3)) S at sAd
  change (∀ j, nextColumns S (ActualWidth (u-3)) j=R j) at sMap
  change K=nextWidth S (ActualWidth (u-3)) at rWidthRaw
  have lowerWidth : K≤ActualWidth (u-3) := by
    dsimp only [nextWidth] at sWidthRaw
    split at sWidthRaw <;> omega
  have upperWidth : ActualWidth (u-3)≤K := by
    dsimp only [nextWidth] at rWidthRaw
    split at rWidthRaw <;> omega
  have sWidth : ActualWidth (u-3)=K := by omega
  rw [sWidth] at sAd sMap rWidthRaw sWidthRaw
  have tFlat : carry T K=0 := by
    by_cases flat : carry T K=0
    · exact flat
    · simp only [nextWidth,flat,if_false] at sWidthRaw
      omega
  have sFlat : carry S K=0 := by
    by_cases flat : carry S K=0
    · exact flat
    · simp only [nextWidth,flat,if_false] at rWidthRaw
      omega
  obtain ⟨_rClock,_rAd,_rMap,vWidthRaw⟩ := actual_previous (u-1) (by omega)
  have rIndex : (u-1)-1=u-2 := by omega
  rw [rIndex] at vWidthRaw
  change ActualWidth (u-1)=nextWidth R K at vWidthRaw
  have vWidth : ActualWidth (u-1)=M := by
    simp only [nextWidth,rGrow,Nat.one_ne_zero,if_false] at vWidthRaw
    omega
  obtain ⟨_vClock,vAd,vMap,uWidthRaw⟩ := actual_previous u (by omega)
  change Admissible (ActualWidth (u-1)) V at vAd
  change (∀ j, nextColumns V (ActualWidth (u-1)) j=U j) at vMap
  change M=nextWidth V (ActualWidth (u-1)) at uWidthRaw
  rw [vWidth] at vAd vMap uWidthRaw
  have vFlat : carry V M=0 := by
    by_cases flat : carry V M=0
    · exact flat
    · simp only [nextWidth,flat,if_false] at uWidthRaw
      omega
  /- Pold has width J>=6, T/S/R have K=J+1,
     and V has M=K+1. No new width or time input is added. -/
  have pTwo := actual_grow_cell Pold J 1 (T 1) pAd (by omega) pGrow (pMap 1)
  have pThree := actual_grow_cell Pold J 2 (T 2) pAd (by omega) pGrow (pMap 2)
  have pFour := actual_grow_cell Pold J 3 (T 3) pAd (by omega) pGrow (pMap 3)
  have pFive := actual_grow_cell Pold J 4 (T 4) pAd (by omega) pGrow (pMap 4)
  have pSix := actual_grow_cell Pold J 5 (T 5) pAd (by omega) pGrow (pMap 5)
  have tThree := actual_flat_cell T K 2 (S 2) tAd (by omega) tFlat (tMap 2)
  have tFour := actual_flat_cell T K 3 (S 3) tAd (by omega) tFlat (tMap 3)
  have tFive := actual_flat_cell T K 4 (S 4) tAd (by omega) tFlat (tMap 4)
  have tSix := actual_flat_cell T K 5 (S 5) tAd (by omega) tFlat (tMap 5)
  have sThree := actual_flat_cell S K 2 (R 2) sAd (by omega) sFlat (sMap 2)
  have sFour := actual_flat_cell S K 3 (R 3) sAd (by omega) sFlat (sMap 3)
  have sFive := actual_flat_cell S K 4 (R 4) sAd (by omega) sFlat (sMap 4)
  have sSix := actual_flat_cell S K 5 (R 5) sAd (by omega) sFlat (sMap 5)
  have rTwo := actual_grow_cell R K 1 (V 1) rAd (by omega) rGrow (rMap 1)
  have rThree := actual_grow_cell R K 2 (V 2) rAd (by omega) rGrow (rMap 2)
  have rFour := actual_grow_cell R K 3 (V 3) rAd (by omega) rGrow (rMap 3)
  have rFive := actual_grow_cell R K 4 (V 4) rAd (by omega) rGrow (rMap 4)
  have vThree := actual_flat_cell V M 2 (U 2) vAd (by omega) vFlat (vMap 2)
  have vFour := actual_flat_cell V M 3 (U 3) vAd (by omega) vFlat (vMap 3)
  have vFive := actual_flat_cell V M 4 (U 4) vAd (by omega) vFlat (vMap 4)
  rcases pTwo with ⟨p2Bound,p2Lo,p2Hi,p2LoNext,p2HiNext,
    p2Ord,p2Ref,p2Delay,p2Emit⟩
  rcases pThree with ⟨p3Bound,p3Lo,p3Hi,p3LoNext,p3HiNext,
    p3Ord,p3Ref,p3Delay,p3Emit⟩
  rcases pFour with ⟨p4Bound,p4Lo,p4Hi,p4LoNext,p4HiNext,
    p4Ord,p4Ref,p4Delay,p4Emit⟩
  rcases pFive with ⟨p5Bound,p5Lo,p5Hi,p5LoNext,p5HiNext,
    p5Ord,p5Ref,p5Delay,p5Emit⟩
  rcases pSix with ⟨p6Bound,p6Lo,p6Hi,p6LoNext,p6HiNext,
    p6Ord,p6Ref,p6Delay,p6Emit⟩
  rcases tThree with ⟨t3Bound,t3Lo,t3Hi,t3LoNext,t3HiNext,
    t3Ord,t3Ref,t3Emit⟩
  rcases tFour with ⟨t4Bound,t4Lo,t4Hi,t4LoNext,t4HiNext,
    t4Ord,t4Ref,t4Emit⟩
  rcases tFive with ⟨t5Bound,t5Lo,t5Hi,t5LoNext,t5HiNext,
    t5Ord,t5Ref,t5Emit⟩
  rcases tSix with ⟨t6Bound,t6Lo,t6Hi,t6LoNext,t6HiNext,
    t6Ord,t6Ref,t6Emit⟩
  rcases sThree with ⟨s3Bound,s3Lo,s3Hi,s3LoNext,s3HiNext,
    s3Ord,s3Ref,s3Emit⟩
  rcases sFour with ⟨s4Bound,s4Lo,s4Hi,s4LoNext,s4HiNext,
    s4Ord,s4Ref,s4Emit⟩
  rcases sFive with ⟨s5Bound,s5Lo,s5Hi,s5LoNext,s5HiNext,
    s5Ord,s5Ref,s5Emit⟩
  rcases sSix with ⟨s6Bound,s6Lo,s6Hi,s6LoNext,s6HiNext,
    s6Ord,s6Ref,s6Emit⟩
  rcases rTwo with ⟨r2Bound,r2Lo,r2Hi,r2LoNext,r2HiNext,
    r2Ord,r2Ref,r2Delay,r2Emit⟩
  rcases rThree with ⟨r3Bound,r3Lo,r3Hi,r3LoNext,r3HiNext,
    r3Ord,r3Ref,r3Delay,r3Emit⟩
  rcases rFour with ⟨r4Bound,r4Lo,r4Hi,r4LoNext,r4HiNext,
    r4Ord,r4Ref,r4Delay,r4Emit⟩
  rcases rFive with ⟨r5Bound,r5Lo,r5Hi,r5LoNext,r5HiNext,
    r5Ord,r5Ref,r5Delay,r5Emit⟩
  rcases vThree with ⟨v3Bound,v3Lo,v3Hi,v3LoNext,v3HiNext,
    v3Ord,v3Ref,v3Emit⟩
  rcases vFour with ⟨v4Bound,v4Lo,v4Hi,v4LoNext,v4HiNext,
    v4Ord,v4Ref,v4Emit⟩
  rcases vFive with ⟨v5Bound,v5Lo,v5Hi,v5LoNext,v5HiNext,
    v5Ord,v5Ref,v5Emit⟩

  have low := lowMiddle
  dsimp only [C14XiZeroLowMiddleAt] at low
  have pFifth : Pold 4=11 := by omega
  have pSixthRange : 6≤Pold 5 ∧ Pold 5≤7 := by omega
  have pSixthModes : Pold 5=6 ∨ Pold 5=7 := by omega
  have pPorts :
      carry Pold (J-4)=1 ∧ carry Pold (J-5)=0 ∧
      carry Pold 5=1 ∧ extended Pold J (J-4)=9 ∧
      extended Pold J (J-5)=1 := by omega
  have tPorts :
      T 2=8 ∧ T 3=10 ∧ carry T 3=0 ∧
      T 4=11 ∧ carry T 4=1 ∧ carry T 5=1 ∧
      T 5=Pold 5+2 ∧ carry T (K-3)=1 ∧ carry T (K-4)=1 := by omega
  have sPorts :
      17≤S 2 ∧ S 2≤18 ∧ carry S 3=1 ∧
      S 3=1 ∧ carry S 4=0 ∧
      S 4=3+carry T (K-5) ∧ carry S (K-4)=0 ∧ R 3=3 := by omega
  have rFifthEquation :
      R 4=6+2*carry T (K-5)+carry S (K-5) := by omega
  have rFifthRange : 6≤R 4 ∧ R 4≤8 := by
    constructor
    · omega
    · rcases pSixthModes with six | seven
      · have tEight : T 5=8 := by omega
        have tLow : carry T (K-5)=0 := by omega
        have sHigh : 17≤S 5 ∧ S 5≤18 := by omega
        have sCut : carry S (K-5)=1 := by omega
        omega
      · have tNine : T 5=9 := by omega
        by_cases cut : carry T (K-5)=0
        · omega
        · have cutOne : carry T (K-5)=1 := by omega
          have sZero : S 5=0 := by omega
          have sCut : carry S (K-5)=0 := by omega
          omega
  have rRefFour : carry R (K-4)=0 := by omega
  have vPorts :
      V 2=8 ∧ carry V 3=0 ∧ V 3=10 ∧ carry V 4=1 ∧
      V 4=R 4+3 := by omega
  /- The original U fourth alternatives are 0/9. The genuine flat V->U
     map has U3=rV4 here, so only U3=0 remains. This forces R4=6. -/
  have endpoint :
      U 3=0 ∧ carry V (M-4)=0 ∧ V 4=9 ∧
      carry V (M-5)=0 ∧ R 4=6 ∧ U 4=9 := by
    rcases uFourthModes with zero | nine <;> omega
  have pOldSeven : Pold 5=7 := by
    rcases pSixthModes with six | seven
    · have tEight : T 5=8 := by omega
      have tLow : carry T (K-5)=0 := by omega
      have sHigh : 17≤S 5 ∧ S 5≤18 := by omega
      have sCut : carry S (K-5)=1 := by omega
      omega
    · exact seven
  have nuOne : carry Qold (J-6)=1 := by omega
  have neutralOutlets :
      T 5=9 ∧ carry T (K-5)=0 ∧ carry T (K-6)=0 ∧
      S 5=9 ∧ carry S (K-5)=0 ∧ carry S (K-6)=0 := by omega
  change C14XiZeroLowCallbackAt u
  dsimp only [C14XiZeroLowCallbackAt]
  exact ⟨pOldSeven,nuOne,neutralOutlets.1,neutralOutlets.2.2.1,
    neutralOutlets.2.2.2.1,neutralOutlets.2.2.2.2.2,
    endpoint.2.2.2.2.1,endpoint.2.2.1,endpoint.1,endpoint.2.2.2.2.2⟩

theorem same_supplied_c14_seventeen_zero_low_callback(u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (alphaFourteen : ActualColumns (u-16) 1=14)
    (zero : carry (ActualColumns ((u-17)-1)) (ActualWidth ((u-17)-1)-2)=0)
    (seventeen : ActualColumns ((u-17)-3) 3=17)
    (xiZero : carry (ActualColumns ((u-17)-2)) (ActualWidth ((u-17)-1)-4)=0)
    (K J : Nat) (v w c : Nat → Nat)
    (rows : C14SuppliedRows (u-20) K J v w c) :
    ((((((((((((((((((((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
        C14XiZeroLowMiddleAt u)) ∧
      (columnSum v K 4=0 →
        carry (columnSum c J) (J-6)=0 →
        carry (columnSum w K) (K-7)=0 →
        C14XiZeroLowCallbackAt u) := by
  have whole := same_supplied_c14_seventeen_zero_low_middle u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero K J v w c rows
  refine ⟨whole,?_⟩
  intro targetZero sourceCut middleCut
  exact same_actual_low_middle_callback u held secondOne
    (whole.2 targetZero sourceCut middleCut)

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroLowCallback
