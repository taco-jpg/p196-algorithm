import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroLowMiddleExcluded

/- SOURCE_ONLY_UNCOMPILED.
Whole selected d7/e4e/a2 and the original fifteen inputs remain first.
The actual old-H callback forces H(u-7)5=4 whenever H5<=8.
The SAME Polder(u-15)6=5 trace forces H5 in5..8, so that mode is excluded.
This does not identify the old-H clock with canonical H(u-27), nor shift
Pold(u-5) and Polder(u-15). Both neutral9 carry interpretations are retained
until their genuine next equations decide them. LowWcut1 alternatives,
highP6=15 and guardedA4=9 remain open. No native or compilation claim.
-/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthFiveExcluded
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

open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroLowCallback
open Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroLowMiddleExcluded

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

private theorem same_actual_callback_low_sixth
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (sixth : OlderSixthAt u)
    (low : ActualColumns (u-7) 5≤8) :
    ActualColumns (u-7) 5=4 := by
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
  let H := ActualColumns (u-7)
  let HV := ActualWidth (u-7)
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
  have rSix := actual_grow_cell R K 5 (V 5) rAd (by omega) rGrow (rMap 5)
  have vSix := actual_flat_cell V M 5 (U 5) vAd (by omega) vFlat (vMap 5)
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
  rcases rSix with ⟨r6Bound,r6Lo,r6Hi,r6LoNext,r6HiNext,
    r6Ord,r6Ref,r6Delay,r6Emit⟩
  rcases vSix with ⟨v6Bound,v6Lo,v6Hi,v6LoNext,v6HiNext,
    v6Ord,v6Ref,v6Emit⟩
  rcases vThree with ⟨v3Bound,v3Lo,v3Hi,v3LoNext,v3HiNext,
    v3Ord,v3Ref,v3Emit⟩
  rcases vFour with ⟨v4Bound,v4Lo,v4Hi,v4LoNext,v4HiNext,
    v4Ord,v4Ref,v4Emit⟩
  rcases vFive with ⟨v5Bound,v5Lo,v5Hi,v5LoNext,v5HiNext,
    v5Ord,v5Ref,v5Emit⟩

  /- The old-H guard is at u-7. Its actual image Qold is at u-6,
     and Pold is at u-5. These rows are distinct from Polder at u-15. -/
  have image : FourteenSixteenImageAt u := held.1.1.1.1.1.1.1.1.1
  have qHistory := image.2 secondOne
  dsimp only [TwelveSixteenHistoryAt] at qHistory
  have qAd : Admissible J Qold := qHistory.2.2.1
  have hAd : Admissible HV H := previous.2.1
  have hNext := carry_bounded H HV hAd.2.2.1 (HV-6) (by omega)
  have qNext := carry_bounded Qold J qAd.2.2.1 (J-6) (by omega)
  have six := sixth
  dsimp only [OlderSixthAt] at six
  change H 5≤8 at low
  have lowPorts :
      carry H (HV-4)=0 ∧ Qold 5=H 5+10 ∧
      carry Qold (J-5)=1 ∧ Pold 4=11 ∧
      Pold 5=2*H 5+carry Qold (J-6) ∧
      2≤Pold 5 ∧ Pold 5≤17 := by omega
  have pFifth : Pold 4=11 := lowPorts.2.2.2.1
  /- The reflected Pold fifth cut is not set to zero.
     Its coefficient9 alias contributes the genuine extra delayed digit. -/
  have pPorts :
      carry Pold (J-4)=1 ∧ carry Pold 5=1 ∧
      extended Pold J (J-4)=9 ∧
      extended Pold J (J-5)=1+carry Pold (J-5) := by omega
  have tPorts :
      T 2=8 ∧ T 3=10 ∧ carry T 3=0 ∧
      T 4=11 ∧ carry T 4=1 ∧ carry T 5=1 ∧
      T 5=(Pold 5+1)%10+1+carry Pold (J-5) ∧
      carry T (K-3)=1 ∧ carry T (K-4)=1 := by omega
  have tSixthRange : 1≤T 5 ∧ T 5≤10 := by omega
  have sPorts :
      17≤S 2 ∧ S 2≤18 ∧ carry S 3=1 ∧
      S 3=1 ∧ carry S 4=0 ∧
      S 4=3+carry T (K-5) ∧ carry S (K-4)=0 ∧ R 3=3 := by omega
  have rFifthEquation :
      R 4=6+2*carry T (K-5)+carry S (K-5) := by omega
  have rFifthRange : 6≤R 4 ∧ R 4≤9 := by omega
  have vPorts :
      V 2=8 ∧ carry V 3=0 ∧ V 3=10 ∧ carry V 4=1 ∧
      V 4=R 4+3+carry R (K-4) := by omega
  have endpoint :
      U 3=0 ∧ carry V (M-4)=0 ∧ V 4=9 ∧
      carry V (M-5)=0 ∧ R 4=6 ∧ carry R (K-4)=0 := by
    rcases uFourthModes with zero | nine <;> omega
  have middleCuts :
      carry T (K-5)=0 ∧ carry S (K-5)=0 ∧
      carry R 5=0 ∧ extended R K (K-5)=6+carry R (K-5) ∧
      V 5≤9 := by omega
  have sSixthLower : 3≤S 5 := by omega
  have rSixthLower : 6≤R 5 := by omega
  have rSixthHigh : 10≤R 5 := by
    by_contra small
    have below : R 5≤9 := by omega
    have tooLarge : 12≤V 5 := by omega
    omega
  have rSixthRange : 10≤R 5 ∧ R 5≤12 ∧ carry R (K-5)=1 := by omega
  have sSixthRange : 5≤S 5 ∧ S 5≤6 := by omega
  have tSixthTwo : T 5=2 := by omega
  have pNeutral :
      Pold 5=9 ∧ carry Pold (J-5)=1 ∧ carry Pold 6=1 := by omega
  change H 5=4
  omega

private theorem same_actual_older_five_range
    (u : Nat) (held : FourteenEightZeroFourFourteenAt u)
    (secondOne : ActualColumns (u-2) 1=1)
    (previous : GrowingFifteenPreviousAt u)
    (epsilonZero : carry (ActualColumns (u-9)) (ActualWidth (u-9)-1)=0)
    (fFour : ActualColumns (u-13) 3=4)
    (oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1)
    (lambdaZero : carry (ActualColumns (u-15)) (ActualWidth (u-15)-3)=0)
    (pTen : ActualColumns (u-15) 4=10) :
    ActualColumns (u-15) 5=17 →
    ActualColumns (u-15) 6=5 →
    5≤ActualColumns (u-7) 5 ∧ ActualColumns (u-7) 5≤8 := by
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
  intro pSeventeen pFive
  change Polder 5=17 at pSeventeen
  change Polder 6=5 at pFive
  have nRoomSeven : 7≤N := by
    by_cases wide : 7≤N
    · exact wide
    · have narrow : N=6 := by omega
      have mirror := pAd.2.2.2.1 5 (by omega)
      rw [show N-1-5=0 by omega] at mirror
      omega
  have bWidth : Z+1=V := _bWidth
  have previousRows := previous
  dsimp only [GrowingFifteenPreviousAt] at previousRows
  obtain ⟨hRoom,_hAd,_hWidth,_hGrow,_hMap,_hHead,_hSecond,
    _hOrdTwo,_hThird,_hOrdThree,_hFourth,_hOrdFour,_hFifth,
    _aWidth,aAd,aFlat,aMap,_aHead,_aOrdOne,_aRefOne,_aSecond,
    _aOrdTwo,_aRefTwo,_aThird,_aOrdThree,_aRefThree,_aOrdFour,
    _aFourthModes⟩ := previousRows
  change 7≤V at hRoom
  change Admissible V Aold at aAd
  change carry Aold V=0 at aFlat
  change (∀ j, nextColumns Aold V j=H j) at aMap
  /- The SAME widths are N, J=N+1, Z=J+1 and V=Z+1.
     The Polder width6 mirror is rejected before the actual index6 cells.
     The Bold index4 delayed inlet above remains explicit. -/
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
  have aSix := actual_flat_cell Aold V 5 (H 5) aAd
    (by omega) aFlat (aMap 5)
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
  rcases aSix with ⟨a6Bound,_a6Lo,a6Hi,_a6LoNext,a6HiNext,
    a6Ord,a6Ref,a6Emit⟩
  have pSixPorts :
      carry Polder 6=1 ∧ carry Polder (N-5)=1 ∧
      carry Polder (N-6)=0 ∧ extended Polder N (N-6)=7 := by omega
  have gSixPorts :
      Gold 6=13 ∧ carry Gold (J-6)=1 ∧ carry Gold (J-5)=1 ∧
      carry Gold 6=0 ∧ extended Gold J (J-6)=0 := by omega
  have fSixPorts :
      F 5=14 ∧ F 6=3 ∧ carry F 6=1 ∧ carry F (Z-6)=0 := by omega
  have eSixPorts :
      Eold 5=8 ∧ carry Eold 6=0 ∧
      Eold 6=7+carry F (Z-7) ∧ carry Eold (Z-6)=0 := by omega
  have dSixPorts :
      Dold 5=17 ∧ carry Dold 6=1 ∧
      Dold 6=14+2*carry F (Z-7)+carry Eold (Z-7) ∧
      14≤Dold 6 ∧ Dold 6≤17 ∧ carry Dold (Z-6)=1 := by omega
  have cSixPorts :
      Cold 5=16 ∧ carry Cold 6=1 ∧
      Cold 6+19=2*Dold 6+carry Dold (Z-7) := by omega
  have bSixPorts :
      Bold 5=12+carry Cold (Z-6) ∧ carry Bold 5=0 := by omega
  have aSixPorts :
      Aold 5=2+carry Cold (Z-6) ∧ carry Aold 5=1 ∧
      carry Aold (V-5)=0 ∧
      H 5=5+2*carry Cold (Z-6)+carry Aold (V-6) := by omega
  change 5≤H 5 ∧ H 5≤8
  constructor <;> omega

theorem same_supplied_c14_seventeen_zero_sixth_five_excluded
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
    ((((((((((((((((((((((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
        C14XiZeroLowCallbackAt u)) ∧
      (columnSum v K 4=0 →
        carry (columnSum c J) (J-6)=0 →
        carry (columnSum w K) (K-7)≠0)) ∧
      (columnSum v K 4=0 → ActualColumns (u-15) 6≠5) := by
  have whole := same_supplied_c14_seventeen_zero_low_middle_excluded u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero K J v w c rows
  refine ⟨whole,?_⟩
  intro targetZero pFive
  have zeroTarget := whole.1.1.1.1.1.1.2 targetZero
  dsimp only [C14XiZeroZeroTargetAt] at zeroTarget
  obtain ⟨pTen,pSeventeen,_pNextNot,_aNine,_sourceFifth,_cEleven,_cSeventh⟩ :=
    zeroTarget
  have lowWhole := same_original_c14_seventeen_zero_d8_low u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero
  have sixth : OlderSixthAt u := lowWhole.1.2
  have old := lowWhole.1.1.1
  have selectedCuts := old.1.2.2.2.1 seventeen
  have fFour : ActualColumns (u-13) 3=4 := (selectedCuts.2 xiZero).2
  have oldOne : carry (ActualColumns (u-7)) (ActualWidth (u-7)-2)=1 :=
    old.2 seventeen
  have forward := old.1.2.2.1
  dsimp only [C14HighForwardCutsAt] at forward
  simp only [Nat.sub_sub] at forward
  have sameSeventeen : ActualColumns (u-20) 3=17 := by
    simpa only [Nat.sub_sub] using seventeen
  have lambdaZero : carry (ActualColumns (u-15)) (ActualWidth (u-15)-3)=0 :=
    (forward.1 sameSeventeen).1
  have hRange := same_actual_older_five_range u held secondOne previous
    epsilonZero fFour oldOne lambdaZero pTen pSeventeen pFive
  have callback := same_actual_callback_low_sixth u held secondOne previous
    sixth hRange.2
  omega

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenXiZeroSixthFiveExcluded
