import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenGoldOne

/- SOURCE_ONLY_UNCOMPILED.
This uses the corrected270 D8 exception, never the rejected0edc bound.
Its actual next D/E/F cells and the grown G cell contradict Gold nextcut1.
The SAME supplied fifteen-input result remains first. No new caller premise,
selector, coefficient-index shift, original17 transport or native claim. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenEighteenExcluded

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

theorem same_actual_eighteen_gold_one_impossible
    (u : Nat) (held : EighteenSixthAt u)
    (goldOne : carry (ActualColumns (u-14)) (ActualWidth (u-14)-5)=1) :
    False := by
  let C := ActualColumns (u-10)
  let D := ActualColumns (u-11)
  let E := ActualColumns (u-12)
  let F := ActualColumns (u-13)
  let G := ActualColumns (u-14)
  let Z := ActualWidth (u-9)
  let J := ActualWidth (u-14)
  let N := ActualWidth (u-15)
  change carry G (J-5)=1 at goldOne
  dsimp only [EighteenSixthAt] at held
  obtain ⟨widths,maps,dPorts,ePorts,fPorts,gPorts,_pPorts,_bits⟩ := held
  obtain ⟨nRoom,nWidth,jWidth,_dWidth,_eWidth,_fWidth⟩ := widths
  change 6≤N at nRoom
  change N+1=J at nWidth
  change J+1=Z at jWidth
  have gRoom : 7≤J := by omega
  have flatRoom : 8≤Z := by omega
  obtain ⟨_cAd,dAd,eAd,fAd,gAd,_pAd,_cFlat,dFlat,eFlat,fFlat,
    gGrow,_pGrow,dMap,eMap,fMap,gMap,_pMap⟩ := maps
  change Admissible Z D at dAd
  change Admissible Z E at eAd
  change Admissible Z F at fAd
  change Admissible J G at gAd
  change carry D Z=0 at dFlat
  change carry E Z=0 at eFlat
  change carry F Z=0 at fFlat
  change carry G J=1 at gGrow
  change (∀ j, nextColumns D Z j=C j) at dMap
  change (∀ j, nextColumns E Z j=D j) at eMap
  change (∀ j, nextColumns F Z j=E j) at fMap
  change (∀ j, nextColumns G J j=F j) at gMap
  have dRefSix : carry D (Z-6)=1 := dPorts.2.2.2.2.2.2.2.2
  have eOrdSix : carry E 6=1 := ePorts.2.2.2.2.1
  have eRefSix : carry E (Z-6)=1 := ePorts.2.2.2.2.2
  have fOrdSix : carry F 6=0 := fPorts.2.2.2.2.1
  have fRefSix : carry F (Z-6)=1 := fPorts.2.2.2.2.2
  change G 4=5 ∧ carry G 5=0 ∧ carry G (J-4)=0 ∧
    G 5=1+9*carry G (J-5) ∧ carry G 6=carry G (J-5) ∧
    extended G J (J-5)=5+carry G (J-5) at gPorts
  have gSixth : G 5=10 := by omega

  /- Actual G index5 supplies the delay into index6. Its source width J
     is separate from the D/E/F target width Z=J+1. -/
  have gFive := actual_grow_cell G J 5 (F 5) gAd
    (by omega) gGrow (gMap 5)
  rcases gFive with ⟨_gFiveBound,_gFiveLo,_gFiveHi,_gFiveLoNext,gFiveHiNext,
    _gFiveOrd,_gFiveRef,gFiveDelay,_gFiveEmit⟩
  have delaySix : extended G J (J-6)=carry G (J-6) := by omega
  have delayUpper : extended G J (J-6)≤1 := by omega

  /- These are genuine index6 cells; no index4/5 bound is shifted.
     The adjacent reflected cuts are Z-6/Z-7 and J-6/J-7. -/
  have dSix := actual_flat_cell D Z 6 (C 6) dAd
    (by omega) dFlat (dMap 6)
  have eSix := actual_flat_cell E Z 6 (D 6) eAd
    (by omega) eFlat (eMap 6)
  have fSix := actual_flat_cell F Z 6 (E 6) fAd
    (by omega) fFlat (fMap 6)
  have gSix := actual_grow_cell G J 6 (F 6) gAd
    (by omega) gGrow (gMap 6)
  rcases dSix with ⟨_dBound,_dLo,_dHi,_dLoNext,dHiNext,
    _dOrd,dRef,_dEmit⟩
  rcases eSix with ⟨eBound,_eLo,_eHi,_eLoNext,eHiNext,
    _eOrd,eRef,eEmit⟩
  rcases fSix with ⟨fBound,_fLo,_fHi,_fLoNext,fHiNext,
    _fOrd,fRef,fEmit⟩
  rcases gSix with ⟨_gBound,_gLo,_gHi,_gLoNext,_gHiNext,
    _gOrd,_gRef,_gDelay,gEmit⟩
  have dLower : 9≤D 6 := by omega
  have dEquation : D 6+20=2*E 6+1+carry E (Z-7) := by omega
  have eLower : 14≤E 6 := by omega
  have fUpper : F 6≤10 := by omega
  have fModes : F 6=9 ∨ F 6=10 := by omega
  have eModes : E 6=9 ∨ E 6=0 ∨ E 6=1 := by
    rcases fModes with neutralNine | ten <;> omega
  have eUpper : E 6≤9 := by omega
  omega

theorem same_supplied_c14_seventeen_eighteen_excluded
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
    (((((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
          (columnSum v K) (columnSum w K) (columnSum c J)))) ∧ ActualColumns (u-7) 5≠18 := by
  have whole := same_supplied_c14_seventeen_gold_one u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero K J v w c rows
  refine ⟨whole,?_⟩
  intro eighteen
  have goldOne := (whole.2 eighteen).1
  have six := whole.1.1.1.2
  dsimp only [OlderSixthAt] at six
  obtain ⟨_hLow,_hUpper,_hCut,_hDelay,_hNext,_hOrdinary,
    _qSix,_qNext,_qOrdinary,_pSix,_pFive,_pUpper,
    _high,_neutral,exceptional,_joint⟩ := six
  exact same_actual_eighteen_gold_one_impossible u (exceptional eighteen) goldOne

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenEighteenExcluded
