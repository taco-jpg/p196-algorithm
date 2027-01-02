import P196.Direct196Nongrowth.ActualFourteenSixteenC14SeventeenEighteenExcluded

/- SOURCE_ONLY_UNCOMPILED.
These consequences require the SAME supplied A17/xi0 fifteen-input bridge.
They do not validate the rejected generic0edc proof or its old report.
Actual H→Q supplies Q admissibility and both reflected carry bounds. -/
namespace Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes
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

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 8192
set_option maxHeartbeats 8000000


structure OlderSeventeenBoundsAt (u : Nat) : Prop where
  hFifth : ActualColumns (u-7) 5≤17
  qAdmissible :
    Admissible (ActualWidth (u-5)) (ActualColumns (u-6))
  highCut :
    carry (ActualColumns (u-7)) (ActualWidth (u-7)-4)=1 →
      carry (ActualColumns (u-6)) (ActualWidth (u-5)-5)=0
  pFifth : ActualColumns (u-5) 4≤12

theorem same_older_sixth_below_eighteen
    (u : Nat) (previous : GrowingFifteenPreviousAt u)
    (supplied : OlderSixthAt u)
    (below : ActualColumns (u-7) 5≠18) :
    OlderSixthAt u ∧ OlderSeventeenBoundsAt u := by
  have original := supplied
  let H := ActualColumns (u-7)
  let Q := ActualColumns (u-6)
  let P := ActualColumns (u-5)
  let V := ActualWidth (u-7)
  let J := ActualWidth (u-5)
  let delta := carry H (V-4)
  let eta := carry Q (J-5)
  have hAd : Admissible V H := previous.2.1
  have hWidth : V+1=J := previous.2.2.1
  have hGrow : carry H V=1 := previous.2.2.2.1
  have hMap : ∀ j, nextColumns H V j=Q j := previous.2.2.2.2.1
  have nextAd := NormalizationBridge.admissible_next H V hAd
  simp only [nextWidth,hGrow,Nat.one_ne_zero,if_false] at nextAd
  rw [hWidth] at nextAd
  have qAd : Admissible J Q :=
    NormalizationBridge.admissible_congr J (nextColumns H V) Q
      nextAd (fun j _ => hMap j)
  have deltaBound := carry_bounded H V hAd.2.2.1 (V-4) (by omega)
  have etaBound := carry_bounded Q J qAd.2.2.1 (J-5) (by omega)
  change delta≤1 at deltaBound
  change eta≤1 at etaBound
  change H 5≠18 at below
  dsimp only [OlderSixthAt] at supplied
  obtain ⟨_hLower,hUpper,_hCut,_hDelay,_hNext,_hOrdinary,
    _qSix,_qNext,_qOrdinary,_pSix,pFifth,_pUpper,
    high,_neutral,_exceptional,_joint⟩ := supplied
  change H 5≤18 at hUpper
  change P 4=10+2*delta+eta at pFifth
  have hSeventeen : H 5≤17 := by omega
  have highCut : delta=1 → eta=0 := by
    intro one
    rcases high one with regular | exceptional
    · exact regular.2.1
    · exact False.elim (below exceptional.1)
  have pTwelve : P 4≤12 := by
    by_cases one : delta=1
    · have zero := highCut one
      omega
    · have zero : delta=0 := by omega
      omega
  exact ⟨original,hSeventeen,qAd,highCut,pTwelve⟩

theorem same_supplied_c14_seventeen_sixth_bounds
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
    ((((((((FourteenEightZeroFourFourteenAt u ∧ EarlierFourthPortsAt u ∧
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
          (columnSum v K) (columnSum w K) (columnSum c J)))) ∧ ActualColumns (u-7) 5≠18) ∧ OlderSeventeenBoundsAt u := by
  have whole := same_supplied_c14_seventeen_eighteen_excluded u held secondOne
    previous epsilonZero alphaFourteen zero seventeen xiZero K J v w c rows
  have six := whole.1.1.1.1.2
  have bounded := same_older_sixth_below_eighteen u previous six whole.2
  exact ⟨whole,bounded.2⟩

end Direct196Nongrowth.ActualFourteenSixteenC14SeventeenSixthModes
