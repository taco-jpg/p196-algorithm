import Lean
import P196.Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenNextBound
import P196.CapActualFirstHitNineRunTwentyTwoG12Exclusion
import P196.Actual196BSecondNongrowingRootOneLowReturnObstruction

/-!
Retain the complete original I17=8/I18=4 selected-exit history and its SAME maps.
In the existing selected-fourteen arm, k=20. The additional I21=10 condition
forces I22=4, then the SAME growing J to I map bounds I23 by10 while the
outgoing reverse port bounds it below by9. Both source-nine outcomes remain.

The incoming tracking, original witness reconstruction, left seed and
three-growing buffer transport reuse the exact prior f742, b3ff, 048 and629
proof scaffolds and APIs, without new generic transport credit. The new
positive-contact adapter supplies E23 positivity from the retained H to G
to F to E maps. No earlier GrowingLow or shifted FirstHit is assumed.
-/
namespace Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenRestriction

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196OneGrowthFirstHitNine
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightOriginalNineExit
open CapActualFirstHitNineRunTwentySixExitObstruction
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open Actual196FirstGrowingFifteenEThreeSixteenThirteenNextRestriction
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenBeforeTwentyThree
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightEvenFourteen
open Actual196FirstGrowingFifteenEThreeSixteenThirteenEightPostRunTwentyTwoContact
open OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumnKernel.PalindromeBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneGrowingHighReturnOriginalSuccessor
open Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity
open CapActualFirstHitFirstFamilyZeroSixthLink
open CapActualFirstHitNineRunLengthBound CapActualFirstHitNineRunWidthBudget
open Actual196C2BOneJZeroPositiveBoundaryCoupling Actual196C2BOneSameCOriginalSuccessor
open CapActualFirstHitNineRunTopExitObstruction
open CapActualFirstHitNineRunFortyExitObstruction
open CapActualFirstHitNineRunThirtyEightExitObstruction
open CapActualFirstHitNineRunThirtyFourExitObstruction
open CapActualFirstHitNineRunTwentyFourContactObstruction
open CapActualFirstHitNineRunTwentyFourExitObstruction
open Actual196OneGrowthFirstHitPreimage
open CapActualFirstHitNineRunTwentyTwoContactMode
open CapActualFirstHitNineRunTwentyTwoContactObstruction

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

macro "fourteenTenG12%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyTwoG12Exclusion
    (`CapActualFirstHitNineRunTwentyTwoG12Exclusion ++ n.getId)))

private theorem ten_one_contact
    (h g f e a b c d z : Nat)
    (ha : a<2) (hb : b<2) (hc : c<2)
    (rf : SevenColumn.carry f d=0)
    (re : SevenColumn.carry e z=0)
    (ih : h=SevenColumn.lowDigit 10 1+SevenColumn.lowDigit 10 a)
    (hg : g=SevenColumn.lowDigit h 1+SevenColumn.lowDigit h b)
    (gf : f=SevenColumn.lowDigit g 1+SevenColumn.lowDigit g c)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f d) :
    h=1 ∧ g=4 ∧ f=9 ∧ e=9 ∧ a=0 ∧ b=1 ∧ c=0 ∧ d=0 ∧ z=0 := by
  unfold SevenColumn.carry SevenColumn.lowDigit at *
  have ha0 : a=0 := by
    by_cases hz : a=0
    · exact hz
    · have ha1 : a=1 := by omega
      have hh2 : h=2 := by omega
      have hg5 : g=5 ∨ g=6 := by omega
      rcases hg5 with hg5|hg6
      · omega
      · omega
  have hh1 : h=1 := by omega
  have hb1 : b=1 := by
    by_cases ho : b=1
    · exact ho
    · have hb0 : b=0 := by omega
      have hg3 : g=3 := by omega
      have hf78 : f=7 ∨ f=8 := by omega
      rcases hf78 with hf7|hf8
      · omega
      · omega
  have hg4 : g=4 := by omega
  have hc0 : c=0 := by omega
  have hf9 : f=9 := by omega
  have hd0 : d=0 := by omega
  have he9 : e=9 := by omega
  have hz0 : z=0 := by omega
  exact ⟨hh1,hg4,hf9,he9,ha0,hb1,hc0,hd0,hz0⟩

private theorem one_zero_zero_one_next
    (i h g f e a b c d z : Nat)
    (ha : a<2) (hb : b<2) (hc : c<2)
    (ri : SevenColumn.carry i a=0)
    (rh : SevenColumn.carry h b=1)
    (rg : SevenColumn.carry g c=0)
    (rf : SevenColumn.carry f d=0)
    (re : SevenColumn.carry e z=0)
    (ih : h=SevenColumn.lowDigit i 1+SevenColumn.lowDigit i a)
    (hg : g=SevenColumn.lowDigit h 0+SevenColumn.lowDigit h b)
    (gf : f=SevenColumn.lowDigit g 0+SevenColumn.lowDigit g c)
    (fe : e=SevenColumn.lowDigit f 1+SevenColumn.lowDigit f d) :
    (i=4 ∧ a=1) ∨
    (f=9 ∧ e=9 ∧ d=0 ∧ z=0) ∨
    (h=11 ∧ g=2 ∧ f=4 ∧ e=9 ∧ b=0 ∧ c=0 ∧ d=0 ∧ z=0) := by
  unfold SevenColumn.carry SevenColumn.lowDigit at *
  have hi8 : i≤8 := by
    by_cases hi9 : i=9
    · have ha0 : a=0 := by omega
      have hh9 : h=9 := by omega
      have hb1 : b=1 := by omega
      have hg9 : g=9 := by omega
      have hc0 : c=0 := by omega
      have hf18 : f=18 := by omega
      omega
    · omega
  have hh : h=2*i+1+a := by omega
  have hh10 : 10≤h := by
    by_cases hh9 : h=9
    · have hb1 : b=1 := by omega
      have hg9 : g=9 := by omega
      have hc0 : c=0 := by omega
      have hf18 : f=18 := by omega
      omega
    · omega
  by_cases hf9 : f=9
  · have hd0 : d=0 := by omega
    have he9 : e=9 := by omega
    have hz0 : z=0 := by omega
    exact Or.inr (Or.inl ⟨hf9,he9,hd0,hz0⟩)
  have hf4 : f≤4 := by omega
  have hg2 : g≤2 := by omega
  have hhcases : h=10 ∨ h=11 := by omega
  rcases hhcases with hh10|hh11
  · have hi4 : i=4 := by omega
    have ha1 : a=1 := by omega
    exact Or.inl ⟨hi4,ha1⟩
  · have hb0 : b=0 := by omega
    have hg2 : g=2 := by omega
    have hc0 : c=0 := by omega
    have hf4 : f=4 := by omega
    have hd0 : d=0 := by omega
    have he9 : e=9 := by omega
    have hz0 : z=0 := by omega
    exact Or.inr (Or.inr ⟨hh11,hg2,hf4,he9,hb0,hc0,hd0,hz0⟩)

private theorem post_fourteen_ten_ports
    (L N M V v : Nat) (I H G F E A P C : Nat → Nat)
    (base : FirstGrowingEighthFrame L N M V v I H G F E A P C)
    (h23L : 23<L) (hi20 : I 20=14) (hi21 : I 21=10)
    (hil : DecimalDigits.carry I 20=0)
    (hhl : DecimalDigits.carry H 20=1)
    (hgl : DecimalDigits.carry G 20=1)
    (hfl : DecimalDigits.carry F 20=1)
    (hhr : DecimalDigits.carry H (L-20)=0)
    (hgr : DecimalDigits.carry G (L-20)=0)
    (hfr : DecimalDigits.carry F (L-20)=0)
    (her : DecimalDigits.carry E (L-20)=0) :
    E 20=9 ∧ E 21=9 ∧
    ((I 22=4 ∧ DecimalDigits.carry I (L-23)=1) ∨
      (F 22=9 ∧ E 22=9 ∧ DecimalDigits.carry F 22=1 ∧
        DecimalDigits.carry F (L-23)=0 ∧ DecimalDigits.carry E (L-23)=0) ∨
      (H 22=11 ∧ E 22=9 ∧ DecimalDigits.carry H (L-23)=0 ∧
        DecimalDigits.carry G (L-23)=0 ∧ DecimalDigits.carry F (L-23)=0 ∧
        DecimalDigits.carry E (L-23)=0)) := by
  have h20L : 20<L := by omega
  have h21L : 21<L := by omega
  have h22L : 22<L := by omega
  have hHr20 := (eThreeSevenFolded% reverse_frame) H L 20
    base.admissible_H h20L
  simp only [Nat.reduceAdd] at hHr20
  rw [hhr] at hHr20
  have hGr20 := (eThreeSevenFolded% reverse_frame) G L 20
    base.admissible_G h20L
  simp only [Nat.reduceAdd] at hGr20
  rw [hgr] at hGr20
  have hFr20 := (eThreeSevenFolded% reverse_frame) F L 20
    base.admissible_F h20L
  simp only [Nat.reduceAdd] at hFr20
  rw [hfr] at hFr20
  have hEr20 := (eThreeSevenFolded% reverse_frame) E L 20
    base.admissible_E h20L
  simp only [Nat.reduceAdd] at hEr20
  rw [her] at hEr20
  have hIH20 := (eThreeSevenFolded% nongrowing_emission) I L 20
    base.admissible_I h20L base.mode_I
  simp only [Nat.reduceAdd] at hIH20
  rw [base.map_IH 20 h20L,hil] at hIH20
  have hHG20 := (eThreeSevenFolded% nongrowing_emission) H L 20
    base.admissible_H h20L base.mode_H
  simp only [Nat.reduceAdd] at hHG20
  rw [base.map_HG 20 h20L,hhl] at hHG20
  have hGF20 := (eThreeSevenFolded% nongrowing_emission) G L 20
    base.admissible_G h20L base.mode_G
  simp only [Nat.reduceAdd] at hGF20
  rw [base.map_GF 20 h20L,hgl] at hGF20
  have hFE20 := (eThreeSevenFolded% nongrowing_emission) F L 20
    base.admissible_F h20L base.mode_F
  simp only [Nat.reduceAdd] at hFE20
  rw [base.map_FE 20 h20L,hfl] at hFE20
  rw [hi20] at hIH20
  obtain ⟨hh20,hg20,hf20,_hiBack21,_hhBack21,_hgBack21⟩ :=
    (postRunFourteen% post_fourteen_f_nine)
      (H 20) (G 20) (F 20)
      (DecimalDigits.carry I (L-21)) (DecimalDigits.carry H (L-21))
      (DecimalDigits.carry G (L-21))
      ((eThreeSevenFolded% port_bit) I L 21 base.admissible_I)
      hHr20 hGr20 hIH20 hHG20 hGF20
  have hfBack21 : DecimalDigits.carry F (L-21)=0 := by
    rw [hf20] at hFr20
    unfold SevenColumn.carry at hFr20
    omega
  have he20 : E 20=9 := by
    rw [hf20,hfBack21] at hFE20
    exact hFE20
  have heBack21 : DecimalDigits.carry E (L-21)=0 := by
    rw [he20] at hEr20
    unfold SevenColumn.carry at hEr20
    omega
  have hIlow21 : DecimalDigits.carry I 21=1 := by
    change SevenColumn.carry (I 20) (DecimalDigits.carry I 20)=1
    rw [hi20,hil]
    all_goals decide +kernel
  have hHlow21 : DecimalDigits.carry H 21=1 := by
    change SevenColumn.carry (H 20) (DecimalDigits.carry H 20)=1
    rw [hh20,hhl]
    all_goals decide +kernel
  have hGlow21 : DecimalDigits.carry G 21=1 := by
    change SevenColumn.carry (G 20) (DecimalDigits.carry G 20)=1
    rw [hg20,hgl]
    all_goals decide +kernel
  have hFlow21 : DecimalDigits.carry F 21=1 := by
    change SevenColumn.carry (F 20) (DecimalDigits.carry F 20)=1
    rw [hf20,hfl]
    all_goals decide +kernel
  have hFr21 := (eThreeSevenFolded% reverse_frame) F L 21
    base.admissible_F h21L
  simp only [Nat.reduceAdd] at hFr21
  rw [hfBack21] at hFr21
  have hEr21 := (eThreeSevenFolded% reverse_frame) E L 21
    base.admissible_E h21L
  simp only [Nat.reduceAdd] at hEr21
  rw [heBack21] at hEr21
  have hIH21 := (eThreeSevenFolded% nongrowing_emission) I L 21
    base.admissible_I h21L base.mode_I
  simp only [Nat.reduceAdd] at hIH21
  rw [base.map_IH 21 h21L,hIlow21] at hIH21
  have hHG21 := (eThreeSevenFolded% nongrowing_emission) H L 21
    base.admissible_H h21L base.mode_H
  simp only [Nat.reduceAdd] at hHG21
  rw [base.map_HG 21 h21L,hHlow21] at hHG21
  have hGF21 := (eThreeSevenFolded% nongrowing_emission) G L 21
    base.admissible_G h21L base.mode_G
  simp only [Nat.reduceAdd] at hGF21
  rw [base.map_GF 21 h21L,hGlow21] at hGF21
  have hFE21 := (eThreeSevenFolded% nongrowing_emission) F L 21
    base.admissible_F h21L base.mode_F
  simp only [Nat.reduceAdd] at hFE21
  rw [base.map_FE 21 h21L,hFlow21] at hFE21

  rw [hi21] at hIH21
  obtain ⟨hh21,hg21,hf21,he21,hiR22,hhR22,hgR22,hfR22,heR22⟩ :=
    ten_one_contact (H 21) (G 21) (F 21) (E 21)
      (DecimalDigits.carry I (L-22)) (DecimalDigits.carry H (L-22))
      (DecimalDigits.carry G (L-22)) (DecimalDigits.carry F (L-22))
      (DecimalDigits.carry E (L-22))
      ((eThreeSevenFolded% port_bit) I L 22 base.admissible_I)
      ((eThreeSevenFolded% port_bit) H L 22 base.admissible_H)
      ((eThreeSevenFolded% port_bit) G L 22 base.admissible_G)
      hFr21 hEr21 hIH21 hHG21 hGF21 hFE21
  have hIlow22 : DecimalDigits.carry I 22=1 := by
    change SevenColumn.carry (I 21) (DecimalDigits.carry I 21)=1
    rw [hi21,hIlow21]
    all_goals decide +kernel
  have hHlow22 : DecimalDigits.carry H 22=0 := by
    change SevenColumn.carry (H 21) (DecimalDigits.carry H 21)=0
    rw [hh21,hHlow21]
    all_goals decide +kernel
  have hGlow22 : DecimalDigits.carry G 22=0 := by
    change SevenColumn.carry (G 21) (DecimalDigits.carry G 21)=0
    rw [hg21,hGlow21]
    all_goals decide +kernel
  have hFlow22 : DecimalDigits.carry F 22=1 := by
    change SevenColumn.carry (F 21) (DecimalDigits.carry F 21)=1
    rw [hf21,hFlow21]
    all_goals decide +kernel
  have hIr22 := (eThreeSevenFolded% reverse_frame) I L 22
    base.admissible_I h22L
  simp only [Nat.reduceAdd] at hIr22
  rw [hiR22] at hIr22
  have hHr22 := (eThreeSevenFolded% reverse_frame) H L 22
    base.admissible_H h22L
  simp only [Nat.reduceAdd] at hHr22
  rw [hhR22] at hHr22
  have hGr22 := (eThreeSevenFolded% reverse_frame) G L 22
    base.admissible_G h22L
  simp only [Nat.reduceAdd] at hGr22
  rw [hgR22] at hGr22
  have hFr22 := (eThreeSevenFolded% reverse_frame) F L 22
    base.admissible_F h22L
  simp only [Nat.reduceAdd] at hFr22
  rw [hfR22] at hFr22
  have hEr22 := (eThreeSevenFolded% reverse_frame) E L 22
    base.admissible_E h22L
  simp only [Nat.reduceAdd] at hEr22
  rw [heR22] at hEr22
  have hIH22 := (eThreeSevenFolded% nongrowing_emission) I L 22
    base.admissible_I h22L base.mode_I
  simp only [Nat.reduceAdd] at hIH22
  rw [base.map_IH 22 h22L,hIlow22] at hIH22
  have hHG22 := (eThreeSevenFolded% nongrowing_emission) H L 22
    base.admissible_H h22L base.mode_H
  simp only [Nat.reduceAdd] at hHG22
  rw [base.map_HG 22 h22L,hHlow22] at hHG22
  have hGF22 := (eThreeSevenFolded% nongrowing_emission) G L 22
    base.admissible_G h22L base.mode_G
  simp only [Nat.reduceAdd] at hGF22
  rw [base.map_GF 22 h22L,hGlow22] at hGF22
  have hFE22 := (eThreeSevenFolded% nongrowing_emission) F L 22
    base.admissible_F h22L base.mode_F
  simp only [Nat.reduceAdd] at hFE22
  rw [base.map_FE 22 h22L,hFlow22] at hFE22
  have split := one_zero_zero_one_next (I 22) (H 22) (G 22) (F 22) (E 22)
    (DecimalDigits.carry I (L-23)) (DecimalDigits.carry H (L-23))
    (DecimalDigits.carry G (L-23)) (DecimalDigits.carry F (L-23))
    (DecimalDigits.carry E (L-23))
    ((eThreeSevenFolded% port_bit) I L 23 base.admissible_I)
    ((eThreeSevenFolded% port_bit) H L 23 base.admissible_H)
    ((eThreeSevenFolded% port_bit) G L 23 base.admissible_G)
    hIr22 hHr22 hGr22 hFr22 hEr22 hIH22 hHG22 hGF22 hFE22
  refine ⟨he20,he21,?_⟩
  rcases split with four|contact|small
  · exact Or.inl four
  · obtain ⟨hf22,he22,hfBack,heBack⟩ := contact
    exact Or.inr (Or.inl ⟨hf22,he22,hFlow22,hfBack,heBack⟩)
  · obtain ⟨hh22,_hg22,_hf22,he22,hhBack,hgBack,hfBack,heBack⟩ := small
    exact Or.inr (Or.inr ⟨hh22,he22,hhBack,hgBack,hfBack,heBack⟩)

private theorem same_incoming_fourteen_ten_four
    (R K S L N M V v : Nat) (r q j I H G F E A P C : Nat → Nat)
    (a b c d e f g h x y z v0 w n : Nat)
    (history : FifteenEThreeTwelveSevenTwelfthFrame R K S L N M V v
      r q j I H G F E A P C a b c d e f g h x y z v0 w n)
    (hwide : 24<L)
    (hi12 : I 12=14) (hi13 : I 13=10) (hi16 : I 16=13)
    (hi17 : I 17=8) (hi19 : I 19=9) (hi20 : I 20=14)
    (hi21 : I 21=10) (hi22 : I 22=4) :
    I 23≤10 := by
  have eleven := history.previous
  have tenth := eleven.previous
  have prior := tenth.previous
  have following := prior.previous
  have ports := following.previous_ninth.previous_ports
  have incoming := ports.previous_incoming
  have hSL := incoming.width_ji
  have h23S : 23<S := by omega
  have first := refine_fourteen_ten_nine_run_twelve_contact
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13
  obtain ⟨_saved,_hi14,hj14,_hh14,_hg14,_hf14,_he14,hi15,_tail⟩ := first
  have next := refine_sixteen_thirteen_next
    R K S L N M V v r q j I H G F E A P C
    a b c d e f g h x y z v0 w n history hi12 hi13 hi16
  obtain ⟨_hh17,_hg17,_hf17,_he17,_hir18,_hhr18,_hgr18,_hfr18,_her18,
    hi18,_following⟩ := next.2.2 hi17
  have hjl15 : DecimalDigits.carry j 15=1 := by
    change SevenColumn.carry (j 14) (DecimalDigits.carry j 14)=1
    rw [hj14]
    have hb := DecimalDigits.carry_bounded j S incoming.j_admissible.2.2.1
      14 (by omega)
    unfold SevenColumn.carry
    omega
  obtain ⟨hj15,hjl16⟩ := (postTenIncoming% tracked_growing_step) S L 15 1 8
    1 j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    (by decide)
    hj14 hjl15 hi15
  obtain ⟨hj16,hjl17⟩ := (postTenIncoming% tracked_growing_step) S L 16 8 5
    (DecimalDigits.carry j (S-15)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 15 incoming.j_admissible)
    hj15 hjl16 hi16
  obtain ⟨hj17,hjl18⟩ := (postTenIncoming% tracked_growing_step) S L 17 5 3
    (DecimalDigits.carry j (S-16)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 16 incoming.j_admissible)
    hj16 hjl17 hi17
  obtain ⟨hj18,hjl19⟩ := (postTenIncoming% tracked_growing_step) S L 18 3 1
    (DecimalDigits.carry j (S-17)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 17 incoming.j_admissible)
    hj17 hjl18 hi18
  obtain ⟨hj19,hjl20⟩ := (postTenIncoming% tracked_growing_step) S L 19 1 8
    (DecimalDigits.carry j (S-18)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 18 incoming.j_admissible)
    hj18 hjl19 hi19

  obtain ⟨hj20,hjl21⟩ := (postTenIncoming% tracked_growing_step) S L 20 8 6
    (DecimalDigits.carry j (S-19)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 19 incoming.j_admissible)
    hj19 hjl20 hi20
  obtain ⟨hj21,hjl22⟩ := (postTenIncoming% tracked_growing_step) S L 21 6 4
    (DecimalDigits.carry j (S-20)) j I
    incoming.j_admissible hSL incoming.map_ji incoming.grow_j
    (by decide) (by omega) (by decide) (by decide) (by decide) (by decide)
    ((eThreeSevenFolded% port_bit) j S 20 incoming.j_admissible)
    hj20 hjl21 hi21
  have h22S : 22<S := by omega
  have hJI22 := (eThreeSevenFolded% growing_emission) j S 22
    incoming.j_admissible h22S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI22
  rw [incoming.map_ji 22 (by omega),hi22,hjl22,hj21] at hJI22
  have hJr21 := (eThreeSevenFolded% reverse_frame) j S 21
    incoming.j_admissible (by omega)
  simp only [Nat.reduceAdd] at hJr21
  rw [hj21] at hJr21
  have hJr22 := (eThreeSevenFolded% reverse_frame) j S 22
    incoming.j_admissible h22S
  simp only [Nat.reduceAdd] at hJr22
  have hj22bound : j 22<19 := by
    have hb := incoming.j_admissible.2.2.1 22 h22S
    omega
  have hb21 := (eThreeSevenFolded% port_bit) j S 21 incoming.j_admissible
  have hb22 := (eThreeSevenFolded% port_bit) j S 22 incoming.j_admissible
  have hb23 := (eThreeSevenFolded% port_bit) j S 23 incoming.j_admissible
  obtain ⟨hj22,hj22carry⟩ :=
    Actual196BSecondNongrowingRootOneLowReturnObstruction.growing_zero_balance
      4 (DecimalDigits.carry j (S-21)) (j 22)
      (DecimalDigits.carry j (S-22)) (DecimalDigits.carry j (S-23))
      hb21 hj22bound hb22 hb23 hJr21 hJI22 hJr22
  have hjl23 : DecimalDigits.carry j 23=DecimalDigits.carry j (S-22) := by
    change SevenColumn.carry (j 22) (DecimalDigits.carry j 22)=_
    rw [hjl22]
    exact hj22carry
  have hJI23 := (eThreeSevenFolded% growing_emission) j S 23
    incoming.j_admissible h23S (by decide) incoming.grow_j
  simp only [Nat.reduceSub] at hJI23
  rw [incoming.map_ji 23 (by omega),hjl23,hj22] at hJI23
  rw [hj22] at hJr22
  exact (Actual196BSecondNongrowingRootOneGrowingRestriction.growing_output_bounds
    0 (DecimalDigits.carry j (S-22)) (I 23) (j 23)
    (DecimalDigits.carry j (S-23)) hb22 hb23 hJr22 hJI23).2

private theorem original_twenty_two_positive_contact_impossible
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hinside : 23<L)
    (run : ∀ m, 16≤m → m<22 → columnSum e L m=9)
    (hE22 : columnSum e L 22=9)
    (hEback : carry (columnSum e L) (L-23)=0)
    (hpositive : 1≤columnSum e L 23) : False := by
  have same : SameCOriginalSuccessorFrame t V W0 c s :=
    history.1.1.1.1.1.1.2.2.1
  obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
    _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
    _hmapj,_hmapq,_hgrowj,_hgrowq,_frame,_extension,_ports,
    r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
    _head,_hguard,_ninth,_following,_hnext,_incoming,_tenth,eleven⟩ := history.2
  have hC10 : columnSum c V 10=0 :=
    (eleven hi7 hi8 hi9).previous.terminal_tenth.2.2.1
  have hC11 : columnSum c V 11=10 :=
    (eleven hi7 hi8 hi9).terminal_eleventh.2.2.1
  have twelve := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
  have base := twelve.previous.previous.previous.previous.previous_ninth.previous_ports.previous_remaining.previous.previous.1
  have fourteen := refine_fourteen_arm R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12
  obtain ⟨_oldFourteen,_incomingFourteen,_hH12,_hG12,_hF12,hE12,hA12,hP12,hC12,hnext13⟩ := fourteen
  have hE13 : columnSum e L 13=9 := by
    rcases hnext13 with h9 | h10 | h11 | h14
    · have hv := h9.1
      omega
    · exact h10.2.2.2.2
    · have hv := h11.1
      omega
    · have hv := h14.1
      omega
  have parity := refine_fourteen_ten_nine_run_parity R K S L N M V v
    (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
    (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
    (columnSum a N) (columnSum p M) (columnSum c V)
    ba bb bc bd be bf bg bh x y z v0 w n twelve hi12 hi13
  obtain ⟨_kept,_hI14,_hJ14,_hH14,_hG14,_hF14,hE14,_hI15,
    _hH15,_hG15,_hF15,hE15,_hIR16,_hHR16,_hGR16,_hFR16,_hER16,
    _h16L,_hcases,_exit⟩ := parity
  have hErun : ∀ m, 12≤m → m<23 → columnSum e L m=9 := by
    intro m hm hmk
    by_cases h12 : m=12
    · simpa only [h12] using hE12
    by_cases h13 : m=13
    · simpa only [h13] using hE13
    by_cases h14 : m=14
    · simpa only [h14] using hE14
    by_cases h15 : m=15
    · simpa only [h15] using hE15
    by_cases h22 : m=22
    · simpa only [h22] using hE22
    exact run m (by omega) (by omega)
  have hI11 : columnSum i L 11=9 :=
    (eleven hi7 hi8 hi9).incoming_eleventh.2.1
  have hL : 24<L := by
    by_cases heq : L=24
    · have hreflect := base.admissible_I.2.2.2.1 11 (by omega)
      have hindex : L-1-11=12 := by omega
      rw [hindex,hI11,hi12] at hreflect
      omega
    · omega
  obtain ⟨hCblock,hCright⟩ := (twentyTwoModePrior% contact_twenty_two_buffer)
    (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
    L N M V base.admissible_E base.admissible_A base.admissible_P
    frame.width_EA frame.width_AP frame.width_PC
    frame.mode_E frame.mode_A frame.mode_P frame.map_EA frame.map_AP frame.map_PC
    hL hA12 hP12 hC12 hEback hErun hpositive
  exact (twentyTwoLowPrior% original_twenty_two_buffer_impossible) tau W F t V W0
    gFinal final c s segment0 same time0
    (by
      have hw1 := frame.width_EA
      have hw2 := frame.width_AP
      have hw3 := frame.width_PC
      omega) hC10 hC11 hCblock hCright

theorem original_sixteen_thirteen_eight_fourteen_ten
    (tau W F t tI L N M V K0 W0 v : Nat)
    (gFinal final i h g f e a p c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F gFinal final)
    (frame : FirstGrowingActualFrame t L N M V v e a p c)
    (time0 : t+21=tau)
    (history : FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s)
    (hi7 : columnSum i L 7=11) (hi8 : columnSum i L 8=8)
    (hi9 : columnSum i L 9=7) (hi12 : columnSum i L 12=14)
    (hi13 : columnSum i L 13=10) (hi16 : columnSum i L 16=13)
    (hi17 : columnSum i L 17=8) :
    OriginalNineRunTwentySixExcludedHistory W t tI L N M V K0 W0 v
      i h g f e a p c s ∧
    FifteenEThreeTwelveSevenElevenActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s ∧
    columnSum e L 16=9 ∧ columnSum e L 17=9 ∧ columnSum e L 18=9 ∧
    ∃ k, 19≤k ∧ k≤22 ∧ k+1<L ∧
      (columnSum i L k=10 ∨ columnSum i L k=14) ∧
      DecimalDigits.carry (columnSum i L) k=0 ∧
      DecimalDigits.carry (columnSum h L) k=1 ∧
      DecimalDigits.carry (columnSum g L) k=1 ∧
      DecimalDigits.carry (columnSum f L) k=1 ∧
      DecimalDigits.carry (columnSum i L) (L-k)=1 ∧
      DecimalDigits.carry (columnSum h L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum g L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum f L) (L-k)=0 ∧
      DecimalDigits.carry (columnSum e L) (L-k)=0 ∧
      (∀ m, 19≤m → m<k →
        columnSum i L m=9 ∧ columnSum h L m=9 ∧ columnSum g L m=9 ∧
        columnSum f L m=9 ∧ columnSum e L m=9 ∧
        DecimalDigits.carry (columnSum e L) (L-m)=0)
      ∧ (columnSum i L k=14 → k≤22)
      ∧ (columnSum i L k=14 → k=20 ∨ k=22)
      ∧ (columnSum i L k=14 → k=20)
      ∧ (k=22 →
        columnSum i L 22=10 ∧ columnSum h L 22=0 ∧ columnSum g L 22=1 ∧
        columnSum f L 22≤4 ∧
        DecimalDigits.carry (columnSum i L) (L-23)=0 ∧
        DecimalDigits.carry (columnSum h L) (L-23)=0 ∧
        columnSum i L 23≤4)
      ∧ (columnSum i L k=14 →
        9≤columnSum i L 21 ∧ columnSum i L 21≤11)
      ∧ (columnSum i L k=14 → columnSum i L 21=10 →
        columnSum i L 22=4 ∧
          (columnSum i L 23=9 ∨ columnSum i L 23=10)) := by
  have old := Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenNextBound.original_sixteen_thirteen_eight_fourteen_next_bound
    tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
    segment0 frame time0 history hi7 hi8 hi9 hi12 hi13 hi16 hi17
  obtain ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,
    hfourteenBefore,heven,hfourteenTwenty,last,nextBound⟩ := old
  have sharpen : columnSum i L k=14 → columnSum i L 21=10 →
      columnSum i L 22=4 ∧
        (columnSum i L 23=9 ∨ columnSum i L 23=10) := by
    intro hi20 hi21
    have hk20 := hfourteenTwenty hi20
    subst k
    have witnesses := kept.2
    obtain ⟨j,S,q,K,ba,bb,bc,bd,be,bf,bg,bh,
      _hj,_hq,_hS,_hK,_hagej,_hageq,_hSL,_hKS,_hnextj,_hnextq,
      _hmapj,_hmapq,_hgrowj,_hgrowq,_incoming,_extension,ports,
      r,R,x,y,z,v0,w,n,_hr,_hR,_hager,_hRK,_hnextr,_hmapr,_hgrowr,
      _head,_hguard,_ninth,_following,_hnext,_nextIncoming,_tenth,eleven⟩ := witnesses
    have base := ports.previous_remaining.previous.previous.1
    have twelve := refine_fifteen_e_three_twelve_seven_twelfth R K S L N M V v
      (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
      (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
      (columnSum a N) (columnSum p M) (columnSum c V)
      ba bb bc bd be bf bg bh x y z v0 w n (eleven hi7 hi8 hi9)
    have h21L : 21<L := hkL
    have hL22 : L≠22 := by
      intro hL
      have reflected := base.admissible_I.2.2.2.1 8 (by omega)
      have hindex : L-1-8=13 := by omega
      rw [hindex,hi8,hi13] at reflected
      omega
    have hL23 : L≠23 := by
      intro hL
      have reflected := base.admissible_I.2.2.2.1 9 (by omega)
      have hindex : L-1-9=13 := by omega
      rw [hindex,hi9,hi13] at reflected
      omega
    have h23L : 23<L := by omega
    have hI11 : columnSum i L 11=9 :=
      (eleven hi7 hi8 hi9).incoming_eleventh.2.1
    have hL24 : L≠24 := by
      intro hL
      have reflected := base.admissible_I.2.2.2.1 11 (by omega)
      have hindex : L-1-11=12 := by omega
      rw [hindex,hI11,hi12] at reflected
      omega
    have h24L : 24<L := by omega
    obtain ⟨he20,he21,split⟩ := post_fourteen_ten_ports L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V)
      base h23L hi20 hi21 hil hhl hgl hfl hhr hgr hfr her
    have interval : ∀ m, 16≤m → m<22 → columnSum e L m=9 := by
      intro m hm hm22
      by_cases h16 : m=16
      · simpa only [h16] using he16
      by_cases h17 : m=17
      · simpa only [h17] using he17
      by_cases h18 : m=18
      · simpa only [h18] using he18
      by_cases h20 : m=20
      · simpa only [h20] using he20
      by_cases h21 : m=21
      · simpa only [h21] using he21
      exact (run m (by omega) (by omega)).2.2.2.2.1
    rcases split with four|contact|small
    · obtain ⟨hi22,hiBack⟩ := four
      have bound := same_incoming_fourteen_ten_four R K S L N M V v
        (columnSum r R) (columnSum q K) (columnSum j S) (columnSum i L)
        (columnSum h L) (columnSum g L) (columnSum f L) (columnSum e L)
        (columnSum a N) (columnSum p M) (columnSum c V)
        ba bb bc bd be bf bg bh x y z v0 w n twelve h24L
        hi12 hi13 hi16 hi17 (run 19 (by decide) (by decide)).1 hi20 hi21 hi22
      have reverse := (eThreeSevenFolded% reverse_frame) (columnSum i L) L 23
        base.admissible_I h23L
      simp only [Nat.reduceAdd] at reverse
      rw [hiBack] at reverse
      have bit := (eThreeSevenFolded% port_bit) (columnSum i L) L 24
        base.admissible_I
      have lower : 9≤columnSum i L 23 := by
        unfold SevenColumn.carry at reverse
        omega
      exact ⟨hi22,by omega⟩
    · obtain ⟨hf22,he22,hfCarry,hfBack,heBack⟩ := contact
      exact False.elim
        ((postRunContact% original_twenty_two_contact_impossible)
          tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
          segment0 frame time0 kept hi7 hi8 hi9 hi12 hi13 h23L
          interval hf22 he22 hfCarry hfBack heBack)
    · obtain ⟨hh22,he22,hhBack,hgBack,hfBack,heBack⟩ := small
      have hHforward : DecimalDigits.carry (columnSum h L) 23=1 := by
        change SevenColumn.carry (columnSum h L 22)
          (DecimalDigits.carry (columnSum h L) 22)=1
        rw [hh22]
        have bit := DecimalDigits.carry_bounded (columnSum h L) L
          base.admissible_H.2.2.1 22 (by omega)
        unfold SevenColumn.carry
        omega
      have hGpositive : 1≤columnSum g L 23 :=
        (fourteenTenG12% nongrowing_reverse_zero_positive)
          (columnSum h L) (columnSum g L) L 23 base.admissible_H
          h23L base.mode_H base.map_HG hhBack (by omega)
      have hFpositive : 1≤columnSum f L 23 :=
        (fourteenTenG12% nongrowing_reverse_zero_positive)
          (columnSum g L) (columnSum f L) L 23 base.admissible_G
          h23L base.mode_G base.map_GF hgBack (by omega)
      have hEpositive : 1≤columnSum e L 23 :=
        (fourteenTenG12% nongrowing_reverse_zero_positive)
          (columnSum f L) (columnSum e L) L 23 base.admissible_F
          h23L base.mode_F base.map_FE hfBack (by omega)
      exact False.elim (original_twenty_two_positive_contact_impossible
        tau W F t tI L N M V K0 W0 v gFinal final i h g f e a p c s
        segment0 frame time0 kept hi7 hi8 hi9 hi12 hi13 h23L
        interval he22 heBack hEpositive)
  exact ⟨bounded,kept,he16,he17,he18,k,hk19,hk22,hkL,hvalues,
    hil,hhl,hgl,hfl,hir,hhr,hgr,hfr,her,run,
    hfourteenBefore,heven,hfourteenTwenty,last,nextBound,sharpen⟩

#print original_sixteen_thirteen_eight_fourteen_ten
#print axioms original_sixteen_thirteen_eight_fourteen_ten

end Actual196FirstGrowingFifteenEThreeSixteenThirteenEightFourteenTenRestriction
