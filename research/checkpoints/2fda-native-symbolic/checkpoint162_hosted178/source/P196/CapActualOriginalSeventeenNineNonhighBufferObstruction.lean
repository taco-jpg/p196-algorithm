import Lean
import P196.CapActualFirstHitNineRunTwentyTwoEightThreeExclusion
import P196.CapActualOriginalSeventeenNineFutureStages
import P196.CapActualOriginalSeventeenNineSeed

/-!
Connected original-time obstruction for the SAME C22=17/C23=9 boundary
with C24 at most nine. The four complete right-edge alternatives retain
all physical carry ports, including the genuine source-nine alternative.
The accepted final original-time argument is reused without modification.
The original first-hit segment is used only at its actual incoming source.
-/
namespace CapActualOriginalSeventeenNineNonhighBufferObstruction
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open OverflowCarryNormalization CarryHistory
open SevenColumnProjection SevenColumnKernel.PalindromeBridge
open Actual196OneGrowthFirstHitNine Actual196OneGrowthFirstHitWord
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196C2BOneGrowingHighReturnOriginalSuccessor
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity
open CapActualFirstHitFirstFamilyZeroSixthLink
open CapActualFirstHitNineRunLengthBound CapActualFirstHitNineRunWidthBudget

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

open Actual196C2BOneJZeroPositiveBoundaryCoupling Actual196C2BOneSameCOriginalSuccessor
open CapActualFirstHitNineRunTopExitObstruction

open CapActualFirstHitNineRunFortyExitObstruction

open CapActualFirstHitNineRunThirtyEightExitObstruction

open CapActualFirstHitNineRunThirtyFourExitObstruction

open CapActualFirstHitNineRunTwentySixExitObstruction
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open CapActualFirstHitNineRunTwentyFourContactObstruction


open CapActualFirstHitNineRunTwentyFourExitObstruction
open Actual196OneGrowthFirstHitPreimage

open CapActualFirstHitNineRunTwentyTwoContactMode

open CapActualFirstHitNineRunTwentyTwoContactObstruction


open CapActualFirstHitNineRunTwentyTwoG12Exclusion

open CapActualFirstHitNineRunTwentyTwoEightContactRestriction
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196FirstGrowingFifteenEThreeSevenCoupling

open CapActualFirstHitNineRunTwentyTwoEightNextRestriction

open CapActualFirstHitNineRunTwentyTwoEightFourteenExclusion

open CapActualFirstHitNineRunTwentyTwoEightWeightPruning

open CapActualFirstHitNineRunTwentyTwoEightZeroExclusion

open CapActualFirstHitNineRunTwentyTwoEightThreeExclusion

macro "eightThreePrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyTwoEightThreeExclusion
    (`CapActualFirstHitNineRunTwentyTwoEightThreeExclusion ++ n.getId)))

private theorem small_pair_three_step_edge
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 24<L) (hhead : q 0=1)
    (hblock : ∀ j, 18≤j → j≤21 → q j=18)
    (hcase : (q 22=12 ∧ 6≤q 23 ∧ q 23≤7) ∨
      (q 22=13 ∧ q 23=8)) :
    (iterPairs q L 3).1=L ∧ (iterPairs q L 3).2 21=16 ∧
    ((5≤(iterPairs q L 3).2 22 ∧ (iterPairs q L 3).2 22≤6) ∨
      (iterPairs q L 3).2 22=14) := by
  exact CapActualOriginalSeventeenNineEdgeStages.small_pair_three_step_edge
    q L ha hL hhead hblock hcase

private theorem sixteen_twelve_three_step_edge
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 24<L) (hhead : q 0=1)
    (hblock : ∀ j, 17≤j → j≤20 → q j=18)
    (h21 : q 21=16) (h22lo : 12≤q 22) (h22hi : q 22≤13) :
    (iterPairs q L 3).1=L ∧ (iterPairs q L 3).2 20=18 := by
  exact CapActualOriginalSeventeenNineEdgeStages.sixteen_twelve_three_step_edge
    q L ha hL hhead hblock h21 h22lo h22hi

private theorem twelve_step_nine_nonhigh_buffer
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 26<L)
    (h0 : q 0=10) (h1 : q 1=4) (h2 : q 2=14) (h3 : q 3=16)
    (h4 : q 4=11) (h12 : q 12=13) (h13 : q 13=15)
    (hblock : ∀ j, 14≤j → j≤21 → q j=18)
    (hcase : (q 22=14 ∧ 6≤q 23 ∧ q 23≤7) ∨
      (q 22=12 ∧ 12≤q 23 ∧ q 23≤13) ∨
      (q 22=13 ∧ q 23=4) ∨ (q 22=16 ∧ 10≤q 23 ∧ q 23≤11)) :
    (iterPairs q L 12).1=L+3 ∧
    17≤(iterPairs q L 12).2 18 ∧
    (iterPairs q L 12).2 19=18 ∧
    11≤(iterPairs q L 12).2 20 := by
  exact CapActualOriginalSeventeenNineFutureStages.twelve_step_nine_nonhigh_buffer
    q L ha hL h0 h1 h2 h3 h4 h12 h13 hblock hcase

private theorem seventeen_nine_nonhigh_same_successor
    (V W : Nat) (C B D R S : Nat → Nat)
    (frame : OriginalJZeroSuccessorFrame V W C B D R S)
    (hV : 25<V) (h10 : C 10=0) (h11 : C 11=10)
    (hblock : ∀ i, 12≤i → i<22 → C i=18)
    (h22 : C 22=17) (h23 : C 23=9) (h24 : C 24≤9) :
    S 0=10 ∧ S 4=11 ∧ S 12=13 ∧ S 13=15 ∧
    (∀ i, 14≤i → i≤21 → S i=18) ∧
    ((S 22=14 ∧ 6≤S 23 ∧ S 23≤7) ∨
      (S 22=12 ∧ 12≤S 23 ∧ S 23≤13) ∨
      (S 22=13 ∧ S 23=4) ∨ (S 22=16 ∧ 10≤S 23 ∧ S 23≤11)) := by
  exact CapActualOriginalSeventeenNineSeed.seventeen_nine_nonhigh_same_successor
    V W C B D R S frame hV h10 h11 hblock h22 h23 h24

theorem original_seventeen_nine_nonhigh_buffer_impossible
    (tau W F t V W0 : Nat) (g final c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (same : SameCOriginalSuccessorFrame t V W0 c s)
    (htime : t+21=tau) (hV : 25<V)
    (h10 : columnSum c V 10=0) (h11 : columnSum c V 11=10)
    (hblock : ∀ j, 12≤j → j<22 → columnSum c V j=18)
    (h22 : columnSum c V 22=17)
    (h23 : columnSum c V 23=9) (h24 : columnSum c V 24≤9) : False := by
  obtain ⟨hs,terminal,b,d,r,_hterminal,_hb,_hd,_hr,hrep,frame⟩ := same
  have hterminal10 : columnSum terminal V 10=0 :=
    (hrep 10 (by omega)).trans h10
  have hterminal11 : columnSum terminal V 11=10 :=
    (hrep 11 (by omega)).trans h11
  have hterminalBlock : ∀ j, 12≤j → j<22 → columnSum terminal V j=18 := by
    intro j hj hitop
    rw [hrep j (by omega)]
    exact hblock j hj hitop
  have hterminal22 : columnSum terminal V 22=17 :=
    (hrep 22 (by omega)).trans h22
  have hterminal23 : columnSum terminal V 23=9 :=
    (hrep 23 (by omega)).trans h23
  have hterminal24 : columnSum terminal V 24≤9 := by
    rw [hrep 24 (by omega)]
    exact h24
  obtain ⟨hS0,hS4,hS12,hS13,hSblock,hScases⟩ :=
    seventeen_nine_nonhigh_same_successor V W0
      (columnSum terminal V) (columnSum b V) (columnSum d V)
      (columnSum r V) (columnSum s W0) frame hV
      hterminal10 hterminal11 hterminalBlock hterminal22 hterminal23 hterminal24
  obtain ⟨hS1,hS2,hS3⟩ := (thirtyFourPrior% same_successor_front) V W0
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W0) frame
  have edge := twelve_step_nine_nonhigh_buffer
    (columnSum s W0) W0 frame.admissible_S
    (by have hw := frame.width_RS; omega)
    hS0 hS1 hS2 hS3 hS4 hS12 hS13 hSblock hScases
  have hscan : Canonical (value s W0) s W0 :=
    ⟨hs.1,hs.2.1,hs.2.2.1,rfl⟩
  obtain ⟨out,hout,houtmap⟩ := iterPairs_representation
    (value s W0) s (columnSum s W0) W0 12 hscan (fun _ _ => rfl)
  rw [edge.1] at hout houtmap
  have hactual : Canonical (orbit 196 (t+19)) out (W0+3) := by
    have h := hout
    rw [hs.2.2.2,← LychrelCertificates.orbit_add] at h
    simpa only [Nat.add_assoc,Nat.reduceAdd] using h
  have ha := canonical_admissible _ _ _ hactual
  have h18 : 17≤columnSum out (W0+3) 18 := by
    rw [houtmap 18 (by have hw := frame.width_RS; omega)]
    exact edge.2.1
  have h19 : columnSum out (W0+3) 19=18 := by
    rw [houtmap 19 (by have hw := frame.width_RS; omega)]
    exact edge.2.2.1
  have h20 : 11≤columnSum out (W0+3) 20 := by
    rw [houtmap 20 (by have hw := frame.width_RS; omega)]
    exact edge.2.2.2
  have incoming := segment0.incoming
  have htime' : tau-1=(t+19)+1 := by omega
  rw [htime',LychrelCertificates.orbit_add,← hactual.2.2.2] at incoming
  have hocan : Canonical (value out (W0+3)) out (W0+3) :=
    ⟨hactual.1,hactual.2.1,hactual.2.2.1,rfl⟩
  obtain ⟨out1,hout1,hfuture⟩ := iterPairs_representation
    (value out (W0+3)) out (columnSum out (W0+3)) (W0+3) 1
    hocan (fun _ _ => rfl)
  obtain ⟨hwidth,hdigits⟩ := canonical_unique hout1 incoming
  have hfutureW := hfuture
  have hdigitsW := hdigits
  rw [hwidth] at hfutureW hdigitsW
  have hw : nextWidth (columnSum out (W0+3)) (W0+3)=W := by
    simpa only [iterPairs] using hwidth
  have hOW : W0+3≤W := by
    rw [← hw]
    unfold nextWidth
    split <;> omega
  have hlarge : 20<W0+3 := by
    have hw0 := frame.width_RS
    omega
  have hcolumns : ∀ j, j<W →
      nextColumns (columnSum out (W0+3)) (W0+3) j=columnSum g W j := by
    intro j hj
    change (iterPairs (columnSum out (W0+3)) (W0+3) 1).2 j=columnSum g W j
    rw [← hfutureW j hj]
    simp only [columnSum,reflected]
    rw [hdigitsW j hj,hdigitsW (W-1-j) (by omega)]
  have hga := canonical_admissible _ _ _ segment0.incoming
  have hlow := (first_hit_k1_entry_restrictions tau W F g final segment0).low_output
  by_cases hmode : carry (columnSum out (W0+3)) (W0+3)=0
  · have high : ∀ j, j=18 ∨ j=19 → 14≤columnSum g W j := by
      intro j hj
      have hjK : j<W0+3 := by rcases hj with rfl | rfl <;> omega
      have hq : 17≤columnSum out (W0+3) j := by
        rcases hj with rfl | rfl
        · exact h18
        · rw [h19]
          decide
      have hb := ha.2.2.1 j hjK
      have hl := carry_bounded (columnSum out (W0+3)) (W0+3) ha.2.2.1 j (by omega)
      have hr := carry_bounded (columnSum out (W0+3)) (W0+3) ha.2.2.1
        (W0+3-1-j) (by omega)
      have he := folded_emission_no_overflow (columnSum out (W0+3)) (W0+3) j hjK
        ha.2.2.2.1 hmode
      change nextColumns (columnSum out (W0+3)) (W0+3) j=
        (columnSum out (W0+3) j+carry (columnSum out (W0+3)) j)%10+
        (columnSum out (W0+3) j+carry (columnSum out (W0+3)) (W0+3-1-j))%10 at he
      rw [hcolumns j (by omega)] at he
      omega
    have hg18 := high 18 (Or.inl rfl)
    have hg19 := high 19 (Or.inr rfl)
    have hb18 := hga.2.2.1 18 (by omega)
    have hb19 := hga.2.2.1 19 (by omega)
    have weight := growing_low_ordinary_weight_bound (columnSum g W) W 18
      hga hlow (by omega) (by omega) (by change columnSum g W 19≠9; omega)
    simp only [Nat.reduceAdd] at weight
    unfold digitWeight at weight
    omega
  have hmode1 : carry (columnSum out (W0+3)) (W0+3)=1 := by
    have hb := carry_bounded (columnSum out (W0+3)) (W0+3) ha.2.2.1 (W0+3) (by omega)
    omega
  have hg19 : 17≤columnSum g W 19 := by
    have he := ordinary_adjacent_emission (columnSum out (W0+3)) (W0+3) 18
      ha hmode1 (by omega) (by omega)
      (by simpa only [Nat.reduceAdd,h19] using (show (18:Nat)≠9 by decide))
    have hb := ha.2.2.1 18 (by omega)
    simp only [Nat.reduceAdd] at he
    rw [hcolumns 19 (by omega),h19] at he
    simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv] at he
    omega
  have hg20 : 11≤columnSum g W 20 := by
    have he := ordinary_adjacent_emission (columnSum out (W0+3)) (W0+3) 19
      ha hmode1 (by omega) (by rw [h19]; decide)
      (by change columnSum out (W0+3) 20≠9; omega)
    have hb := ha.2.2.1 20 (by omega)
    simp only [Nat.reduceAdd] at he
    rw [hcolumns 20 (by omega),h19] at he
    simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv] at he
    omega
  have hb19 := hga.2.2.1 19 (by omega)
  have hb20 := hga.2.2.1 20 (by omega)
  have weight := growing_low_ordinary_weight_bound (columnSum g W) W 19
    hga hlow (by omega) (by omega) (by change columnSum g W 20≠9; omega)
  simp only [Nat.reduceAdd] at weight
  unfold digitWeight at weight
  omega

end CapActualOriginalSeventeenNineNonhighBufferObstruction

#print axioms CapActualOriginalSeventeenNineNonhighBufferObstruction.original_seventeen_nine_nonhigh_buffer_impossible
