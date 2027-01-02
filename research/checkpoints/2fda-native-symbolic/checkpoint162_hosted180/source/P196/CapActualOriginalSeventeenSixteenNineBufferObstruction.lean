import Lean
import P196.CapActualOriginalSeventeenSixteenHighBufferObstruction

/-! SAME original C22=17, C23=16, C24=9 obstruction.
Both source-nine boundary branches and the complete original-time identification are retained.
This source has not been executed or admitted. -/
namespace CapActualOriginalSeventeenSixteenNineBufferObstruction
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

macro "twentyTwoRightPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualFirstHitNineRunTwentyTwoContactObstruction
    (`CapActualFirstHitNineRunTwentyTwoContactObstruction ++ n.getId)))

macro "sixteenHighPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualOriginalSeventeenSixteenHighBufferObstruction
    (`CapActualOriginalSeventeenSixteenHighBufferObstruction ++ n.getId)))

private theorem seventeen_high_three_step_edge
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 24<L) (hhead : q 0=1)
    (hblock : ∀ j, 18≤j → j≤21 → q j=18)
    (h22 : q 22=17) (h23 : 17≤q 23) :
    (iterPairs q L 3).1=L ∧ (iterPairs q L 3).2 21=18 ∧
    (iterPairs q L 3).2 22=10 := by
  have hmode0 : carry q L=0 := outer_small_no_overflow q L ha (by omega)
  have hw0 : nextWidth q L=L := by simp only [nextWidth,hmode0,if_pos]
  let q1 := nextColumns q L
  have ha1 : Admissible L q1 := by
    have h := admissible_next q L ha
    rw [hw0] at h
    exact h
  have hhead1 : q1 0≤3 :=
    (fortyExitPrior% nongrowing_small_head) q L 1 ha hmode0 (by omega) (by decide)
  have hmode1 : carry q1 L=0 := outer_small_no_overflow q1 L ha1 (by omega)
  have hw1 : nextWidth q1 L=L := by simp only [nextWidth,hmode1,if_pos]
  let q2 := nextColumns q1 L
  have ha2 : Admissible L q2 := by
    have h := admissible_next q1 L ha1
    rw [hw1] at h
    exact h
  have hhead2 : q2 0≤7 :=
    (fortyExitPrior% nongrowing_small_head) q1 L 3 ha1 hmode1 hhead1 (by decide)
  have hmode2 : carry q2 L=0 := outer_small_no_overflow q2 L ha2 (by omega)
  have hw2 : nextWidth q2 L=L := by simp only [nextWidth,hmode2,if_pos]
  let q3 := nextColumns q2 L
  have hq1block : ∀ j, 19≤j → j≤21 → q1 j=18 := by
    intro j hj hitop
    apply (fortyExitPrior% nongrowing_eighteen_cell) q L j ha hmode0
      (by omega) (by omega)
    · rw [hblock (j-1) (by omega) (by omega)]
      decide
    · exact hblock j (by omega) hitop
    · by_cases hj21 : j=21
      · subst j
        simpa only [Nat.reduceAdd,h22] using (show (10:Nat)≤17 by decide)
      · rw [hblock (j+1) (by omega) (by omega)]
        decide
  have hq122 : q1 22=16 := by
    have hl := (fortyExitPrior% high_forward_carry) q L 21 ha
      (by omega) (by rw [hblock 21 (by decide) (by decide)]; decide)
    have hr := (thirtyFourPrior% reverse_high_cell) q L 23 ha
      (by omega) (by omega)
    have he := folded_emission_no_overflow q L 22 (by omega)
      ha.2.2.2.1 hmode0
    change q1 22=(q 22+carry q 22)%10+
      (q 22+carry q (L-1-22))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [h22,hl,show L-1-22=L-23 by omega,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hq123 : 15≤q1 23 := by
    have hb := ha.2.2.1 23 (by omega)
    have hl := (fortyExitPrior% high_forward_carry) q L 22 ha
      (by omega) (by rw [h22]; decide)
    have hr := carry_bounded q L ha.2.2.1 (L-1-23) (by omega)
    have he := folded_emission_no_overflow q L 23 (by omega)
      ha.2.2.2.1 hmode0
    change q1 23=(q 23+carry q 23)%10+
      (q 23+carry q (L-1-23))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hl] at he
    have hd0 : (q 23+1)/10=1 := by omega
    have hd1 : (q 23+carry q (L-1-23))/10=1 := by omega
    omega
  have hq221 : q2 21=18 := by
    apply (fortyExitPrior% nongrowing_eighteen_cell) q1 L 21 ha1 hmode1
      (by decide) (by omega)
    · simpa only [Nat.reduceSub,hq1block 20 (by decide) (by decide)]
        using (show (10:Nat)≤18 by decide)
    · exact hq1block 21 (by decide) (by decide)
    · simpa only [Nat.reduceAdd,hq122] using (show (10:Nat)≤16 by decide)
  have hq222 : q2 22=14 := by
    have hl := (fortyExitPrior% high_forward_carry) q1 L 21 ha1
      (by omega) (by rw [hq1block 21 (by decide) (by decide)]; decide)
    have hr := (thirtyFourPrior% reverse_high_cell) q1 L 23 ha1
      (by omega) (by omega)
    have he := folded_emission_no_overflow q1 L 22 (by omega)
      ha1.2.2.2.1 hmode1
    change q2 22=(q1 22+carry q1 22)%10+
      (q1 22+carry q1 (L-1-22))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq122,hl,show L-1-22=L-23 by omega,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hq223 : 11≤q2 23 := by
    have hb := ha1.2.2.1 23 (by omega)
    have hl := (fortyExitPrior% high_forward_carry) q1 L 22 ha1
      (by omega) (by rw [hq122]; decide)
    have hr := carry_bounded q1 L ha1.2.2.1 (L-1-23) (by omega)
    have he := folded_emission_no_overflow q1 L 23 (by omega)
      ha1.2.2.2.1 hmode1
    change q2 23=(q1 23+carry q1 23)%10+
      (q1 23+carry q1 (L-1-23))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hl] at he
    have hd0 : (q1 23+1)/10=1 := by omega
    have hd1 : (q1 23+carry q1 (L-1-23))/10=1 := by omega
    omega
  have hq322 : q3 22=10 := by
    have hl := (fortyExitPrior% high_forward_carry) q2 L 21 ha2
      (by omega) (by rw [hq221]; decide)
    have hr := (thirtyFourPrior% reverse_high_cell) q2 L 23 ha2
      (by omega) (by omega)
    have he := folded_emission_no_overflow q2 L 22 (by omega)
      ha2.2.2.2.1 hmode2
    change q3 22=(q2 22+carry q2 22)%10+
      (q2 22+carry q2 (L-1-22))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq222,hl,show L-1-22=L-23 by omega,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hi1 : iterPairs q L 1=(L,q1) := by
    change (nextWidth q L,nextColumns q L)=(L,q1)
    rw [hw0]
  have hi2 : iterPairs q L 2=(L,q2) := by
    change (nextWidth (iterPairs q L 1).2 (iterPairs q L 1).1,
      nextColumns (iterPairs q L 1).2 (iterPairs q L 1).1)=(L,q2)
    rw [hi1]
    change (nextWidth q1 L,q2)=(L,q2)
    rw [hw1]
  have hi3 : iterPairs q L 3=(L,q3) := by
    change (nextWidth (iterPairs q L 2).2 (iterPairs q L 2).1,
      nextColumns (iterPairs q L 2).2 (iterPairs q L 2).1)=(L,q3)
    rw [hi2]
    change (nextWidth q2 L,q3)=(L,q3)
    rw [hw2]
  have hleft := (twentyTwoRightPrior% three_nongrowing_right_edge) q L 21 ha
    (by decide) (by omega) hhead
    (by simpa only [Nat.reduceSub,hblock 19 (by decide) (by decide)]
      using (show (10:Nat)≤18 by decide))
    (by simpa only [Nat.reduceSub] using hblock 20 (by decide) (by decide))
    (hblock 21 (by decide) (by decide))
    (by simpa only [Nat.reduceAdd,h22] using (show (15:Nat)≤17 by decide))
  have h21 := hleft.2.2.1
    (by simpa only [Nat.reduceAdd,h22] using (show (17:Nat)≤17 by decide))
  rw [hi3] at h21
  rw [hi3]
  exact ⟨rfl,h21,hq322⟩

private theorem eight_high_three_step_edge
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 24<L) (hhead : q 0=1)
    (hblock : ∀ j, 18≤j → j≤21 → q j=18)
    (h22 : q 22=8) (h23 : 16≤q 23) :
    (iterPairs q L 3).1=L ∧ (iterPairs q L 3).2 21=14 ∧
    17≤(iterPairs q L 3).2 22 ∧ (iterPairs q L 3).2 22≤18 := by
  have hmode0 : carry q L=0 := outer_small_no_overflow q L ha (by omega)
  have hw0 : nextWidth q L=L := by simp only [nextWidth,hmode0,if_pos]
  let q1 := nextColumns q L
  have ha1 : Admissible L q1 := by
    have h := admissible_next q L ha
    rw [hw0] at h
    exact h
  have hhead1 : q1 0≤3 :=
    (fortyExitPrior% nongrowing_small_head) q L 1 ha hmode0 (by omega) (by decide)
  have hmode1 : carry q1 L=0 := outer_small_no_overflow q1 L ha1 (by omega)
  have hw1 : nextWidth q1 L=L := by simp only [nextWidth,hmode1,if_pos]
  let q2 := nextColumns q1 L
  have ha2 : Admissible L q2 := by
    have h := admissible_next q1 L ha1
    rw [hw1] at h
    exact h
  have hhead2 : q2 0≤7 :=
    (fortyExitPrior% nongrowing_small_head) q1 L 3 ha1 hmode1 hhead1 (by decide)
  have hmode2 : carry q2 L=0 := outer_small_no_overflow q2 L ha2 (by omega)
  have hw2 : nextWidth q2 L=L := by simp only [nextWidth,hmode2,if_pos]
  let q3 := nextColumns q2 L
  have hq1block : ∀ j, 19≤j → j≤20 → q1 j=18 := by
    intro j hj hitop
    apply (fortyExitPrior% nongrowing_eighteen_cell) q L j ha hmode0
      (by omega) (by omega)
    · rw [hblock (j-1) (by omega) (by omega)]
      decide
    · exact hblock j (by omega) (by omega)
    · rw [hblock (j+1) (by omega) (by omega)]
      decide
  have hl22 : carry q 22=1 := by
    have h := (fortyExitPrior% high_forward_carry) q L 21 ha
      (by omega) (by rw [hblock 21 (by decide) (by decide)]; decide)
    simpa only [Nat.reduceAdd] using h
  have hl23 : carry q 23=0 := by
    change (q 22+carry q 22)/10=0
    rw [h22,hl22]
  have hr23 : carry q (L-23)=1 :=
    (thirtyFourPrior% reverse_high_cell) q L 23 ha (by omega) (by omega)
  have hr22 : carry q (L-22)=0 := by
    have ht := (folded_carry_transition q L 22 (by omega) ha.2.2.2.1).2
    rw [h22,show L-1-22=L-23 by omega,hr23] at ht
    omega
  have hq121 : q1 21=17 := by
    have hl := (fortyExitPrior% high_forward_carry) q L 20 ha
      (by omega) (by rw [hblock 20 (by decide) (by decide)]; decide)
    have he := folded_emission_no_overflow q L 21 (by omega)
      ha.2.2.2.1 hmode0
    change q1 21=(q 21+carry q 21)%10+
      (q 21+carry q (L-1-21))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hblock 21 (by decide) (by decide),hl,
      show L-1-21=L-22 by omega,hr22] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hq122 : q1 22=18 := by
    have he := folded_emission_no_overflow q L 22 (by omega)
      ha.2.2.2.1 hmode0
    change q1 22=(q 22+carry q 22)%10+
      (q 22+carry q (L-1-22))%10 at he
    rw [h22,hl22,show L-1-22=L-23 by omega,hr23] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hq123 : 12≤q1 23 := by
    have hb := ha.2.2.1 23 (by omega)
    have hr := carry_bounded q L ha.2.2.1 (L-1-23) (by omega)
    have he := folded_emission_no_overflow q L 23 (by omega)
      ha.2.2.2.1 hmode0
    change q1 23=(q 23+carry q 23)%10+
      (q 23+carry q (L-1-23))%10 at he
    rw [hl23] at he
    have hd0 : (q 23+0)/10=1 := by omega
    have hd1 : (q 23+carry q (L-1-23))/10=1 := by omega
    omega
  have hq220 : q2 20=18 := by
    apply (fortyExitPrior% nongrowing_eighteen_cell) q1 L 20 ha1 hmode1
      (by decide) (by omega)
    · simpa only [Nat.reduceSub,hq1block 19 (by decide) (by decide)]
        using (show (10:Nat)≤18 by decide)
    · exact hq1block 20 (by decide) (by decide)
    · simpa only [Nat.reduceAdd,hq121] using (show (10:Nat)≤17 by decide)
  have hq221 : q2 21=16 := by
    have hl := (fortyExitPrior% high_forward_carry) q1 L 20 ha1
      (by omega) (by rw [hq1block 20 (by decide) (by decide)]; decide)
    have hr := (thirtyFourPrior% reverse_high_cell) q1 L 22 ha1
      (by omega) (by rw [hq122]; decide)
    have he := folded_emission_no_overflow q1 L 21 (by omega)
      ha1.2.2.2.1 hmode1
    change q2 21=(q1 21+carry q1 21)%10+
      (q1 21+carry q1 (L-1-21))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq121,hl,show L-1-21=L-22 by omega,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hq222 : q2 22=18 := by
    apply (fortyExitPrior% nongrowing_eighteen_cell) q1 L 22 ha1 hmode1
      (by decide) (by omega)
    · simpa only [Nat.reduceSub,hq121] using (show (10:Nat)≤17 by decide)
    · exact hq122
    · simpa only [Nat.reduceAdd] using (show (10:Nat)≤q1 23 by omega)
  have hq321 : q3 21=14 := by
    have hl := (fortyExitPrior% high_forward_carry) q2 L 20 ha2
      (by omega) (by rw [hq220]; decide)
    have hr := (thirtyFourPrior% reverse_high_cell) q2 L 22 ha2
      (by omega) (by rw [hq222]; decide)
    have he := folded_emission_no_overflow q2 L 21 (by omega)
      ha2.2.2.2.1 hmode2
    change q3 21=(q2 21+carry q2 21)%10+
      (q2 21+carry q2 (L-1-21))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq221,hl,show L-1-21=L-22 by omega,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hq322 : 17≤q3 22 ∧ q3 22≤18 := by
    have hl := (fortyExitPrior% high_forward_carry) q2 L 21 ha2
      (by omega) (by rw [hq221]; decide)
    have hr := carry_bounded q2 L ha2.2.2.1 (L-1-22) (by omega)
    have he := folded_emission_no_overflow q2 L 22 (by omega)
      ha2.2.2.2.1 hmode2
    change q3 22=(q2 22+carry q2 22)%10+
      (q2 22+carry q2 (L-1-22))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq222,hl] at he
    have hd : (18+carry q2 (L-1-22))/10=1 := by omega
    simp only [Nat.reduceAdd,Nat.reduceMod] at he
    constructor <;> omega
  have hi1 : iterPairs q L 1=(L,q1) := by
    change (nextWidth q L,nextColumns q L)=(L,q1)
    rw [hw0]
  have hi2 : iterPairs q L 2=(L,q2) := by
    change (nextWidth (iterPairs q L 1).2 (iterPairs q L 1).1,
      nextColumns (iterPairs q L 1).2 (iterPairs q L 1).1)=(L,q2)
    rw [hi1]
    change (nextWidth q1 L,q2)=(L,q2)
    rw [hw1]
  have hi3 : iterPairs q L 3=(L,q3) := by
    change (nextWidth (iterPairs q L 2).2 (iterPairs q L 2).1,
      nextColumns (iterPairs q L 2).2 (iterPairs q L 2).1)=(L,q3)
    rw [hi2]
    change (nextWidth q2 L,q3)=(L,q3)
    rw [hw2]
  rw [hi3]
  exact ⟨rfl,hq321,hq322.1,hq322.2⟩

private theorem fourteen_high_three_step_edge
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 24<L) (hhead : q 0=1)
    (hblock : ∀ j, 17≤j → j≤20 → q j=18)
    (h21 : q 21=14) (h22lo : 13≤q 22) (h22hi : q 22≤14) :
    (iterPairs q L 3).1=L ∧ (iterPairs q L 3).2 20=17 ∧
    3≤(iterPairs q L 3).2 21 ∧ (iterPairs q L 3).2 21≤5 := by
  have hmode0 : carry q L=0 := outer_small_no_overflow q L ha (by omega)
  have hw0 : nextWidth q L=L := by simp only [nextWidth,hmode0,if_pos]
  let q1 := nextColumns q L
  have ha1 : Admissible L q1 := by
    have h := admissible_next q L ha
    rw [hw0] at h
    exact h
  have hhead1 : q1 0≤3 :=
    (fortyExitPrior% nongrowing_small_head) q L 1 ha hmode0 (by omega) (by decide)
  have hmode1 : carry q1 L=0 := outer_small_no_overflow q1 L ha1 (by omega)
  have hw1 : nextWidth q1 L=L := by simp only [nextWidth,hmode1,if_pos]
  let q2 := nextColumns q1 L
  have ha2 : Admissible L q2 := by
    have h := admissible_next q1 L ha1
    rw [hw1] at h
    exact h
  have hhead2 : q2 0≤7 :=
    (fortyExitPrior% nongrowing_small_head) q1 L 3 ha1 hmode1 hhead1 (by decide)
  have hmode2 : carry q2 L=0 := outer_small_no_overflow q2 L ha2 (by omega)
  have hw2 : nextWidth q2 L=L := by simp only [nextWidth,hmode2,if_pos]
  let q3 := nextColumns q2 L
  have hq1block : ∀ j, 18≤j → j≤20 → q1 j=18 := by
    intro j hj hitop
    apply (fortyExitPrior% nongrowing_eighteen_cell) q L j ha hmode0
      (by omega) (by omega)
    · rw [hblock (j-1) (by omega) (by omega)]
      decide
    · exact hblock j (by omega) hitop
    · by_cases hj20 : j=20
      · subst j
        simpa only [Nat.reduceAdd,h21] using (show (10:Nat)≤14 by decide)
      · rw [hblock (j+1) (by omega) (by omega)]
        decide
  have hq121 : q1 21=10 := by
    have hl := (fortyExitPrior% high_forward_carry) q L 20 ha
      (by omega) (by rw [hblock 20 (by decide) (by decide)]; decide)
    have hr := (thirtyFourPrior% reverse_high_cell) q L 22 ha
      (by omega) (by omega)
    have he := folded_emission_no_overflow q L 21 (by omega)
      ha.2.2.2.1 hmode0
    change q1 21=(q 21+carry q 21)%10+
      (q 21+carry q (L-1-21))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [h21,hl,show L-1-21=L-22 by omega,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hq122 : 7≤q1 22 ∧ q1 22≤10 := by
    have hl := (fortyExitPrior% high_forward_carry) q L 21 ha
      (by omega) (by rw [h21]; decide)
    have hr := carry_bounded q L ha.2.2.1 (L-1-22) (by omega)
    have he := folded_emission_no_overflow q L 22 (by omega)
      ha.2.2.2.1 hmode0
    change q1 22=(q 22+carry q 22)%10+
      (q 22+carry q (L-1-22))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hl] at he
    have hd0 : (q 22+1)/10=1 := by omega
    have hd1 : (q 22+carry q (L-1-22))/10=1 := by omega
    constructor <;> omega
  have hq2block : ∀ j, 19≤j → j≤20 → q2 j=18 := by
    intro j hj hitop
    apply (fortyExitPrior% nongrowing_eighteen_cell) q1 L j ha1 hmode1
      (by omega) (by omega)
    · rw [hq1block (j-1) (by omega) (by omega)]
      decide
    · exact hq1block j (by omega) hitop
    · by_cases hj20 : j=20
      · subst j
        simpa only [Nat.reduceAdd,hq121] using (show (10:Nat)≤10 by decide)
      · rw [hq1block (j+1) (by omega) (by omega)]
        decide
  have hq221 : q2 21=1+carry q1 (L-22) := by
    have hl := (fortyExitPrior% high_forward_carry) q1 L 20 ha1
      (by omega) (by rw [hq1block 20 (by decide) (by decide)]; decide)
    have hr := carry_bounded q1 L ha1.2.2.1 (L-22) (by omega)
    have he := folded_emission_no_overflow q1 L 21 (by omega)
      ha1.2.2.2.1 hmode1
    change q2 21=(q1 21+carry q1 21)%10+
      (q1 21+carry q1 (L-1-21))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq121,hl,show L-1-21=L-22 by omega] at he
    have hd : (10+carry q1 (L-22))/10=1 := by omega
    simp only [Nat.reduceAdd,Nat.reduceMod] at he
    omega
  have hq221bound : 1≤q2 21 ∧ q2 21≤2 := by
    have hb := carry_bounded q1 L ha1.2.2.1 (L-22) (by omega)
    omega
  have hsmall : q2 21=2 → q2 22≤2 := by
    intro htwo
    have hb : carry q1 (L-22)=1 := by omega
    have hn := carry_bounded q1 L ha1.2.2.1 (L-23) (by omega)
    have ht := (folded_carry_transition q1 L 22 (by omega) ha1.2.2.2.1).2
    rw [hb,show L-1-22=L-23 by omega] at ht
    have hl := (fortyExitPrior% high_forward_carry) q1 L 21 ha1
      (by omega) (by rw [hq121]; decide)
    have he := folded_emission_no_overflow q1 L 22 (by omega)
      ha1.2.2.2.1 hmode1
    change q2 22=(q1 22+carry q1 22)%10+
      (q1 22+carry q1 (L-1-22))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hl,show L-1-22=L-23 by omega] at he
    have hd0 : (q1 22+1)/10=1 := by omega
    omega
  have hq2r21 : carry q2 (L-21)=0 := by
    have ht := (folded_carry_transition q2 L 21 (by omega) ha2.2.2.2.1).2
    have hb := carry_bounded q2 L ha2.2.2.1 (L-1-21) (by omega)
    omega
  have hq320 : q3 20=17 := by
    have hl := (fortyExitPrior% high_forward_carry) q2 L 19 ha2
      (by omega) (by rw [hq2block 19 (by decide) (by decide)]; decide)
    have he := folded_emission_no_overflow q2 L 20 (by omega)
      ha2.2.2.2.1 hmode2
    change q3 20=(q2 20+carry q2 20)%10+
      (q2 20+carry q2 (L-1-20))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq2block 20 (by decide) (by decide),hl,
      show L-1-20=L-21 by omega,hq2r21] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hq321 : 3≤q3 21 ∧ q3 21≤5 := by
    have hl := (fortyExitPrior% high_forward_carry) q2 L 20 ha2
      (by omega) (by rw [hq2block 20 (by decide) (by decide)]; decide)
    have hb := carry_bounded q2 L ha2.2.2.1 (L-22) (by omega)
    have he := folded_emission_no_overflow q2 L 21 (by omega)
      ha2.2.2.2.1 hmode2
    change q3 21=(q2 21+carry q2 21)%10+
      (q2 21+carry q2 (L-1-21))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hl,show L-1-21=L-22 by omega,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    by_cases hone : q2 21=1
    · rw [hone] at he
      constructor <;> omega
    · have htwo : q2 21=2 := by omega
      have hs := hsmall htwo
      have ht := (folded_carry_transition q2 L 22 (by omega) ha2.2.2.2.1).2
      have hn := carry_bounded q2 L ha2.2.2.1 (L-1-22) (by omega)
      have hr : carry q2 (L-22)=0 := by omega
      rw [htwo,hr] at he
      constructor <;> omega
  have hi1 : iterPairs q L 1=(L,q1) := by
    change (nextWidth q L,nextColumns q L)=(L,q1)
    rw [hw0]
  have hi2 : iterPairs q L 2=(L,q2) := by
    change (nextWidth (iterPairs q L 1).2 (iterPairs q L 1).1,
      nextColumns (iterPairs q L 1).2 (iterPairs q L 1).1)=(L,q2)
    rw [hi1]
    change (nextWidth q1 L,q2)=(L,q2)
    rw [hw1]
  have hi3 : iterPairs q L 3=(L,q3) := by
    change (nextWidth (iterPairs q L 2).2 (iterPairs q L 2).1,
      nextColumns (iterPairs q L 2).2 (iterPairs q L 2).1)=(L,q3)
    rw [hi2]
    change (nextWidth q2 L,q3)=(L,q3)
    rw [hw2]
  rw [hi3]
  exact ⟨rfl,hq320,hq321.1,hq321.2⟩

private theorem eighteen_ten_three_step_edge
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 24<L) (hhead : q 0=1)
    (hblock : ∀ j, 17≤j → j≤21 → q j=18)
    (h22 : q 22=10) :
    (iterPairs q L 3).1=L ∧ (iterPairs q L 3).2 20=18 ∧
    (iterPairs q L 3).2 21=15 := by
  have hmode0 : carry q L=0 := outer_small_no_overflow q L ha (by omega)
  have hw0 : nextWidth q L=L := by simp only [nextWidth,hmode0,if_pos]
  let q1 := nextColumns q L
  have ha1 : Admissible L q1 := by
    have h := admissible_next q L ha
    rw [hw0] at h
    exact h
  have hhead1 : q1 0≤3 :=
    (fortyExitPrior% nongrowing_small_head) q L 1 ha hmode0 (by omega) (by decide)
  have hmode1 : carry q1 L=0 := outer_small_no_overflow q1 L ha1 (by omega)
  have hw1 : nextWidth q1 L=L := by simp only [nextWidth,hmode1,if_pos]
  let q2 := nextColumns q1 L
  have ha2 : Admissible L q2 := by
    have h := admissible_next q1 L ha1
    rw [hw1] at h
    exact h
  have hhead2 : q2 0≤7 :=
    (fortyExitPrior% nongrowing_small_head) q1 L 3 ha1 hmode1 hhead1 (by decide)
  have hmode2 : carry q2 L=0 := outer_small_no_overflow q2 L ha2 (by omega)
  have hw2 : nextWidth q2 L=L := by simp only [nextWidth,hmode2,if_pos]
  let q3 := nextColumns q2 L
  have hq1block : ∀ j, 18≤j → j≤21 → q1 j=18 := by
    intro j hj hitop
    apply (fortyExitPrior% nongrowing_eighteen_cell) q L j ha hmode0
      (by omega) (by omega)
    · rw [hblock (j-1) (by omega) (by omega)]
      decide
    · exact hblock j (by omega) hitop
    · by_cases hj21 : j=21
      · subst j
        simpa only [Nat.reduceAdd,h22] using (show (10:Nat)≤10 by decide)
      · rw [hblock (j+1) (by omega) (by omega)]
        decide
  have hq122 : 1≤q1 22 ∧ q1 22≤2 := by
    have hl := (fortyExitPrior% high_forward_carry) q L 21 ha
      (by omega) (by rw [hblock 21 (by decide) (by decide)]; decide)
    have hr := carry_bounded q L ha.2.2.1 (L-1-22) (by omega)
    have he := folded_emission_no_overflow q L 22 (by omega)
      ha.2.2.2.1 hmode0
    change q1 22=(q 22+carry q 22)%10+
      (q 22+carry q (L-1-22))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [h22,hl] at he
    have hd : (10+carry q (L-1-22))/10=1 := by omega
    simp only [Nat.reduceAdd,Nat.reduceMod] at he
    constructor <;> omega
  have hr122 : carry q1 (L-22)=0 := by
    have ht := (folded_carry_transition q1 L 22 (by omega) ha1.2.2.2.1).2
    have hb := carry_bounded q1 L ha1.2.2.1 (L-1-22) (by omega)
    omega
  have hq2block : ∀ j, 19≤j → j≤20 → q2 j=18 := by
    intro j hj hitop
    apply (fortyExitPrior% nongrowing_eighteen_cell) q1 L j ha1 hmode1
      (by omega) (by omega)
    · rw [hq1block (j-1) (by omega) (by omega)]
      decide
    · exact hq1block j (by omega) (by omega)
    · rw [hq1block (j+1) (by omega) (by omega)]
      decide
  have hq221 : q2 21=17 := by
    have hl := (fortyExitPrior% high_forward_carry) q1 L 20 ha1
      (by omega) (by rw [hq1block 20 (by decide) (by decide)]; decide)
    have he := folded_emission_no_overflow q1 L 21 (by omega)
      ha1.2.2.2.1 hmode1
    change q2 21=(q1 21+carry q1 21)%10+
      (q1 21+carry q1 (L-1-21))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq1block 21 (by decide) (by decide),hl,
      show L-1-21=L-22 by omega,hr122] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hq222 : q2 22≤6 := by
    have hl := (fortyExitPrior% high_forward_carry) q1 L 21 ha1
      (by omega) (by rw [hq1block 21 (by decide) (by decide)]; decide)
    have hr := carry_bounded q1 L ha1.2.2.1 (L-1-22) (by omega)
    have he := folded_emission_no_overflow q1 L 22 (by omega)
      ha1.2.2.2.1 hmode1
    change q2 22=(q1 22+carry q1 22)%10+
      (q1 22+carry q1 (L-1-22))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hl,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hq320 : q3 20=18 := by
    apply (fortyExitPrior% nongrowing_eighteen_cell) q2 L 20 ha2 hmode2
      (by decide) (by omega)
    · simpa only [Nat.reduceSub,hq2block 19 (by decide) (by decide)]
        using (show (10:Nat)≤18 by decide)
    · exact hq2block 20 (by decide) (by decide)
    · simpa only [Nat.reduceAdd,hq221] using (show (10:Nat)≤17 by decide)
  have hq321 : q3 21=15 := by
    have hr : carry q2 (L-22)=0 := by
      have ht := (folded_carry_transition q2 L 22 (by omega) ha2.2.2.2.1).2
      have hb := carry_bounded q2 L ha2.2.2.1 (L-1-22) (by omega)
      omega
    have hl := (fortyExitPrior% high_forward_carry) q2 L 20 ha2
      (by omega) (by rw [hq2block 20 (by decide) (by decide)]; decide)
    have he := folded_emission_no_overflow q2 L 21 (by omega)
      ha2.2.2.2.1 hmode2
    change q3 21=(q2 21+carry q2 21)%10+
      (q2 21+carry q2 (L-1-21))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq221,hl,show L-1-21=L-22 by omega,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hi1 : iterPairs q L 1=(L,q1) := by
    change (nextWidth q L,nextColumns q L)=(L,q1)
    rw [hw0]
  have hi2 : iterPairs q L 2=(L,q2) := by
    change (nextWidth (iterPairs q L 1).2 (iterPairs q L 1).1,
      nextColumns (iterPairs q L 1).2 (iterPairs q L 1).1)=(L,q2)
    rw [hi1]
    change (nextWidth q1 L,q2)=(L,q2)
    rw [hw1]
  have hi3 : iterPairs q L 3=(L,q3) := by
    change (nextWidth (iterPairs q L 2).2 (iterPairs q L 2).1,
      nextColumns (iterPairs q L 2).2 (iterPairs q L 2).1)=(L,q3)
    rw [hi2]
    change (nextWidth q2 L,q3)=(L,q3)
    rw [hw2]
  rw [hi3]
  exact ⟨rfl,hq320,hq321⟩

private theorem seventeen_thirteen_three_step_edge
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 24<L) (hhead : q 0=1) (h17 : q 17=16)
    (hblock : ∀ j, 18≤j → j≤19 → q j=18)
    (h20 : q 20=17) (h21hi : q 21≤13) :
    (iterPairs q L 3).1=L ∧ 17≤(iterPairs q L 3).2 18 ∧
    (iterPairs q L 3).2 19=18 ∧
    3≤(iterPairs q L 3).2 20 ∧ (iterPairs q L 3).2 20≤8 := by
  by_cases hsmall : q 21≤12
  · exact (sixteenHighPrior% seventeen_low_three_step_edge)
      q L ha hL hhead h17 hblock h20 hsmall
  have h21 : q 21=13 := by omega
  have hmode0 : carry q L=0 := outer_small_no_overflow q L ha (by omega)
  have hw0 : nextWidth q L=L := by simp only [nextWidth,hmode0,if_pos]
  let q1 := nextColumns q L
  have ha1 : Admissible L q1 := by
    have h := admissible_next q L ha
    rw [hw0] at h
    exact h
  have hhead1 : q1 0≤3 :=
    (fortyExitPrior% nongrowing_small_head) q L 1 ha hmode0 (by omega) (by decide)
  have hmode1 : carry q1 L=0 := outer_small_no_overflow q1 L ha1 (by omega)
  have hw1 : nextWidth q1 L=L := by simp only [nextWidth,hmode1,if_pos]
  let q2 := nextColumns q1 L
  have ha2 : Admissible L q2 := by
    have h := admissible_next q1 L ha1
    rw [hw1] at h
    exact h
  have hhead2 : q2 0≤7 :=
    (fortyExitPrior% nongrowing_small_head) q1 L 3 ha1 hmode1 hhead1 (by decide)
  have hmode2 : carry q2 L=0 := outer_small_no_overflow q2 L ha2 (by omega)
  have hw2 : nextWidth q2 L=L := by simp only [nextWidth,hmode2,if_pos]
  let q3 := nextColumns q2 L

  have hq1block : ∀ j, 18≤j → j≤19 → q1 j=18 := by
    intro j hj hitop
    apply (fortyExitPrior% nongrowing_eighteen_cell) q L j ha hmode0
      (by omega) (by omega)
    · by_cases hj18 : j=18
      · subst j
        simpa only [Nat.reduceSub,h17] using (show (10:Nat)≤16 by decide)
      · rw [hblock (j-1) (by omega) (by omega)]
        decide
    · exact hblock j hj hitop
    · by_cases hj19 : j=19
      · subst j
        simpa only [Nat.reduceAdd,h20] using (show (10:Nat)≤17 by decide)
      · rw [hblock (j+1) (by omega) (by omega)]
        decide
  have hq120 : q1 20=16 := by
    have hl := (fortyExitPrior% high_forward_carry) q L 19 ha
      (by omega) (by rw [hblock 19 (by decide) (by decide)]; decide)
    have hr := (thirtyFourPrior% reverse_high_cell) q L 21 ha
      (by omega) (by rw [h21]; decide)
    have he := folded_emission_no_overflow q L 20 (by omega)
      ha.2.2.2.1 hmode0
    change q1 20=(q 20+carry q 20)%10+
      (q 20+carry q (L-1-20))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [h20,hl,show L-1-20=L-21 by omega,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hq121 : 7≤q1 21 ∧ q1 21≤8 := by
    have hl := (fortyExitPrior% high_forward_carry) q L 20 ha
      (by omega) (by rw [h20]; decide)
    have hr := carry_bounded q L ha.2.2.1 (L-1-21) (by omega)
    have he := folded_emission_no_overflow q L 21 (by omega)
      ha.2.2.2.1 hmode0
    change q1 21=(q 21+carry q 21)%10+
      (q 21+carry q (L-1-21))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [h21,hl] at he
    have hd : (13+carry q (L-1-21))/10=1 := by omega
    simp only [Nat.reduceAdd,Nat.reduceMod] at he
    constructor <;> omega
  have hq219 : q2 19=18 := by
    apply (fortyExitPrior% nongrowing_eighteen_cell) q1 L 19 ha1 hmode1
      (by decide) (by omega)
    · simpa only [Nat.reduceSub,hq1block 18 (by decide) (by decide)]
        using (show (10:Nat)≤18 by decide)
    · exact hq1block 19 (by decide) (by decide)
    · simpa only [Nat.reduceAdd,hq120] using (show (10:Nat)≤16 by decide)
  have hq220 : q2 20=13 := by
    have hl := (fortyExitPrior% high_forward_carry) q1 L 19 ha1
      (by omega) (by rw [hq1block 19 (by decide) (by decide)]; decide)
    have ht := (folded_carry_transition q1 L 21 (by omega) ha1.2.2.2.1).2
    have hn := carry_bounded q1 L ha1.2.2.1 (L-1-21) (by omega)
    have hr : carry q1 (L-21)=0 := by omega
    have he := folded_emission_no_overflow q1 L 20 (by omega)
      ha1.2.2.2.1 hmode1
    change q2 20=(q1 20+carry q1 20)%10+
      (q1 20+carry q1 (L-1-20))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq120,hl,show L-1-20=L-21 by omega,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hq221 : 15≤q2 21 := by
    have hl := (fortyExitPrior% high_forward_carry) q1 L 20 ha1
      (by omega) (by rw [hq120]; decide)
    have hr := carry_bounded q1 L ha1.2.2.1 (L-1-21) (by omega)
    have he := folded_emission_no_overflow q1 L 21 (by omega)
      ha1.2.2.2.1 hmode1
    change q2 21=(q1 21+carry q1 21)%10+
      (q1 21+carry q1 (L-1-21))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hl] at he
    have hd0 : (q1 21+1)/10=0 := by omega
    have hd1 : (q1 21+carry q1 (L-1-21))/10=0 := by omega
    omega
  have hq320 : q3 20=8 := by
    have hl := (fortyExitPrior% high_forward_carry) q2 L 19 ha2
      (by omega) (by rw [hq219]; decide)
    have hr := (thirtyFourPrior% reverse_high_cell) q2 L 21 ha2
      (by omega) (by omega)
    have he := folded_emission_no_overflow q2 L 20 (by omega)
      ha2.2.2.2.1 hmode2
    change q3 20=(q2 20+carry q2 20)%10+
      (q2 20+carry q2 (L-1-20))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq220,hl,show L-1-20=L-21 by omega,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hi1 : iterPairs q L 1=(L,q1) := by
    change (nextWidth q L,nextColumns q L)=(L,q1)
    rw [hw0]
  have hi2 : iterPairs q L 2=(L,q2) := by
    change (nextWidth (iterPairs q L 1).2 (iterPairs q L 1).1,
      nextColumns (iterPairs q L 1).2 (iterPairs q L 1).1)=(L,q2)
    rw [hi1]
    change (nextWidth q1 L,q2)=(L,q2)
    rw [hw1]
  have hi3 : iterPairs q L 3=(L,q3) := by
    change (nextWidth (iterPairs q L 2).2 (iterPairs q L 2).1,
      nextColumns (iterPairs q L 2).2 (iterPairs q L 2).1)=(L,q3)
    rw [hi2]
    change (nextWidth q2 L,q3)=(L,q3)
    rw [hw2]

  have hleft := (twentyTwoModePrior% last_short_boundary) q L ha
    (by omega) hhead h17 hblock (by rw [h20]; decide)
  have hright := (twentyTwoRightPrior% three_nongrowing_right_edge) q L 19 ha
    (by decide) (by omega) hhead
    (by simpa only [Nat.reduceSub,h17] using (show (10:Nat)≤16 by decide))
    (by simpa only [Nat.reduceSub] using hblock 18 (by decide) (by decide))
    (hblock 19 (by decide) (by decide))
    (by simpa only [Nat.reduceAdd,h20] using (show (15:Nat)≤17 by decide))
  have h19 := hright.2.2.1
    (by simpa only [Nat.reduceAdd,h20] using (show (17:Nat)≤17 by decide))
  rw [hi3] at hleft h19
  rw [hi3]
  exact ⟨rfl,hleft.2.1,h19,by change 3≤q3 20; rw [hq320]; decide,
    by change q3 20≤8; rw [hq320]⟩

private theorem twelve_step_eight_nine_buffer
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 26<L)
    (h0 : q 0=10) (h1 : q 1=4) (h2 : q 2=14) (h3 : q 3=16)
    (h4 : q 4=11) (h12 : q 12=13) (h13 : q 13=15)
    (hblock : ∀ j, 14≤j → j≤21 → q j=18)
    (hedge : (q 22=8 ∧ q 23=9) ∨ (q 22=9 ∧ 6≤q 23 ∧ q 23≤8)) :
    (iterPairs q L 12).1=L+3 ∧
    17≤(iterPairs q L 12).2 18 ∧
    (iterPairs q L 12).2 19=18 ∧
    (17≤(iterPairs q L 12).2 20 ∨
      (3≤(iterPairs q L 12).2 20 ∧ (iterPairs q L 12).2 20≤8)) := by
  have iterAdd : ∀ (u : Nat → Nat) (N a b : Nat),
      iterPairs (iterPairs u N a).2 (iterPairs u N a).1 b =
        iterPairs u N (a+b) := by
    intro u N a b
    induction b with
    | zero => simp [iterPairs]
    | succ b ih =>
        have h := congrArg
          (fun p : Nat × (Nat → Nat) => (nextWidth p.2 p.1, nextColumns p.2 p.1)) ih
        simpa only [iterPairs, Nat.add_assoc] using h
  let K := L+1
  let F := nextColumns q L
  have hmode : carry q L=1 :=
    OverflowNormalizationNine.outer_large_overflow q L ha (by omega)
  have hw : nextWidth q L=K := by
    simp only [nextWidth,hmode,if_neg (show (1:Nat)≠0 by decide),K]
  have hfa : Admissible K F := by
    have h := admissible_next q L ha
    rw [hw] at h
    exact h
  have hc1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [h0]
    all_goals decide +kernel
  have hF0 : F 0=1 := by
    have h := next_column_overflow_outer q L ha.1 hmode
    rw [hc1,h0] at h
    change F 0+10*1=10+1 at h
    omega
  have hF1 : F 1=5 := by
    have h := ordinary_adjacent_emission q L 0 ha hmode
      (by omega) (by rw [h0]; decide)
      (by simpa only [Nat.reduceAdd,h1] using (show (4:Nat)≠9 by decide))
    simpa only [F,Nat.reduceAdd,h0,h1,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hF2 : F 2=9 := by
    have h := ordinary_adjacent_emission q L 1 ha hmode
      (by omega) (by rw [h1]; decide)
      (by simpa only [Nat.reduceAdd,h2] using (show (14:Nat)≠9 by decide))
    simpa only [F,Nat.reduceAdd,h1,h2,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hF3 : F 3=12 := by
    have h := ordinary_adjacent_emission q L 2 ha hmode
      (by omega) (by rw [h2]; decide)
      (by simpa only [Nat.reduceAdd,h3] using (show (16:Nat)≠9 by decide))
    simpa only [F,Nat.reduceAdd,h2,h3,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hF4 : F 4=9 := by
    have h := ordinary_adjacent_emission q L 3 ha hmode
      (by omega) (by rw [h3]; decide)
      (by simpa only [Nat.reduceAdd,h4] using (show (11:Nat)≠9 by decide))
    simpa only [F,Nat.reduceAdd,h3,h4,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hF13 : F 13=10 := by
    have h := ordinary_adjacent_emission q L 12 ha hmode
      (by omega) (by rw [h12]; decide)
      (by simpa only [Nat.reduceAdd,h13] using (show (15:Nat)≠9 by decide))
    simpa only [F,Nat.reduceAdd,h12,h13,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hF14 : F 14=15 := by
    have h14 : q 14=18 := hblock 14 (by decide) (by decide)
    have h := ordinary_adjacent_emission q L 13 ha hmode
      (by omega) (by rw [h13]; decide)
      (by simpa only [Nat.reduceAdd,h14] using (show (18:Nat)≠9 by decide))
    simpa only [F,Nat.reduceAdd,h13,h14,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hFblock : ∀ j, 15≤j → j≤21 → F j=18 := by
    have h := (topExitWidthPrior% eighteen_iter_width_interval) q L 14 21 1 ha
      (by omega) hblock
    simp only [iterPairs,hw] at h
    intro j hj hitop
    exact h.2 j (by omega) (by dsimp [K]; omega)
  have hFedge : (F 22=17 ∧ 17≤F 23) ∨ (F 22=8 ∧ 16≤F 23) := by
    have h21 : q 21=18 := hblock 21 (by decide) (by decide)
    have hl22 : carry q 22=1 := by
      have h := (fortyExitPrior% high_forward_carry) q L 21 ha
        (by omega) (by rw [h21]; decide)
      simpa only [Nat.reduceAdd] using h
    rcases hedge with ⟨h22,h23⟩ | ⟨h22,h23lo,h23hi⟩
    · have hl23 : carry q 23=0 := by
        change (q 22+carry q 22)/10=0
        rw [h22,hl22]
      have he22 := ordinary_adjacent_emission q L 21 ha hmode
        (by omega) (by rw [h21]; decide)
        (by simpa only [Nat.reduceAdd,h22] using (show (8:Nat)≠9 by decide))
      have hF22 : F 22=17 := by
        simpa only [F,Nat.reduceAdd,h21,h22,digitWeight,
          Nat.reduceMod,Nat.reduceDiv] using he22
      have hr := carry_bounded q L ha.2.2.1 (L-23) (by omega)
      have he23 := (eThreeSevenFolded% growing_emission) q L 23 ha
        (by omega) (by decide) hmode
      change F 23=(q 23+carry q 23)%10+(q 22+carry q (L-23))%10 at he23
      rw [h23,hl23,h22] at he23
      have hd : (8+carry q (L-23))/10=0 := by omega
      simp only [Nat.reduceAdd,Nat.reduceMod] at he23
      exact Or.inl ⟨hF22,by omega⟩
    · have hl23 : carry q 23=1 := by
        change (q 22+carry q 22)/10=1
        rw [h22,hl22]
      have hr24 := carry_bounded q L ha.2.2.1 (L-1-23) (by omega)
      have hr23 : carry q (L-23)=0 := by
        have ht := (folded_carry_transition q L 23 (by omega) ha.2.2.2.1).2
        have hd : (q 23+carry q (L-1-23))/10=0 := by omega
        omega
      have hr22 : carry q (L-22)=0 := by
        have ht := (folded_carry_transition q L 22 (by omega) ha.2.2.2.1).2
        rw [h22,show L-1-22=L-23 by omega,hr23] at ht
        omega
      have he22 := (eThreeSevenFolded% growing_emission) q L 22 ha
        (by omega) (by decide) hmode
      change F 22=(q 22+carry q 22)%10+(q 21+carry q (L-22))%10 at he22
      rw [h22,hl22,h21,hr22] at he22
      have hF22 : F 22=8 := by
        simpa only [Nat.reduceAdd,Nat.reduceMod] using he22
      have he23 := (eThreeSevenFolded% growing_emission) q L 23 ha
        (by omega) (by decide) hmode
      change F 23=(q 23+carry q 23)%10+(q 22+carry q (L-23))%10 at he23
      rw [hl23,h22,hr23] at he23
      have hd : (q 23+1)/10=0 := by omega
      simp only [Nat.reduceAdd,Nat.reduceMod] at he23
      exact Or.inr ⟨hF22,by omega⟩
  obtain ⟨hZW,hZ14,hZ15,hZblock,_hZweak⟩ :=
    (twentyTwoModePrior% first_short_boundary) F K hfa (by dsimp [K]; omega)
      hF0 hF13 hF14 hFblock
  obtain ⟨Z,hZiter⟩ : ∃ Z : Nat → Nat, iterPairs F K 3=(K,Z) := by
    refine ⟨(iterPairs F K 3).2,?_⟩
    apply Prod.ext
    · exact hZW
    · rfl
  rw [hZiter] at hZ14 hZ15 hZblock _hZweak
  clear hZW
  have hza : Admissible K Z := by
    have h := iterPairs_admissible F K 3 hfa
    rw [hZiter] at h
    exact h
  have hZ0 : Z 0=10 := by
    have h := ((thirtyFourPrior% three_nongrowing_front) F K hfa
      (by dsimp [K]; omega) hF0 hF1 hF2 hF3).2
    simpa only [hZiter] using h
  have hZ1 : Z 1=5 := by
    have h := ((twentySixPrior% three_nongrowing_second) F K hfa
      (by dsimp [K]; omega) hF0 hF1 hF2 hF3 hF4).2
    simpa only [hZiter] using h
  have hZedge : (Z 21=18 ∧ Z 22=10) ∨
      (Z 21=14 ∧ 17≤Z 22 ∧ Z 22≤18) := by
    rcases hFedge with ⟨hF22,hF23⟩ | ⟨hF22,hF23⟩
    · have h := seventeen_high_three_step_edge F K hfa
        (by dsimp [K]; omega) hF0
        (fun j hj hitop => hFblock j (by omega) hitop) hF22 hF23
      rw [hZiter] at h
      exact Or.inl h.2
    · have h := eight_high_three_step_edge F K hfa
        (by dsimp [K]; omega) hF0
        (fun j hj hitop => hFblock j (by omega) hitop) hF22 hF23
      rw [hZiter] at h
      exact Or.inr h.2
  have hFiter : iterPairs q L 1=(K,F) := by
    change (nextWidth q L,F)=(K,F)
    rw [hw]
  have hfour : iterPairs q L 4=(K,Z) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 3) hFiter
    exact (iterAdd q L 1 3).symm.trans (h.trans hZiter)
  change Z 14=11 at hZ14
  change Z 15=17 at hZ15
  change (∀ j, 16≤j → j≤20 → Z j=18) at hZblock
  let J := K+1
  let Y := nextColumns Z K
  have hmodeZ : carry Z K=1 :=
    OverflowNormalizationNine.outer_large_overflow Z K hza (by omega)
  have hwZ : nextWidth Z K=J := by
    simp only [nextWidth,hmodeZ,if_neg (show (1:Nat)≠0 by decide),J]
  have hya : Admissible J Y := by
    have h := admissible_next Z K hza
    rw [hwZ] at h
    exact h
  have hcZ1 : carry Z 1=1 := by
    change (Z 0+0)/10=1
    rw [hZ0]
    all_goals decide +kernel
  have hY0 : Y 0=1 := by
    have h := next_column_overflow_outer Z K hza.1 hmodeZ
    rw [hcZ1,hZ0] at h
    change Y 0+10*1=10+1 at h
    omega
  have hY1 : Y 1=6 := by
    have h := ordinary_adjacent_emission Z K 0 hza hmodeZ
      (by dsimp [K]; omega) (by rw [hZ0]; decide)
      (by simpa only [Nat.reduceAdd,hZ1] using (show (5:Nat)≠9 by decide))
    simpa only [Y,Nat.reduceAdd,hZ0,hZ1,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hY15 : Y 15=10 := by
    have h := ordinary_adjacent_emission Z K 14 hza hmodeZ
      (by dsimp [K]; omega) (by rw [hZ14]; decide)
      (by simpa only [Nat.reduceAdd,hZ15] using (show (17:Nat)≠9 by decide))
    simpa only [Y,Nat.reduceAdd,hZ14,hZ15,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hY16 : Y 16=17 := by
    have hZ16 : Z 16=18 := hZblock 16 (by decide) (by decide)
    have h := ordinary_adjacent_emission Z K 15 hza hmodeZ
      (by dsimp [K]; omega) (by rw [hZ15]; decide)
      (by simpa only [Nat.reduceAdd,hZ16] using (show (18:Nat)≠9 by decide))
    simpa only [Y,Nat.reduceAdd,hZ15,hZ16,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hYblock : ∀ j, 17≤j → j≤20 → Y j=18 := by
    have h := (topExitWidthPrior% eighteen_iter_width_interval) Z K 16 20 1 hza
      (by dsimp [K]; omega) hZblock
    simp only [iterPairs,hwZ] at h
    intro j hj hitop
    exact h.2 j (by omega) (by dsimp [J]; omega)
  have hYedge : (Y 21=18 ∧ Y 22=10) ∨
      (Y 21=14 ∧ 13≤Y 22 ∧ Y 22≤14) := by
    have hZ20 : Z 20=18 := hZblock 20 (by decide) (by decide)
    rcases hZedge with ⟨hZ21,hZ22⟩ | ⟨hZ21,hZ22lo,hZ22hi⟩
    · have he21 := ordinary_adjacent_emission Z K 20 hza hmodeZ
        (by dsimp [K]; omega) (by rw [hZ20]; decide)
        (by simpa only [Nat.reduceAdd,hZ21] using (show (18:Nat)≠9 by decide))
      have he22 := ordinary_adjacent_emission Z K 21 hza hmodeZ
        (by dsimp [K]; omega) (by rw [hZ21]; decide)
        (by simpa only [Nat.reduceAdd,hZ22] using (show (10:Nat)≠9 by decide))
      exact Or.inl ⟨by simpa only [Y,Nat.reduceAdd,hZ20,hZ21,
        digitWeight,Nat.reduceMod,Nat.reduceDiv] using he21,
        by simpa only [Y,Nat.reduceAdd,hZ21,hZ22,
          digitWeight,Nat.reduceMod,Nat.reduceDiv] using he22⟩
    · have he21 := ordinary_adjacent_emission Z K 20 hza hmodeZ
        (by dsimp [K]; omega) (by rw [hZ20]; decide)
        (by simpa only [Nat.reduceAdd,hZ21] using (show (14:Nat)≠9 by decide))
      have hY21 : Y 21=14 := by
        simpa only [Y,Nat.reduceAdd,hZ20,hZ21,digitWeight,
          Nat.reduceMod,Nat.reduceDiv] using he21
      have he22 := ordinary_adjacent_emission Z K 21 hza hmodeZ
        (by dsimp [K]; omega) (by rw [hZ21]; decide)
        (by simpa only [Nat.reduceAdd] using (show Z 22≠9 by omega))
      change Y 22=digitWeight (Z 21)+digitWeight (Z 22) at he22
      rw [hZ21] at he22
      simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv] at he22
      have hd : Z 22/10=1 := by omega
      exact Or.inr ⟨hY21,by omega,by omega⟩
  have hY21low : 11≤Y 21 := by rcases hYedge with h | h <;> omega
  obtain ⟨hXW,hX16,hXblock,_hXweak⟩ :=
    (twentyTwoModePrior% second_short_boundary) Y J hya
      (by dsimp [J,K]; omega) hY0 hY15 hY16 hYblock hY21low
  obtain ⟨X,hXiter⟩ : ∃ X : Nat → Nat, iterPairs Y J 3=(J,X) := by
    refine ⟨(iterPairs Y J 3).2,?_⟩
    apply Prod.ext
    · exact hXW
    · rfl
  rw [hXiter] at hX16 hXblock _hXweak
  clear hXW
  change X 16=7 at hX16
  change (∀ j, 17≤j → j≤19 → X j=18) at hXblock
  have hxa : Admissible J X := by
    have h := iterPairs_admissible Y J 3 hya
    rw [hXiter] at h
    exact h
  have hX0 : X 0=10 := by
    have h := ((twentySixPrior% one_six_three_head) Y J hya
      (by dsimp [J,K]; omega) hY0 hY1).2
    simpa only [hXiter] using h
  have hXedge : (X 20=18 ∧ X 21=15) ∨
      (X 20=17 ∧ 3≤X 21 ∧ X 21≤5) := by
    rcases hYedge with ⟨hY21,hY22⟩ | ⟨hY21,hY22lo,hY22hi⟩
    · have hb : ∀ j, 17≤j → j≤21 → Y j=18 := by
        intro j hj hitop
        by_cases heq : j=21
        · subst j
          exact hY21
        · exact hYblock j hj (by omega)
      have h := eighteen_ten_three_step_edge Y J hya
        (by dsimp [J,K]; omega) hY0 hb hY22
      rw [hXiter] at h
      exact Or.inl h.2
    · have h := fourteen_high_three_step_edge Y J hya
        (by dsimp [J,K]; omega) hY0 hYblock hY21 hY22lo hY22hi
      rw [hXiter] at h
      exact Or.inr h.2
  have hYiter : iterPairs Z K 1=(J,Y) := by
    change (nextWidth Z K,Y)=(J,Y)
    rw [hwZ]
  have hfive : iterPairs q L 5=(J,Y) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 1) hfour
    exact (iterAdd q L 4 1).symm.trans (h.trans hYiter)
  have height : iterPairs q L 8=(J,X) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 3) hfive
    exact (iterAdd q L 5 3).symm.trans (h.trans hXiter)
  let O := J+1
  let T := nextColumns X J
  have hmodeX : carry X J=1 :=
    OverflowNormalizationNine.outer_large_overflow X J hxa (by omega)
  have hwX : nextWidth X J=O := by
    simp only [nextWidth,hmodeX,if_neg (show (1:Nat)≠0 by decide),O]
  have hta : Admissible O T := by
    have h := admissible_next X J hxa
    rw [hwX] at h
    exact h
  have hcX1 : carry X 1=1 := by
    change (X 0+0)/10=1
    rw [hX0]
    all_goals decide +kernel
  have hT0 : T 0=1 := by
    have h := next_column_overflow_outer X J hxa.1 hmodeX
    rw [hcX1,hX0] at h
    change T 0+10*1=10+1 at h
    omega
  have hT17 : T 17=16 := by
    have hX17 : X 17=18 := hXblock 17 (by decide) (by decide)
    have h := ordinary_adjacent_emission X J 16 hxa hmodeX
      (by dsimp [J,K]; omega) (by rw [hX16]; decide)
      (by simpa only [Nat.reduceAdd,hX17] using (show (18:Nat)≠9 by decide))
    simpa only [T,Nat.reduceAdd,hX16,hX17,digitWeight,Nat.reduceMod,Nat.reduceDiv] using h
  have hTblock : ∀ j, 18≤j → j≤19 → T j=18 := by
    have h := (topExitWidthPrior% eighteen_iter_width_interval) X J 17 19 1 hxa
      (by dsimp [J,K]; omega) hXblock
    simp only [iterPairs,hwX] at h
    intro j hj hitop
    exact h.2 j (by omega) (by dsimp [O]; omega)
  have hTedge : (T 20=18 ∧ T 21=15) ∨ (T 20=17 ∧ T 21≤13) := by
    have hX19 : X 19=18 := hXblock 19 (by decide) (by decide)
    rcases hXedge with ⟨hX20,hX21⟩ | ⟨hX20,hX21lo,hX21hi⟩
    · have he20 := ordinary_adjacent_emission X J 19 hxa hmodeX
        (by dsimp [J,K]; omega) (by rw [hX19]; decide)
        (by simpa only [Nat.reduceAdd,hX20] using (show (18:Nat)≠9 by decide))
      have he21 := ordinary_adjacent_emission X J 20 hxa hmodeX
        (by dsimp [J,K]; omega) (by rw [hX20]; decide)
        (by simpa only [Nat.reduceAdd,hX21] using (show (15:Nat)≠9 by decide))
      exact Or.inl ⟨by simpa only [T,Nat.reduceAdd,hX19,hX20,
          digitWeight,Nat.reduceMod,Nat.reduceDiv] using he20,
        by simpa only [T,Nat.reduceAdd,hX20,hX21,
          digitWeight,Nat.reduceMod,Nat.reduceDiv] using he21⟩
    · have he20 := ordinary_adjacent_emission X J 19 hxa hmodeX
        (by dsimp [J,K]; omega) (by rw [hX19]; decide)
        (by simpa only [Nat.reduceAdd,hX20] using (show (17:Nat)≠9 by decide))
      have hT20 : T 20=17 := by
        simpa only [T,Nat.reduceAdd,hX19,hX20,digitWeight,
          Nat.reduceMod,Nat.reduceDiv] using he20
      have he21 := ordinary_adjacent_emission X J 20 hxa hmodeX
        (by dsimp [J,K]; omega) (by rw [hX20]; decide)
        (by simpa only [Nat.reduceAdd] using (show X 21≠9 by omega))
      change T 21=digitWeight (X 20)+digitWeight (X 21) at he21
      rw [hX20] at he21
      simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv] at he21
      have hd : X 21/10=0 := by omega
      exact Or.inr ⟨hT20,by omega⟩
  have hUedge : (iterPairs T O 3).1=O ∧
      17≤(iterPairs T O 3).2 18 ∧ (iterPairs T O 3).2 19=18 ∧
      (17≤(iterPairs T O 3).2 20 ∨
        (3≤(iterPairs T O 3).2 20 ∧ (iterPairs T O 3).2 20≤8)) := by
    rcases hTedge with ⟨hT20,hT21⟩ | ⟨hT20,hT21⟩
    · have hb : ∀ j, 18≤j → j≤20 → T j=18 := by
        intro j hj hitop
        by_cases heq : j=20
        · subst j
          exact hT20
        · exact hTblock j hj (by omega)
      have h := (twentyFourPrior% last_boundary_with_right_buffer) T O hta
        (by dsimp [O,J,K]; omega) hT0 hT17 hb (by omega)
      exact ⟨h.1,h.2.1,h.2.2.1,Or.inl h.2.2.2⟩
    · have h := seventeen_thirteen_three_step_edge T O hta
        (by dsimp [O,J,K]; omega) hT0 hT17 hTblock hT20 hT21
      exact ⟨h.1,h.2.1,h.2.2.1,Or.inr h.2.2.2⟩
  obtain ⟨hUW,hU18,hU19,hU20⟩ := hUedge
  obtain ⟨U,hUiter⟩ : ∃ U : Nat → Nat, iterPairs T O 3=(O,U) := by
    refine ⟨(iterPairs T O 3).2,?_⟩
    apply Prod.ext
    · exact hUW
    · rfl
  rw [hUiter] at hU18 hU19 hU20
  clear hUW
  have hTiter : iterPairs X J 1=(O,T) := by
    change (nextWidth X J,T)=(O,T)
    rw [hwX]
  have hnine : iterPairs q L 9=(O,T) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 1) height
    exact (iterAdd q L 8 1).symm.trans (h.trans hTiter)
  have htwelve : iterPairs q L 12=(O,U) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 3) hnine
    exact (iterAdd q L 9 3).symm.trans (h.trans hUiter)
  rw [htwelve]
  exact ⟨by dsimp [O,J,K],hU18,hU19,hU20⟩

private theorem seventeen_sixteen_nine_same_successor
    (V W : Nat) (C B D R S : Nat → Nat)
    (frame : OriginalJZeroSuccessorFrame V W C B D R S)
    (hV : 25<V) (h10 : C 10=0) (h11 : C 11=10)
    (hblock : ∀ i, 12≤i → i<22 → C i=18)
    (h22 : C 22=17) (h23 : C 23=16) (h24 : C 24=9) :
    S 0=10 ∧ S 4=11 ∧ S 12=13 ∧ S 13=15 ∧
    (∀ i, 14≤i → i≤21 → S i=18) ∧
    ((S 22=8 ∧ S 23=9) ∨ (S 22=9 ∧ 6≤S 23 ∧ S 23≤8)) := by
  have hB : ∀ i, 12≤i → i≤21 → B i=18 := by
    intro i hi hitop
    rw [← frame.map_CB i (by omega)]
    apply (fortyExitPrior% nongrowing_eighteen_cell) C V i frame.admissible_C
      frame.mode_C (by omega) (by omega)
    · by_cases hi12 : i=12
      · subst i
        simpa only [Nat.reduceSub,h11] using (show (10:Nat)≤10 by decide)
      · rw [hblock (i-1) (by omega) (by omega)]
        decide
    · exact hblock i hi (by omega)
    · by_cases hi21 : i=21
      · subst i
        simpa only [Nat.reduceAdd,h22] using (show (10:Nat)≤17 by decide)
      · rw [hblock (i+1) (by omega) (by omega)]
        decide
  have hB10 : B 10≤2 := by
    have hl := carry_bounded C V frame.admissible_C.2.2.1 10 (by omega)
    have hr := carry_bounded C V frame.admissible_C.2.2.1 (V-1-10) (by omega)
    have he := folded_emission_no_overflow C V 10 (by omega)
      frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 10 (by omega),h10] at he
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hB11 : B 11=1 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) C V 11 frame.admissible_C
      frame.mode_C (by decide) (by omega)
      (by simpa only [Nat.reduceSub,h10] using (show (0:Nat)≤8 by decide))
      (by rw [hblock 12 (by decide) (by decide)]; decide)
    rw [frame.map_CB 11 (by omega),h11] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hCl22 : carry C 22=1 := by
    have h := (fortyExitPrior% high_forward_carry) C V 21 frame.admissible_C
      (by omega) (by rw [hblock 21 (by decide) (by decide)]; decide)
    simpa only [Nat.reduceAdd] using h
  have hCr23 : carry C (V-23)=1 :=
    (thirtyFourPrior% reverse_high_cell) C V 23 frame.admissible_C
      (by omega) (by rw [h23]; decide)
  have hCl23 : carry C 23=1 := by
    have h := (fortyExitPrior% high_forward_carry) C V 22 frame.admissible_C
      (by omega) (by rw [h22]; decide)
    simpa only [Nat.reduceAdd] using h
  have hCl24 : carry C 24=1 := by
    have h := (fortyExitPrior% high_forward_carry) C V 23 frame.admissible_C
      (by omega) (by rw [h23]; decide)
    simpa only [Nat.reduceAdd] using h
  have hB22 : B 22=16 := by
    have he := folded_emission_no_overflow C V 22 (by omega)
      frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 22 (by omega),h22,hCl22,
      show V-1-22=V-23 by omega,hCr23] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hB23bounds : 13≤B 23 ∧ B 23≤14 := by
    have hr := carry_bounded C V frame.admissible_C.2.2.1 (V-24) (by omega)
    have he := folded_emission_no_overflow C V 23 (by omega)
      frame.admissible_C.2.2.2.1 frame.mode_C
    rw [frame.map_CB 23 (by omega),h23,hCl23,show V-1-23=V-24 by omega] at he
    have hd : (16+carry C (V-24))/10=1 := by omega
    simp only [Nat.reduceAdd,Nat.reduceMod] at he
    constructor <;> omega
  have hBl22 : carry B 22=1 := by
    have h := (fortyExitPrior% high_forward_carry) B V 21 frame.admissible_B
      (by omega) (by rw [hB 21 (by decide) (by decide)]; decide)
    simpa only [Nat.reduceAdd] using h
  have hBr23 : carry B (V-23)=1 :=
    (thirtyFourPrior% reverse_high_cell) B V 23 frame.admissible_B
      (by omega) (by omega)
  have hBl23 : carry B 23=1 := by
    have h := (fortyExitPrior% high_forward_carry) B V 22 frame.admissible_B
      (by omega) (by rw [hB22]; decide)
    simpa only [Nat.reduceAdd] using h
  have hD22 : D 22=14 := by
    have he := folded_emission_no_overflow B V 22 (by omega)
      frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 22 (by omega),hB22,hBl22,
      show V-1-22=V-23 by omega,hBr23] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hD : ∀ i, 13≤i → i≤21 → D i=18 := by
    intro i hi hitop
    rw [← frame.map_BD i (by omega)]
    apply (fortyExitPrior% nongrowing_eighteen_cell) B V i frame.admissible_B
      frame.mode_B (by omega) (by omega)
    · rw [hB (i-1) (by omega) (by omega)]
      decide
    · exact hB i (by omega) (by omega)
    · by_cases hi21 : i=21
      · subst i
        simpa only [Nat.reduceAdd] using (show (10:Nat)≤B 22 by omega)
      · rw [hB (i+1) (by omega) (by omega)]
        decide
  have hD10 : D 10≤6 := by
    have hl := carry_bounded B V frame.admissible_B.2.2.1 10 (by omega)
    have hr := carry_bounded B V frame.admissible_B.2.2.1 (V-1-10) (by omega)
    have he := folded_emission_no_overflow B V 10 (by omega)
      frame.admissible_B.2.2.2.1 frame.mode_B
    rw [frame.map_BD 10 (by omega)] at he
    rw [Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hD11 : D 11=3 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) B V 11 frame.admissible_B
      frame.mode_B (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show B 10≤8 by omega))
      (by rw [hB 12 (by decide) (by decide)]; decide)
    rw [frame.map_BD 11 (by omega),hB11] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hD12 : D 12=17 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) B V 12 frame.admissible_B
      frame.mode_B (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show B 11≤8 by omega))
      (by rw [hB 13 (by decide) (by decide)]; decide)
    rw [frame.map_BD 12 (by omega),hB 12 (by decide) (by decide)] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hR11 : R 11=7 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) D V 11 frame.admissible_D
      frame.mode_D (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show D 10≤8 by omega))
      (by simpa only [Nat.reduceAdd,hD12] using (show (10:Nat)≤17 by decide))
    rw [frame.map_DR 11 (by omega),hD11] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hR12 : R 12=15 := by
    have he := (thirtyEightFortyPrior% nongrowing_low_high_cell) D V 12 frame.admissible_D
      frame.mode_D (by decide) (by omega)
      (by simpa only [Nat.reduceSub] using (show D 11≤8 by omega))
      (by rw [hD 13 (by decide) (by decide)]; decide)
    rw [frame.map_DR 12 (by omega),hD12] at he
    simpa only [Nat.reduceMod,Nat.reduceAdd] using he
  have hR : ∀ i, 13≤i → i≤21 → R i=18 := by
    intro i hi hi36
    rw [← frame.map_DR i (by omega)]
    apply (fortyExitPrior% nongrowing_eighteen_cell) D V i frame.admissible_D
      frame.mode_D (by omega) (by omega)
    · by_cases hi13 : i=13
      · subst i
        simpa only [Nat.reduceSub,hD12] using (show (10:Nat)≤17 by decide)
      · rw [hD (i-1) (by omega) (by omega)]
        decide
    · exact hD i hi (by omega)
    · by_cases hi22 : i=21
      · subst i
        simpa only [Nat.reduceAdd] using (show 10≤D 22 by omega)
      · rw [hD (i+1) (by omega) (by omega)]
        decide
  have hDl22 : carry D 22=1 := by
    have h := (fortyExitPrior% high_forward_carry) D V 21 frame.admissible_D
      (by omega) (by rw [hD 21 (by decide) (by decide)]; decide)
    simpa only [Nat.reduceAdd] using h
  have hDl23 : carry D 23=1 := by
    have h := (fortyExitPrior% high_forward_carry) D V 22 frame.admissible_D
      (by omega) (by rw [hD22]; decide)
    simpa only [Nat.reduceAdd] using h
  have hBl24 : carry B 24=1 := by
    have h := (fortyExitPrior% high_forward_carry) B V 23 frame.admissible_B
      (by omega) (by omega)
    simpa only [Nat.reduceAdd] using h
  have hRedge :
      (R 22=9 ∧ R 23=9 ∧ carry R (V-22)=0 ∧ carry R (V-23)=0) ∨
      (R 22=9 ∧ 15≤R 23 ∧ R 23≤17 ∧
        carry R (V-22)=1 ∧ carry R (V-23)=1) := by
    have hCbit := carry_bounded C V frame.admissible_C.2.2.1 (V-25) (by omega)
    have hCtransition := (folded_carry_transition C V 24 (by omega)
      frame.admissible_C.2.2.2.1).2
    rw [h24,show V-1-24=V-25 by omega] at hCtransition
    by_cases hbeta : carry C (V-25)=0
    · have hCr24 : carry C (V-24)=0 := by
        rw [hbeta] at hCtransition
        omega
      have hB23 : B 23=13 := by
        have he := folded_emission_no_overflow C V 23 (by omega)
          frame.admissible_C.2.2.2.1 frame.mode_C
        rw [frame.map_CB 23 (by omega),h23,hCl23,
          show V-1-23=V-24 by omega,hCr24] at he
        simpa only [Nat.reduceAdd,Nat.reduceMod] using he
      have hB24 : B 24=9 := by
        have he := folded_emission_no_overflow C V 24 (by omega)
          frame.admissible_C.2.2.2.1 frame.mode_C
        rw [frame.map_CB 24 (by omega),h24,hCl24,
          show V-1-24=V-25 by omega,hbeta] at he
        simpa only [Nat.reduceAdd,Nat.reduceMod] using he
      have hBbit := carry_bounded B V frame.admissible_B.2.2.1 (V-25) (by omega)
      have hBtransition := (folded_carry_transition B V 24 (by omega)
        frame.admissible_B.2.2.2.1).2
      rw [hB24,show V-1-24=V-25 by omega] at hBtransition
      have hD23bounds : 7≤D 23 ∧ D 23≤8 := by
        have hr := carry_bounded B V frame.admissible_B.2.2.1 (V-24) (by omega)
        have he := folded_emission_no_overflow B V 23 (by omega)
          frame.admissible_B.2.2.2.1 frame.mode_B
        rw [frame.map_BD 23 (by omega),hB23,hBl23,
          show V-1-23=V-24 by omega] at he
        have hd : (13+carry B (V-24))/10=1 := by omega
        simp only [Nat.reduceAdd,Nat.reduceMod] at he
        constructor <;> omega
      have hDr23 : carry D (V-23)=0 := by
        have hr := carry_bounded D V frame.admissible_D.2.2.1 (V-24) (by omega)
        have ht := (folded_carry_transition D V 23 (by omega)
          frame.admissible_D.2.2.2.1).2
        rw [show V-1-23=V-24 by omega] at ht
        have hd : (D 23+carry D (V-24))/10=0 := by omega
        omega
      have hR22 : R 22=9 := by
        have he := folded_emission_no_overflow D V 22 (by omega)
          frame.admissible_D.2.2.2.1 frame.mode_D
        rw [frame.map_DR 22 (by omega),hD22,hDl22,
          show V-1-22=V-23 by omega,hDr23] at he
        simpa only [Nat.reduceAdd,Nat.reduceMod] using he
      have hR23 : 15≤R 23 ∧ R 23≤17 := by
        by_cases hgamma : carry B (V-25)=0
        · have hBr24 : carry B (V-24)=0 := by
            rw [hgamma] at hBtransition
            omega
          have hD23 : D 23=7 := by
            have he := folded_emission_no_overflow B V 23 (by omega)
              frame.admissible_B.2.2.2.1 frame.mode_B
            rw [frame.map_BD 23 (by omega),hB23,hBl23,
              show V-1-23=V-24 by omega,hBr24] at he
            simpa only [Nat.reduceAdd,Nat.reduceMod] using he
          have hr := carry_bounded D V frame.admissible_D.2.2.1 (V-24) (by omega)
          have he := folded_emission_no_overflow D V 23 (by omega)
            frame.admissible_D.2.2.2.1 frame.mode_D
          rw [frame.map_DR 23 (by omega),hD23,hDl23,
            show V-1-23=V-24 by omega] at he
          have hd : (7+carry D (V-24))/10=0 := by omega
          simp only [Nat.reduceAdd,Nat.reduceMod] at he
          constructor <;> omega
        · have hgamma1 : carry B (V-25)=1 := by omega
          have hBr24 : carry B (V-24)=1 := by
            rw [hgamma1] at hBtransition
            omega
          have hD23 : D 23=8 := by
            have he := folded_emission_no_overflow B V 23 (by omega)
              frame.admissible_B.2.2.2.1 frame.mode_B
            rw [frame.map_BD 23 (by omega),hB23,hBl23,
              show V-1-23=V-24 by omega,hBr24] at he
            simpa only [Nat.reduceAdd,Nat.reduceMod] using he
          have hD24 : D 24=0 := by
            have he := folded_emission_no_overflow B V 24 (by omega)
              frame.admissible_B.2.2.2.1 frame.mode_B
            rw [frame.map_BD 24 (by omega),hB24,hBl24,
              show V-1-24=V-25 by omega,hgamma1] at he
            simpa only [Nat.reduceAdd,Nat.reduceMod] using he
          have hDr24 : carry D (V-24)=0 := by
            have hr := carry_bounded D V frame.admissible_D.2.2.1 (V-25) (by omega)
            have ht := (folded_carry_transition D V 24 (by omega)
              frame.admissible_D.2.2.2.1).2
            rw [hD24,show V-1-24=V-25 by omega] at ht
            omega
          have he := folded_emission_no_overflow D V 23 (by omega)
            frame.admissible_D.2.2.2.1 frame.mode_D
          rw [frame.map_DR 23 (by omega),hD23,hDl23,
            show V-1-23=V-24 by omega,hDr24] at he
          simp only [Nat.reduceAdd,Nat.reduceMod] at he
          constructor <;> omega
      have hRr23 : carry R (V-23)=1 :=
        (thirtyFourPrior% reverse_high_cell) R V 23 frame.admissible_R
          (by omega) (by omega)
      have hRr22 : carry R (V-22)=1 := by
        have ht := (folded_carry_transition R V 22 (by omega)
          frame.admissible_R.2.2.2.1).2
        rw [hR22,show V-1-22=V-23 by omega,hRr23] at ht
        omega
      exact Or.inr ⟨hR22,hR23.1,hR23.2,hRr22,hRr23⟩
    · have hbeta1 : carry C (V-25)=1 := by omega
      have hCr24 : carry C (V-24)=1 := by
        rw [hbeta1] at hCtransition
        omega
      have hB23 : B 23=14 := by
        have he := folded_emission_no_overflow C V 23 (by omega)
          frame.admissible_C.2.2.2.1 frame.mode_C
        rw [frame.map_CB 23 (by omega),h23,hCl23,
          show V-1-23=V-24 by omega,hCr24] at he
        simpa only [Nat.reduceAdd,Nat.reduceMod] using he
      have hB24 : B 24=0 := by
        have he := folded_emission_no_overflow C V 24 (by omega)
          frame.admissible_C.2.2.2.1 frame.mode_C
        rw [frame.map_CB 24 (by omega),h24,hCl24,
          show V-1-24=V-25 by omega,hbeta1] at he
        simpa only [Nat.reduceAdd,Nat.reduceMod] using he
      have hBr24 : carry B (V-24)=0 := by
        have hr := carry_bounded B V frame.admissible_B.2.2.1 (V-25) (by omega)
        have ht := (folded_carry_transition B V 24 (by omega)
          frame.admissible_B.2.2.2.1).2
        rw [hB24,show V-1-24=V-25 by omega] at ht
        omega
      have hD23 : D 23=9 := by
        have he := folded_emission_no_overflow B V 23 (by omega)
          frame.admissible_B.2.2.2.1 frame.mode_B
        rw [frame.map_BD 23 (by omega),hB23,hBl23,
          show V-1-23=V-24 by omega,hBr24] at he
        simpa only [Nat.reduceAdd,Nat.reduceMod] using he
      have hD24 : 1≤D 24 ∧ D 24≤2 := by
        have hr := carry_bounded B V frame.admissible_B.2.2.1 (V-25) (by omega)
        have he := folded_emission_no_overflow B V 24 (by omega)
          frame.admissible_B.2.2.2.1 frame.mode_B
        rw [frame.map_BD 24 (by omega),hB24,hBl24,
          show V-1-24=V-25 by omega] at he
        have hd : carry B (V-25)/10=0 := by omega
        simp only [Nat.reduceAdd,Nat.reduceMod,Nat.zero_add] at he
        constructor <;> omega
      have hDl24 : carry D 24=1 := by
        change (D 23+carry D 23)/10=1
        rw [hD23,hDl23]
      have hDr24 : carry D (V-24)=0 := by
        have hr := carry_bounded D V frame.admissible_D.2.2.1 (V-25) (by omega)
        have ht := (folded_carry_transition D V 24 (by omega)
          frame.admissible_D.2.2.2.1).2
        rw [show V-1-24=V-25 by omega] at ht
        have hd : (D 24+carry D (V-25))/10=0 := by omega
        omega
      have hDr23 : carry D (V-23)=0 := by
        have ht := (folded_carry_transition D V 23 (by omega)
          frame.admissible_D.2.2.2.1).2
        rw [hD23,show V-1-23=V-24 by omega,hDr24] at ht
        omega
      have hR22 : R 22=9 := by
        have he := folded_emission_no_overflow D V 22 (by omega)
          frame.admissible_D.2.2.2.1 frame.mode_D
        rw [frame.map_DR 22 (by omega),hD22,hDl22,
          show V-1-22=V-23 by omega,hDr23] at he
        simpa only [Nat.reduceAdd,Nat.reduceMod] using he
      have hR23 : R 23=9 := by
        have he := folded_emission_no_overflow D V 23 (by omega)
          frame.admissible_D.2.2.2.1 frame.mode_D
        rw [frame.map_DR 23 (by omega),hD23,hDl23,
          show V-1-23=V-24 by omega,hDr24] at he
        simpa only [Nat.reduceAdd,Nat.reduceMod] using he
      have hR24 : 3≤R 24 ∧ R 24≤6 := by
        have hr := carry_bounded D V frame.admissible_D.2.2.1 (V-25) (by omega)
        have he := folded_emission_no_overflow D V 24 (by omega)
          frame.admissible_D.2.2.2.1 frame.mode_D
        rw [frame.map_DR 24 (by omega),hDl24,
          show V-1-24=V-25 by omega] at he
        have hd0 : (D 24+1)/10=0 := by omega
        have hd1 : (D 24+carry D (V-25))/10=0 := by omega
        constructor <;> omega
      have hRr24 : carry R (V-24)=0 := by
        have hr := carry_bounded R V frame.admissible_R.2.2.1 (V-25) (by omega)
        have ht := (folded_carry_transition R V 24 (by omega)
          frame.admissible_R.2.2.2.1).2
        rw [show V-1-24=V-25 by omega] at ht
        have hd : (R 24+carry R (V-25))/10=0 := by omega
        omega
      have hRr23 : carry R (V-23)=0 := by
        have ht := (folded_carry_transition R V 23 (by omega)
          frame.admissible_R.2.2.2.1).2
        rw [hR23,show V-1-23=V-24 by omega,hRr24] at ht
        omega
      have hRr22 : carry R (V-22)=0 := by
        have ht := (folded_carry_transition R V 22 (by omega)
          frame.admissible_R.2.2.2.1).2
        rw [hR22,show V-1-22=V-23 by omega,hRr23] at ht
        omega
      exact Or.inl ⟨hR22,hR23,hRr22,hRr23⟩
  have hRl22 : carry R 22=1 := by
    have h := (fortyExitPrior% high_forward_carry) R V 21 frame.admissible_R
      (by omega) (by rw [hR 21 (by decide) (by decide)]; decide)
    simpa only [Nat.reduceAdd] using h
  have hR22 : R 22=9 := by rcases hRedge with h | h <;> exact h.1
  have hRl23 : carry R 23=1 := by
    change (R 22+carry R 22)/10=1
    rw [hR22,hRl22]
  have rightRows : (S 22=8 ∧ S 23=9) ∨
      (S 22=9 ∧ 6≤S 23 ∧ S 23≤8) := by
    have he22 := (eThreeSevenFolded% growing_emission) R V 22 frame.admissible_R
      (by omega) (by decide) frame.mode_R
    have he23 := (eThreeSevenFolded% growing_emission) R V 23 frame.admissible_R
      (by omega) (by decide) frame.mode_R
    rw [frame.map_RS 22 (by have hw := frame.width_RS; omega)] at he22
    rw [frame.map_RS 23 (by have hw := frame.width_RS; omega)] at he23
    change S 22=(R 22+carry R 22)%10+(R 21+carry R (V-22))%10 at he22
    change S 23=(R 23+carry R 23)%10+(R 22+carry R (V-23))%10 at he23
    rw [hR22,hRl22,hR 21 (by decide) (by decide)] at he22
    rw [hRl23,hR22] at he23
    rcases hRedge with ⟨_,hR23,hr22,hr23⟩ | ⟨_,hrlo,hrhi,hr22,hr23⟩
    · rw [hr22] at he22
      rw [hR23,hr23] at he23
      exact Or.inl ⟨by simpa only [Nat.reduceAdd,Nat.reduceMod] using he22,
        by simpa only [Nat.reduceAdd,Nat.reduceMod] using he23⟩
    · rw [hr22] at he22
      rw [hr23] at he23
      have hd : (R 23+1)/10=1 := by omega
      simp only [Nat.reduceAdd,Nat.reduceMod] at he22 he23
      exact Or.inr ⟨by omega,by omega,by omega⟩
  have hR0 : R 0=9 :=
    congrArg (fun xs : List Nat => xs.getD 0 0) frame.prefix_R
  have hR1 : carry R 1=0 := by
    change (R 0+0)/10=0
    rw [hR0]
    all_goals decide +kernel
  have hS0 : S 0=10 := by
    have he := next_column_overflow_outer R V frame.admissible_R.1 frame.mode_R
    rw [frame.map_RS 0 (by have hw := frame.width_RS; omega),hR1,hR0] at he
    omega
  refine ⟨hS0,?_,?_,?_,?_,rightRows⟩
  · have hR3 : R 3=16 := congrArg (fun xs : List Nat => xs.getD 3 0) frame.prefix_R
    have hR4 : R 4=4 := congrArg (fun xs : List Nat => xs.getD 4 0) frame.prefix_R
    have he := ordinary_adjacent_emission R V 3 frame.admissible_R frame.mode_R
      (by omega) (by rw [hR3]; decide)
      (by simpa only [Nat.reduceAdd,hR4] using (show (4:Nat)≠9 by decide))
    rw [frame.map_RS (3+1) (by have hw := frame.width_RS; omega)] at he
    simpa only [Nat.reduceAdd,hR3,hR4,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  · have he := ordinary_adjacent_emission R V 11 frame.admissible_R frame.mode_R
      (by omega) (by rw [hR11]; decide)
      (by simpa only [Nat.reduceAdd,hR12] using (show (15:Nat)≠9 by decide))
    rw [frame.map_RS (11+1) (by have hw := frame.width_RS; omega)] at he
    simpa only [Nat.reduceAdd,hR11,hR12,digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  · have hright : R (12+1)≠9 := by
      simpa only [Nat.reduceAdd,hR 13 (by decide) (by decide)]
        using (show (18:Nat)≠9 by decide)
    have he := ordinary_adjacent_emission R V 12 frame.admissible_R frame.mode_R
      (by omega) (by rw [hR12]; decide) hright
    rw [frame.map_RS (12+1) (by have hw := frame.width_RS; omega)] at he
    simpa only [Nat.reduceAdd,hR12,hR 13 (by decide) (by decide),
      digitWeight,Nat.reduceMod,Nat.reduceDiv] using he
  · intro i hi hi36
    have hindex : (i-1)+1=i := by omega
    have hprev : R (i-1)=18 := hR (i-1) (by omega) (by omega)
    have hhere : R i=18 := hR i (by omega) hi36
    have he := ordinary_adjacent_emission R V (i-1) frame.admissible_R frame.mode_R
      (by omega) (by rw [hprev]; decide)
      (by rw [hindex,hhere]; decide)
    rw [hindex,frame.map_RS i (by have hw := frame.width_RS; omega),
      hprev,hhere] at he
    simpa only [digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] using he

theorem original_seventeen_sixteen_nine_buffer_impossible
    (tau W F t V W0 : Nat) (g final c s : Nat → Nat)
    (segment0 : FirstHitSegment tau W F g final)
    (same : SameCOriginalSuccessorFrame t V W0 c s)
    (htime : t+21=tau) (hV : 25<V)
    (h10 : columnSum c V 10=0) (h11 : columnSum c V 11=10)
    (hblock : ∀ j, 12≤j → j<22 → columnSum c V j=18)
    (h22 : columnSum c V 22=17)
    (h23 : columnSum c V 23=16) (h24 : columnSum c V 24=9) : False := by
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
  have hterminal23 : columnSum terminal V 23=16 :=
    (hrep 23 (by omega)).trans h23
  have hterminal24 : columnSum terminal V 24=9 := by
    rw [hrep 24 (by omega)]
    exact h24
  obtain ⟨hS0,hS4,hS12,hS13,hSblock,hSedge⟩ :=
    seventeen_sixteen_nine_same_successor V W0
      (columnSum terminal V) (columnSum b V) (columnSum d V)
      (columnSum r V) (columnSum s W0) frame hV
      hterminal10 hterminal11 hterminalBlock hterminal22 hterminal23 hterminal24
  obtain ⟨hS1,hS2,hS3⟩ := (thirtyFourPrior% same_successor_front) V W0
    (columnSum terminal V) (columnSum b V) (columnSum d V)
    (columnSum r V) (columnSum s W0) frame
  have edge := twelve_step_eight_nine_buffer
    (columnSum s W0) W0 frame.admissible_S
    (by have hw := frame.width_RS; omega)
    hS0 hS1 hS2 hS3 hS4 hS12 hS13 hSblock hSedge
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
  have h20 : 17≤columnSum out (W0+3) 20 ∨
      (3≤columnSum out (W0+3) 20 ∧ columnSum out (W0+3) 20≤8) := by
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
      have hd0 : (columnSum out (W0+3) j+
          carry (columnSum out (W0+3)) j)/10=1 := by omega
      have hd1 : (columnSum out (W0+3) j+
          carry (columnSum out (W0+3)) (W0+3-1-j))/10=1 := by omega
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
    rcases h20 with h20high | ⟨h20lo,h20hi⟩
    · have hdiv20 : columnSum out (W0+3) 20/10=1 := by omega
      omega
    · have hdiv20 : columnSum out (W0+3) 20/10=0 := by omega
      omega
  have hb19 := hga.2.2.1 19 (by omega)
  have hb20 := hga.2.2.1 20 (by omega)
  have weight := growing_low_ordinary_weight_bound (columnSum g W) W 19
    hga hlow (by omega) (by omega) (by change columnSum g W 20≠9; omega)
  simp only [Nat.reduceAdd] at weight
  unfold digitWeight at weight
  omega

#print axioms CapActualOriginalSeventeenSixteenNineBufferObstruction.original_seventeen_sixteen_nine_buffer_impossible

end CapActualOriginalSeventeenSixteenNineBufferObstruction
