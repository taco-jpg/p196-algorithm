import Lean
import P196.CapActualFirstHitNineRunTwentyTwoEightThreeExclusion

/-! Structural isolation of the two existing nongrowing edge proofs.
The actual successor functions are opaque witnesses with exact nextColumns equalities.
All bounds, source-nine cases and resource limits are preserved. -/
namespace CapActualOriginalSeventeenNineEdgeStages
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

theorem small_pair_three_step_edge
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 24<L) (hhead : q 0=1)
    (hblock : ∀ j, 18≤j → j≤21 → q j=18)
    (hcase : (q 22=12 ∧ 6≤q 23 ∧ q 23≤7) ∨
      (q 22=13 ∧ q 23=8)) :
    (iterPairs q L 3).1=L ∧ (iterPairs q L 3).2 21=16 ∧
    ((5≤(iterPairs q L 3).2 22 ∧ (iterPairs q L 3).2 22≤6) ∨
      (iterPairs q L 3).2 22=14) := by
  have hmode0 : carry q L=0 := outer_small_no_overflow q L ha (by omega)
  have hw0 : nextWidth q L=L := by simp only [nextWidth,hmode0,if_pos]
  obtain ⟨q1,hmap1⟩ : ∃ q1 : Nat → Nat,
      nextColumns q L=q1 := ⟨_,rfl⟩
  have ha1 : Admissible L q1 := by
    have h := admissible_next q L ha
    rw [hw0,hmap1] at h
    exact h
  have hhead1 : q1 0≤3 := by
    rw [← hmap1]
    exact (fortyExitPrior% nongrowing_small_head) q L 1 ha hmode0 (by omega) (by decide)
  have hmode1 : carry q1 L=0 := outer_small_no_overflow q1 L ha1 (by omega)
  have hw1 : nextWidth q1 L=L := by simp only [nextWidth,hmode1,if_pos]
  obtain ⟨q2,hmap2⟩ : ∃ q2 : Nat → Nat,
      nextColumns q1 L=q2 := ⟨_,rfl⟩
  have ha2 : Admissible L q2 := by
    have h := admissible_next q1 L ha1
    rw [hw1,hmap2] at h
    exact h
  have hhead2 : q2 0≤7 := by
    rw [← hmap2]
    exact (fortyExitPrior% nongrowing_small_head) q1 L 3 ha1 hmode1 hhead1 (by decide)
  have hmode2 : carry q2 L=0 := outer_small_no_overflow q2 L ha2 (by omega)
  have hw2 : nextWidth q2 L=L := by simp only [nextWidth,hmode2,if_pos]
  obtain ⟨q3,hmap3⟩ : ∃ q3 : Nat → Nat,
      nextColumns q2 L=q3 := ⟨_,rfl⟩
  have hq22 : q 22=12 ∨ q 22=13 := by
    rcases hcase with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hq23 : 6≤q 23 ∧ q 23≤8 := by
    rcases hcase with h | h <;> omega
  have hq1block : ∀ j, 19≤j → j≤21 → q1 j=18 := by
    intro j hj hitop
    rw [← hmap1]
    apply (fortyExitPrior% nongrowing_eighteen_cell) q L j ha hmode0
      (by omega) (by omega)
    · rw [hblock (j-1) (by omega) (by omega)]
      decide
    · exact hblock j (by omega) hitop
    · by_cases hj21 : j=21
      · subst j
        simp only [Nat.reduceAdd]
        omega
      · rw [hblock (j+1) (by omega) (by omega)]
        decide
  have hl22 : carry q 22=1 := by
    have h := (fortyExitPrior% high_forward_carry) q L 21 ha
      (by omega) (by rw [hblock 21 (by decide) (by decide)]; decide)
    simpa only [Nat.reduceAdd] using h
  have hr23 : carry q (L-23)=0 := by
    have h := (folded_carry_transition q L 23 (by omega) ha.2.2.2.1).2
    have hb := carry_bounded q L ha.2.2.1 (L-1-23) (by omega)
    omega
  have hq122 : q1 22+19=2*q 22 := by
    have he := folded_emission_no_overflow q L 22 (by omega)
      ha.2.2.2.1 hmode0
    rw [hmap1] at he
    change q1 22=(q 22+carry q 22)%10+
      (q 22+carry q (L-1-22))%10 at he
    rw [hl22,show L-1-22=L-23 by omega,hr23] at he
    rcases hq22 with h12 | h13
    · rw [h12] at he
      simp only [Nat.reduceAdd,Nat.reduceMod] at he
      omega
    · rw [h13] at he
      simp only [Nat.reduceAdd,Nat.reduceMod] at he
      omega
  have hq122bound : 5≤q1 22 ∧ q1 22≤7 := by omega
  have hl23 : carry q 23=1 := by
    have h := (fortyExitPrior% high_forward_carry) q L 22 ha
      (by omega) (by omega)
    simpa only [Nat.reduceAdd] using h
  have hq123 : 2*q 23+1≤q1 23 ∧ q1 23≤2*q 23+2 := by
    have hr := carry_bounded q L ha.2.2.1 (L-1-23) (by omega)
    have he := folded_emission_no_overflow q L 23 (by omega)
      ha.2.2.2.1 hmode0
    rw [hmap1] at he
    change q1 23=(q 23+carry q 23)%10+
      (q 23+carry q (L-1-23))%10 at he
    rw [hl23,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    constructor <;> omega
  have hr122 : carry q1 (L-22)=0 := by
    have he := (folded_carry_transition q1 L 22 (by omega) ha1.2.2.2.1).2
    have hb := carry_bounded q1 L ha1.2.2.1 (L-1-22) (by omega)
    omega
  have hq220 : q2 20=18 := by
    rw [← hmap2]
    apply (fortyExitPrior% nongrowing_eighteen_cell) q1 L 20 ha1 hmode1
      (by decide) (by omega)
    · simpa only [Nat.reduceSub,hq1block 19 (by decide) (by decide)]
        using (show (10:Nat)≤18 by decide)
    · exact hq1block 20 (by decide) (by decide)
    · simpa only [Nat.reduceAdd,hq1block 21 (by decide) (by decide)]
        using (show (10:Nat)≤18 by decide)
  have hq221 : q2 21=17 := by
    have hl := (fortyExitPrior% high_forward_carry) q1 L 20 ha1
      (by omega) (by rw [hq1block 20 (by decide) (by decide)]; decide)
    have he := folded_emission_no_overflow q1 L 21 (by omega)
      ha1.2.2.2.1 hmode1
    rw [hmap2] at he
    change q2 21=(q1 21+carry q1 21)%10+
      (q1 21+carry q1 (L-1-21))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq1block 21 (by decide) (by decide),hl,
      show L-1-21=L-22 by omega,hr122] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hq222 : q2 22=2*q1 22+2 := by
    have hl := (fortyExitPrior% high_forward_carry) q1 L 21 ha1
      (by omega) (by rw [hq1block 21 (by decide) (by decide)]; decide)
    have hr := (thirtyFourPrior% reverse_high_cell) q1 L 23 ha1
      (by omega) (by omega)
    have he := folded_emission_no_overflow q1 L 22 (by omega)
      ha1.2.2.2.1 hmode1
    rw [hmap2] at he
    change q2 22=(q1 22+carry q1 22)%10+
      (q1 22+carry q1 (L-1-22))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hl,show L-1-22=L-23 by omega,hr,
      Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hq321 : q3 21=16 := by
    have hl := (fortyExitPrior% high_forward_carry) q2 L 20 ha2
      (by omega) (by rw [hq220]; decide)
    have hr := (thirtyFourPrior% reverse_high_cell) q2 L 22 ha2
      (by omega) (by omega)
    have he := folded_emission_no_overflow q2 L 21 (by omega)
      ha2.2.2.2.1 hmode2
    rw [hmap3] at he
    change q3 21=(q2 21+carry q2 21)%10+
      (q2 21+carry q2 (L-1-21))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq221,hl,show L-1-21=L-22 by omega,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hq322 : (5≤q3 22 ∧ q3 22≤6) ∨ q3 22=14 := by
    have hl := (fortyExitPrior% high_forward_carry) q2 L 21 ha2
      (by omega) (by rw [hq221]; decide)
    have he := folded_emission_no_overflow q2 L 22 (by omega)
      ha2.2.2.2.1 hmode2
    rw [hmap3] at he
    change q3 22=(q2 22+carry q2 22)%10+
      (q2 22+carry q2 (L-1-22))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hl,show L-1-22=L-23 by omega] at he
    rcases hcase with h12 | h13
    · have hq222exact : q2 22=12 := by omega
      have hb := carry_bounded q2 L ha2.2.2.1 (L-23) (by omega)
      rw [hq222exact] at he
      simp only [Nat.reduceAdd,Nat.reduceMod] at he
      apply Or.inl
      constructor <;> omega
    · have hq122exact : q1 22=7 := by omega
      have hq222exact : q2 22=16 := by omega
      have hl123 : carry q1 23=0 := by
        have hb := carry_bounded q1 L ha1.2.2.1 22 (by omega)
        change (q1 22+carry q1 22)/10=0
        rw [hq122exact]
        omega
      have hq223 : 14≤q2 23 := by
        have hb := carry_bounded q1 L ha1.2.2.1 (L-1-23) (by omega)
        have hv := folded_emission_no_overflow q1 L 23 (by omega)
          ha1.2.2.2.1 hmode1
        have hbound := ha1.2.2.1 23 (by omega)
        rw [hmap2] at hv
        change q2 23=(q1 23+carry q1 23)%10+
          (q1 23+carry q1 (L-1-23))%10 at hv
        rw [hl123] at hv
        have hdiv0 : (q1 23+0)/10=1 := by omega
        have hdiv1 : (q1 23+carry q1 (L-1-23))/10=1 := by omega
        omega
      have hr := (thirtyFourPrior% reverse_high_cell) q2 L 23 ha2
        (by omega) hq223
      rw [hq222exact,hr] at he
      simp only [Nat.reduceAdd,Nat.reduceMod] at he
      exact Or.inr he
  have hi1 : iterPairs q L 1=(L,q1) := by
    change (nextWidth q L,nextColumns q L)=(L,q1)
    rw [hw0,hmap1]
  have hi2 : iterPairs q L 2=(L,q2) := by
    change (nextWidth (iterPairs q L 1).2 (iterPairs q L 1).1,
      nextColumns (iterPairs q L 1).2 (iterPairs q L 1).1)=(L,q2)
    rw [hi1]
    change (nextWidth q1 L,nextColumns q1 L)=(L,q2)
    rw [hw1,hmap2]
  have hi3 : iterPairs q L 3=(L,q3) := by
    change (nextWidth (iterPairs q L 2).2 (iterPairs q L 2).1,
      nextColumns (iterPairs q L 2).2 (iterPairs q L 2).1)=(L,q3)
    rw [hi2]
    change (nextWidth q2 L,nextColumns q2 L)=(L,q3)
    rw [hw2,hmap3]
  rw [hi3]
  exact ⟨rfl,hq321,hq322⟩

theorem sixteen_twelve_three_step_edge
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 24<L) (hhead : q 0=1)
    (hblock : ∀ j, 17≤j → j≤20 → q j=18)
    (h21 : q 21=16) (h22lo : 12≤q 22) (h22hi : q 22≤13) :
    (iterPairs q L 3).1=L ∧ (iterPairs q L 3).2 20=18 := by
  have hmode0 : carry q L=0 := outer_small_no_overflow q L ha (by omega)
  have hw0 : nextWidth q L=L := by simp only [nextWidth,hmode0,if_pos]
  obtain ⟨q1,hmap1⟩ : ∃ q1 : Nat → Nat,
      nextColumns q L=q1 := ⟨_,rfl⟩
  have ha1 : Admissible L q1 := by
    have h := admissible_next q L ha
    rw [hw0,hmap1] at h
    exact h
  have hhead1 : q1 0≤3 := by
    rw [← hmap1]
    exact (fortyExitPrior% nongrowing_small_head) q L 1 ha hmode0 (by omega) (by decide)
  have hmode1 : carry q1 L=0 := outer_small_no_overflow q1 L ha1 (by omega)
  have hw1 : nextWidth q1 L=L := by simp only [nextWidth,hmode1,if_pos]
  obtain ⟨q2,hmap2⟩ : ∃ q2 : Nat → Nat,
      nextColumns q1 L=q2 := ⟨_,rfl⟩
  have ha2 : Admissible L q2 := by
    have h := admissible_next q1 L ha1
    rw [hw1,hmap2] at h
    exact h
  have hhead2 : q2 0≤7 := by
    rw [← hmap2]
    exact (fortyExitPrior% nongrowing_small_head) q1 L 3 ha1 hmode1 hhead1 (by decide)
  have hmode2 : carry q2 L=0 := outer_small_no_overflow q2 L ha2 (by omega)
  have hw2 : nextWidth q2 L=L := by simp only [nextWidth,hmode2,if_pos]
  obtain ⟨q3,hmap3⟩ : ∃ q3 : Nat → Nat,
      nextColumns q2 L=q3 := ⟨_,rfl⟩
  have hq1block : ∀ j, 18≤j → j≤20 → q1 j=18 := by
    intro j hj hitop
    rw [← hmap1]
    apply (fortyExitPrior% nongrowing_eighteen_cell) q L j ha hmode0
      (by omega) (by omega)
    · rw [hblock (j-1) (by omega) (by omega)]
      decide
    · exact hblock j (by omega) hitop
    · by_cases hj20 : j=20
      · subst j
        simpa only [Nat.reduceAdd,h21] using (show (10:Nat)≤16 by decide)
      · rw [hblock (j+1) (by omega) (by omega)]
        decide
  have hq121 : q1 21=14 := by
    have hl := (fortyExitPrior% high_forward_carry) q L 20 ha
      (by omega) (by rw [hblock 20 (by decide) (by decide)]; decide)
    have hr := (thirtyFourPrior% reverse_high_cell) q L 22 ha
      (by omega) (by omega)
    have he := folded_emission_no_overflow q L 21 (by omega)
      ha.2.2.2.1 hmode0
    rw [hmap1] at he
    change q1 21=(q 21+carry q 21)%10+
      (q 21+carry q (L-1-21))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [h21,hl,show L-1-21=L-22 by omega,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hq122 : 5≤q1 22 ∧ q1 22≤8 := by
    have hl := (fortyExitPrior% high_forward_carry) q L 21 ha
      (by omega) (by rw [h21]; decide)
    have hr := carry_bounded q L ha.2.2.1 (L-1-22) (by omega)
    have he := folded_emission_no_overflow q L 22 (by omega)
      ha.2.2.2.1 hmode0
    rw [hmap1] at he
    change q1 22=(q 22+carry q 22)%10+
      (q 22+carry q (L-1-22))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hl] at he
    have hdiv0 : (q 22+1)/10=1 := by omega
    have hdiv1 : (q 22+carry q (L-1-22))/10=1 := by omega
    constructor <;> omega
  have hq2block : ∀ j, 19≤j → j≤20 → q2 j=18 := by
    intro j hj hitop
    rw [← hmap2]
    apply (fortyExitPrior% nongrowing_eighteen_cell) q1 L j ha1 hmode1
      (by omega) (by omega)
    · rw [hq1block (j-1) (by omega) (by omega)]
      decide
    · exact hq1block j (by omega) hitop
    · by_cases hj20 : j=20
      · subst j
        simpa only [Nat.reduceAdd,hq121] using (show (10:Nat)≤14 by decide)
      · rw [hq1block (j+1) (by omega) (by omega)]
        decide
  have hr122 : carry q1 (L-22)=0 := by
    have he := (folded_carry_transition q1 L 22 (by omega) ha1.2.2.2.1).2
    have hb := carry_bounded q1 L ha1.2.2.1 (L-1-22) (by omega)
    omega
  have hq221 : q2 21=9 := by
    have hl := (fortyExitPrior% high_forward_carry) q1 L 20 ha1
      (by omega) (by rw [hq1block 20 (by decide) (by decide)]; decide)
    have he := folded_emission_no_overflow q1 L 21 (by omega)
      ha1.2.2.2.1 hmode1
    rw [hmap2] at he
    change q2 21=(q1 21+carry q1 21)%10+
      (q1 21+carry q1 (L-1-21))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq121,hl,show L-1-21=L-22 by omega,hr122] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hq222 : 11≤q2 22 := by
    have hl := (fortyExitPrior% high_forward_carry) q1 L 21 ha1
      (by omega) (by rw [hq121]; decide)
    have hr := carry_bounded q1 L ha1.2.2.1 (L-1-22) (by omega)
    have he := folded_emission_no_overflow q1 L 22 (by omega)
      ha1.2.2.2.1 hmode1
    rw [hmap2] at he
    change q2 22=(q1 22+carry q1 22)%10+
      (q1 22+carry q1 (L-1-22))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hl,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    omega
  have hr221 : carry q2 (L-21)=1 := by
    have hr := (thirtyFourPrior% reverse_high_cell) q2 L 22 ha2
      (by omega) hq222
    have he := (folded_carry_transition q2 L 21 (by omega) ha2.2.2.2.1).2
    rw [show L-1-21=L-22 by omega,hq221,hr] at he
    simpa only [Nat.reduceAdd,Nat.reduceDiv] using he
  have hq320 : q3 20=18 := by
    have hl := (fortyExitPrior% high_forward_carry) q2 L 19 ha2
      (by omega) (by rw [hq2block 19 (by decide) (by decide)]; decide)
    have he := folded_emission_no_overflow q2 L 20 (by omega)
      ha2.2.2.2.1 hmode2
    rw [hmap3] at he
    change q3 20=(q2 20+carry q2 20)%10+
      (q2 20+carry q2 (L-1-20))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq2block 20 (by decide) (by decide),hl,
      show L-1-20=L-21 by omega,hr221] at he
    simpa only [Nat.reduceAdd,Nat.reduceMod] using he
  have hi1 : iterPairs q L 1=(L,q1) := by
    change (nextWidth q L,nextColumns q L)=(L,q1)
    rw [hw0,hmap1]
  have hi2 : iterPairs q L 2=(L,q2) := by
    change (nextWidth (iterPairs q L 1).2 (iterPairs q L 1).1,
      nextColumns (iterPairs q L 1).2 (iterPairs q L 1).1)=(L,q2)
    rw [hi1]
    change (nextWidth q1 L,nextColumns q1 L)=(L,q2)
    rw [hw1,hmap2]
  have hi3 : iterPairs q L 3=(L,q3) := by
    change (nextWidth (iterPairs q L 2).2 (iterPairs q L 2).1,
      nextColumns (iterPairs q L 2).2 (iterPairs q L 2).1)=(L,q3)
    rw [hi2]
    change (nextWidth q2 L,nextColumns q2 L)=(L,q3)
    rw [hw2,hmap3]
  rw [hi3]
  exact ⟨rfl,hq320⟩

#print axioms CapActualOriginalSeventeenNineEdgeStages.small_pair_three_step_edge
#print axioms CapActualOriginalSeventeenNineEdgeStages.sixteen_twelve_three_step_edge

end CapActualOriginalSeventeenNineEdgeStages
