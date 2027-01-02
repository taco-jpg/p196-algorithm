import Lean
import P196.CapActualFirstHitNineRunTwentyTwoEightThreeExclusion

/-!
Static source-only checkpoint of three complete private boundary lemmas.
The connected original-time wrapper and E23=12 attachment are not yet assembled.
Exact accepted mode/profile portions retain their prior credit.
This checkpoint has no exported candidate, audit, native entry, or admission claim.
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
  have hq22 : q 22=12 ∨ q 22=13 := by
    rcases hcase with h | h
    · exact Or.inl h.1
    · exact Or.inr h.1
  have hq23 : 6≤q 23 ∧ q 23≤8 := by
    rcases hcase with h | h <;> omega
  have hq1block : ∀ j, 19≤j → j≤21 → q1 j=18 := by
    intro j hj hitop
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
    change q1 23=(q 23+carry q 23)%10+
      (q 23+carry q (L-1-23))%10 at he
    rw [hl23,Nat.mod_eq_of_lt (by omega),Nat.mod_eq_of_lt (by omega)] at he
    constructor <;> omega
  have hr122 : carry q1 (L-22)=0 := by
    have he := (folded_carry_transition q1 L 22 (by omega) ha1.2.2.2.1).2
    have hb := carry_bounded q1 L ha1.2.2.1 (L-1-22) (by omega)
    omega
  have hq220 : q2 20=18 := by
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
  exact ⟨rfl,hq321,hq322⟩

private theorem sixteen_twelve_three_step_edge
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q)
    (hL : 24<L) (hhead : q 0=1)
    (hblock : ∀ j, 17≤j → j≤20 → q j=18)
    (h21 : q 21=16) (h22lo : 12≤q 22) (h22hi : q 22≤13) :
    (iterPairs q L 3).1=L ∧ (iterPairs q L 3).2 20=18 := by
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
    change q1 22=(q 22+carry q 22)%10+
      (q 22+carry q (L-1-22))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hl] at he
    have hdiv0 : (q 22+1)/10=1 := by omega
    have hdiv1 : (q 22+carry q (L-1-22))/10=1 := by omega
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
    change q3 20=(q2 20+carry q2 20)%10+
      (q2 20+carry q2 (L-1-20))%10 at he
    simp only [Nat.reduceAdd] at hl
    rw [hq2block 20 (by decide) (by decide),hl,
      show L-1-20=L-21 by omega,hr221] at he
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
  exact ⟨rfl,hq320⟩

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
  by_cases h14case : q 22=14 ∧ 6≤q 23 ∧ q 23≤7
  · exact (eightThreePrior% twelve_step_fourteen_six_buffer)
      q L ha hL h0 h1 h2 h3 h4 h12 h13 hblock
      h14case.1 h14case.2.1 h14case.2.2
  have hother : (q 22=12 ∧ 12≤q 23 ∧ q 23≤13) ∨
      (q 22=13 ∧ q 23=4) ∨ (q 22=16 ∧ 10≤q 23 ∧ q 23≤11) := by
    rcases hcase with h | h
    · exact False.elim (h14case h)
    · exact h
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
  have hFcases : (F 22=12 ∧ 6≤F 23 ∧ F 23≤7) ∨
      (F 22=13 ∧ F 23=8) ∨ F 22=16 := by
    have h21 : q 21=18 := hblock 21 (by decide) (by decide)
    have hq22 : q 22≠9 := by rcases hother with h | h | h <;> omega
    have hq23 : q 23≠9 := by rcases hother with h | h | h <;> omega
    have he22 := ordinary_adjacent_emission q L 21 ha hmode
      (by omega) (by rw [h21]; decide)
      (by simpa only [Nat.reduceAdd] using hq22)
    have he23 := ordinary_adjacent_emission q L 22 ha hmode
      (by omega) hq22 (by simpa only [Nat.reduceAdd] using hq23)
    change F 22=digitWeight (q 21)+digitWeight (q 22) at he22
    change F 23=digitWeight (q 22)+digitWeight (q 23) at he23
    rw [h21] at he22
    rcases hother with h | h | h
    · have hq : q 22=12 := h.1
      have hdiv : q 23/10=1 := by omega
      simp only [hq,digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] at he22 he23
      apply Or.inl
      exact ⟨by omega,by omega,by omega⟩
    · have hq : q 22=13 := h.1
      have hr : q 23=4 := h.2
      simp only [hq,hr,digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] at he22 he23
      exact Or.inr (Or.inl ⟨he22,he23⟩)
    · have hq : q 22=16 := h.1
      simp only [hq,digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] at he22
      exact Or.inr (Or.inr he22)
  let Z := (iterPairs F K 3).2
  obtain ⟨hZW,hZ14,hZ15,hZblock,_hZweak⟩ :=
    (twentyTwoModePrior% first_short_boundary) F K hfa (by dsimp [K]; omega)
      hF0 hF13 hF14 hFblock
  have hza : Admissible K Z := by
    have h := iterPairs_admissible F K 3 hfa
    rw [hZW] at h
    exact h
  have hZ0 : Z 0=10 :=
    ((thirtyFourPrior% three_nongrowing_front) F K hfa (by dsimp [K]; omega)
      hF0 hF1 hF2 hF3).2
  have hZ1 : Z 1=5 :=
    ((twentySixPrior% three_nongrowing_second) F K hfa (by dsimp [K]; omega)
      hF0 hF1 hF2 hF3 hF4).2
  have hZedge : 17≤Z 21 ∨
      (Z 21=16 ∧ ((5≤Z 22 ∧ Z 22≤6) ∨ Z 22=14)) := by
    rcases hFcases with h | h | h
    · have hz := small_pair_three_step_edge F K hfa (by dsimp [K]; omega)
        hF0 (fun j hj hitop => hFblock j (by omega) hitop) (Or.inl h)
      exact Or.inr ⟨hz.2.1,hz.2.2⟩
    · have hz := small_pair_three_step_edge F K hfa (by dsimp [K]; omega)
        hF0 (fun j hj hitop => hFblock j (by omega) hitop) (Or.inr h)
      exact Or.inr ⟨hz.2.1,hz.2.2⟩
    · have hz := (twentyTwoLowPrior% three_nongrowing_right_edge)
        F K 21 hfa (by decide) (by dsimp [K]; omega) hF0
        (by simp only [Nat.reduceSub]; rw [hFblock 19 (by decide) (by decide)]; decide)
        (by simpa only [Nat.reduceSub] using hFblock 20 (by decide) (by decide))
        (hFblock 21 (by decide) (by decide))
        (by simpa only [Nat.reduceAdd,h] using (show (15:Nat)≤16 by decide))
      exact Or.inl hz.2.1
  have hZ21lo : 16≤Z 21 := by
    rcases hZedge with h | h <;> omega
  have hFiter : iterPairs q L 1=(K,F) := by
    change (nextWidth q L,F)=(K,F)
    rw [hw]
  have hZiter : iterPairs F K 3=(K,Z) := by
    apply Prod.ext
    · exact hZW
    · rfl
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
  have hY21 : 16≤Y 21 := by
    have hZ20 : Z 20=18 := hZblock 20 (by decide) (by decide)
    have h := ordinary_adjacent_emission Z K 20 hza hmodeZ
      (by dsimp [K]; omega) (by rw [hZ20]; decide)
      (by simpa only [Nat.reduceAdd] using (show Z 21≠9 by omega))
    have hb := hza.2.2.1 21 (by dsimp [K]; omega)
    change Y 21=digitWeight (Z 20)+digitWeight (Z 21) at h
    rw [hZ20] at h
    simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv] at h
    have hdiv : Z 21/10=1 := by omega
    omega
  have hYedge : 17≤Y 21 ∨ (Y 21=16 ∧ 12≤Y 22 ∧ Y 22≤13) := by
    have hZ20 : Z 20=18 := hZblock 20 (by decide) (by decide)
    have he21 := ordinary_adjacent_emission Z K 20 hza hmodeZ
      (by dsimp [K]; omega) (by rw [hZ20]; decide)
      (by simpa only [Nat.reduceAdd] using (show Z 21≠9 by omega))
    change Y 21=digitWeight (Z 20)+digitWeight (Z 21) at he21
    rw [hZ20] at he21
    rcases hZedge with hhigh | hsmall
    · have hb := hza.2.2.1 21 (by dsimp [K]; omega)
      have hdiv : Z 21/10=1 := by omega
      simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv] at he21
      apply Or.inl
      omega
    · obtain ⟨hz21,hz22⟩ := hsmall
      have hn22 : Z 22≠9 := by rcases hz22 with h | h <;> omega
      have he22 := ordinary_adjacent_emission Z K 21 hza hmodeZ
        (by dsimp [K]; omega) (by rw [hz21]; decide)
        (by simpa only [Nat.reduceAdd] using hn22)
      change Y 22=digitWeight (Z 21)+digitWeight (Z 22) at he22
      rw [hz21] at he21 he22
      simp only [digitWeight,Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] at he21 he22
      have hy21 : Y 21=16 := by omega
      apply Or.inr
      refine ⟨hy21,?_,?_⟩
      · rcases hz22 with h | h
        · have hdiv : Z 22/10=0 := by omega
          omega
        · rw [h] at he22
          simp only [Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] at he22
          omega
      · rcases hz22 with h | h
        · have hdiv : Z 22/10=0 := by omega
          omega
        · rw [h] at he22
          simp only [Nat.reduceMod,Nat.reduceDiv,Nat.reduceAdd] at he22
          omega
  let X := (iterPairs Y J 3).2
  obtain ⟨hXW,hX16,hXblock,_hXweak⟩ :=
    (twentyTwoModePrior% second_short_boundary) Y J hya
      (by dsimp [J,K]; omega) hY0 hY15 hY16 hYblock (by omega)
  change X 16=7 at hX16
  change (∀ j, 17≤j → j≤19 → X j=18) at hXblock
  have hxa : Admissible J X := by
    have h := iterPairs_admissible Y J 3 hya
    rw [hXW] at h
    exact h
  have hX0 : X 0=10 :=
    ((twentySixPrior% one_six_three_head) Y J hya
      (by dsimp [J,K]; omega) hY0 hY1).2
  have hX20 : X 20=18 := by
    rcases hYedge with hhigh | hsmall
    · have h := (twentyTwoLowPrior% three_nongrowing_right_edge)
        Y J 20 hya (by decide) (by dsimp [J,K]; omega) hY0
        (by simp only [Nat.reduceSub]; rw [hYblock 18 (by decide) (by decide)]; decide)
        (by simpa only [Nat.reduceSub] using hYblock 19 (by decide) (by decide))
        (hYblock 20 (by decide) (by decide))
        (by simpa only [Nat.reduceAdd] using (show 15≤Y 21 by omega))
      exact h.2.2.1 (by simpa only [Nat.reduceAdd] using hhigh)
    · have h := sixteen_twelve_three_step_edge Y J hya
        (by dsimp [J,K]; omega) hY0 hYblock hsmall.1 hsmall.2.1 hsmall.2.2
      exact h.2
  have hYiter : iterPairs Z K 1=(J,Y) := by
    change (nextWidth Z K,Y)=(J,Y)
    rw [hwZ]
  have hfive : iterPairs q L 5=(J,Y) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 1) hfour
    exact (iterAdd q L 4 1).symm.trans (h.trans hYiter)
  have hXiter : iterPairs Y J 3=(J,X) := by
    apply Prod.ext
    · exact hXW
    · rfl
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
  have hXlong : ∀ j, 17≤j → j≤20 → X j=18 := by
    intro j hj hitop
    by_cases heq : j=20
    · simpa only [heq] using hX20
    · exact hXblock j hj (by omega)
  have hTblock : ∀ j, 18≤j → j≤20 → T j=18 := by
    have h := (topExitWidthPrior% eighteen_iter_width_interval) X J 17 20 1 hxa
      (by dsimp [J,K]; omega) hXlong
    simp only [iterPairs,hwX] at h
    intro j hj hitop
    exact h.2 j (by omega) (by dsimp [O]; omega)
  let U := (iterPairs T O 3).2
  obtain ⟨hUW,hU18,_hU19weak⟩ :=
    (twentyTwoModePrior% last_short_boundary) T O hta
      (by dsimp [O,J,K]; omega) hT0 hT17
      (fun j hj hitop => hTblock j hj (by omega))
      (by rw [hTblock 20 (by decide) (by decide)]; decide)
  have hstrong := (twentyTwoLowPrior% three_nongrowing_right_edge) T O 19 hta (by decide)
    (by dsimp [O,J,K]; omega) hT0
    (by simpa only [Nat.reduceSub,hT17] using (show (10:Nat)≤16 by decide))
    (by simpa only [Nat.reduceSub] using hTblock 18 (by decide) (by decide))
    (hTblock 19 (by decide) (by decide))
    (by simpa only [Nat.reduceAdd] using (show 15≤T 20 by rw [hTblock 20 (by decide) (by decide)]; decide))
  have hU19 : U 19=18 :=
    hstrong.2.2.1 (by simpa only [Nat.reduceAdd] using (show 17≤T 20 by rw [hTblock 20 (by decide) (by decide)]; decide))
  have hU20 : 11≤U 20 :=
    hstrong.2.2.2 (by simpa only [Nat.reduceAdd] using hTblock 20 (by decide) (by decide))
  have hTiter : iterPairs X J 1=(O,T) := by
    change (nextWidth X J,T)=(O,T)
    rw [hwX]
  have hnine : iterPairs q L 9=(O,T) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 1) height
    exact (iterAdd q L 8 1).symm.trans (h.trans hTiter)
  have hUiter : iterPairs T O 3=(O,U) := by
    apply Prod.ext
    · exact hUW
    · rfl
  have htwelve : iterPairs q L 12=(O,U) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 3) hnine
    exact (iterAdd q L 9 3).symm.trans (h.trans hUiter)
  rw [htwelve]
  exact ⟨by dsimp [O,J,K],hU18,hU19,hU20⟩
end CapActualOriginalSeventeenNineNonhighBufferObstruction
