import Lean
import P196.Actual196OriginalDoubleZeroFirstFour
import P196.CapActualOriginalSeventeenNineFutureStages

/-! Eight further physical steps after the original double-zero first-four row.
The left boundary retains Z13<=13, so the final X15 lies in7..11.
The right boundary keeps every source-nine carry, yielding X20/21/22=6/15/9.
Independent source/API review and original Lean verification remain pending. -/
namespace Actual196OriginalDoubleZeroMiddleEight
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


macro "doubleZeroFourPrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.Actual196OriginalDoubleZeroFirstFour
    (`Actual196OriginalDoubleZeroFirstFour ++ n.getId)))

macro "doubleZeroFuturePrior%" n:ident : term =>
  pure (Lean.mkIdent (Lean.mkPrivateNameCore
    `P196.CapActualOriginalSeventeenNineFutureStages
    (`CapActualOriginalSeventeenNineFutureStages ++ n.getId)))

private theorem middle_first_four
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 30<L)
    (h0 : q 0=10) (h1 : q 1=4) (h2 : q 2=14) (h3 : q 3=16) (h4 : q 4=11)
    (h12 : q 12=13) (h13 : q 13=15)
    (hblock : ∀ j, 14≤j → j≤20 → q j=18)
    (h21 : q 21=16) (h22 : q 22=13) (h23 : q 23=12) (h24 : q 24=11) :
    ∃ Z : Nat → Nat, iterPairs q L 4=(L+1,Z) ∧ Admissible (L+1) Z ∧
      Z 0=10 ∧ Z 1=5 ∧ Z 13≤13 ∧ Z 14=11 ∧ Z 15=17 ∧
      (∀ j, 16≤j → j≤19 → Z j=18) ∧
      Z 20=17 ∧ Z 21=9 ∧ Z 22=18 ∧ Z 23=2 := by
  let K := L+1
  have hmode : carry q L=1 :=
    OverflowNormalizationNine.outer_large_overflow q L ha (by omega)
  have hw : nextWidth q L=K := by
    simp only [nextWidth,hmode,if_neg (show (1:Nat)≠0 by decide),K]
  obtain ⟨F,hmapF⟩ : ∃ F : Nat → Nat, nextColumns q L=F := ⟨_,rfl⟩
  have hfa : Admissible K F := by
    have h := admissible_next q L ha
    rw [hw,hmapF] at h
    exact h
  have hK : 30<K := by dsimp [K]; omega
  have hc1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [h0]
    all_goals decide +kernel
  have hF0 : F 0=1 := by
    have h := next_column_overflow_outer q L ha.1 hmode
    rw [hc1,h0,hmapF] at h
    omega
  have hmodeF : carry F K=0 := outer_small_no_overflow F K hfa (by omega)
  have hwF : nextWidth F K=K := by simp only [nextWidth,hmodeF,if_pos]
  obtain ⟨U,hmapU⟩ : ∃ U : Nat → Nat, nextColumns F K=U := ⟨_,rfl⟩
  have hua : Admissible K U := by
    have h := admissible_next F K hfa
    rw [hwF,hmapU] at h
    exact h
  have hU0 : U 0≤3 := by
    rw [← hmapU]
    exact (fortyExitPrior% nongrowing_small_head) F K 1 hfa hmodeF (by omega) (by decide)
  have hmodeU : carry U K=0 := outer_small_no_overflow U K hua (by omega)
  have hwU : nextWidth U K=K := by simp only [nextWidth,hmodeU,if_pos]
  obtain ⟨T,hmapT⟩ : ∃ T : Nat → Nat, nextColumns U K=T := ⟨_,rfl⟩
  have hta : Admissible K T := by
    have h := admissible_next U K hua
    rw [hwU,hmapT] at h
    exact h
  have hT0 : T 0≤7 := by
    rw [← hmapT]
    exact (fortyExitPrior% nongrowing_small_head) U K 3 hua hmodeU hU0 (by decide)
  have hmodeT : carry T K=0 := outer_small_no_overflow T K hta (by omega)
  have hwT : nextWidth T K=K := by simp only [nextWidth,hmodeT,if_pos]
  obtain ⟨Z,hmapZ⟩ : ∃ Z : Nat → Nat, nextColumns T K=Z := ⟨_,rfl⟩
  have hza : Admissible K Z := by
    have h := admissible_next T K hta
    rw [hwT,hmapZ] at h
    exact h
  have h14 : q 14=18 := hblock 14 (by decide) (by decide)
  have h15 : q 15=18 := hblock 15 (by decide) (by decide)
  have h16 : q 16=18 := hblock 16 (by decide) (by decide)
  have h17 : q 17=18 := hblock 17 (by decide) (by decide)
  have h18 : q 18=18 := hblock 18 (by decide) (by decide)
  have h19 : q 19=18 := hblock 19 (by decide) (by decide)
  have h20 : q 20=18 := hblock 20 (by decide) (by decide)
  have hF1 : F 1=5 := by
    have z0 : carry q 0=0 := rfl
    have l0 := carry_bounded q L ha.2.2.1 0 (by omega)
    have l1 := carry_bounded q L ha.2.2.1 1 (by omega)
    have t1 : carry q 1=(q 0+carry q 0)/10 := rfl
    have r1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
    have r2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
    have r3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
    have r4 := carry_bounded q L ha.2.2.1 (L-4) (by omega)
    have b1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
    rw [show L-1-1=L-2 by omega] at b1
    have b2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
    rw [show L-1-2=L-3 by omega] at b2
    have b3 := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
    rw [show L-1-3=L-4 by omega] at b3
    have he := (eThreeSevenFolded% growing_emission) q L 1 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceSub,SevenColumn.lowDigit] at he
    omega
  have hF2 : F 2=9 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 2 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 2 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF3 : F 3=12 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 3 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 3 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF4 : F 4=9 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 4 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 4 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF13 : F 13=10 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 13 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 13 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF14 : F 14=15 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 14 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 14 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF15 : F 15=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 15 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 15 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF16 : F 16=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 16 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 16 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF17 : F 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 17 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 17 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF18 : F 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 18 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 18 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF19 : F 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 19 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 19 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF20 : F 20=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 20 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 20 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF21 : F 21=16 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 21 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 21 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF22 : F 22=11 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 22 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 22 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF23 : F 23=7 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 23 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 23 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF24 : F 24=5 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 24 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 24 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU13 : 1≤U 13 ∧ U 13≤2 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 13 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 13 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-13=K-14 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  have hU14 : U 14=12 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 14 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 14 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-14=K-15 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU15 : U 15=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 15 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 15 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-15=K-16 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU16 : U 16=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 16 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 16 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-16=K-17 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU17 : U 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 17 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 17 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-17=K-18 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU18 : U 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 18 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 18 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-18=K-19 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU19 : U 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 19 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 19 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-19=K-20 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU20 : U 20=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 20 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 20 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-20=K-21 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU21 : U 21=14 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 21 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 21 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-21=K-22 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU22 : U 22=3 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 22 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 22 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-22=K-23 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU23 : U 23=15 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 23 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 23 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-23=K-24 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU24 : 10≤U 24 ∧ U 24≤11 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 24 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 24 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-24=K-25 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  have hT13 : 3≤T 13 ∧ T 13≤6 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 13 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 13 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-13=K-14 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  have hT14 : T 14=5 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 14 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 14 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-14=K-15 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT15 : T 15=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 15 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 15 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-15=K-16 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT16 : T 16=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 16 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 16 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-16=K-17 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT17 : T 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 17 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 17 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-17=K-18 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT18 : T 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 18 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 18 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-18=K-19 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT19 : T 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 19 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 19 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-19=K-20 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT20 : T 20=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 20 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 20 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-20=K-21 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT21 : T 21=9 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 21 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 21 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-21=K-22 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT22 : T 22=8 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 22 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 22 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-22=K-23 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT23 : T 23=11 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 23 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 23 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-23=K-24 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT24 : 1≤T 24 ∧ T 24≤4 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 24 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 24 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-24=K-25 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  have hZ13 : Z 13≤13 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 13 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 13 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-13=K-14 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ14 : Z 14=11 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 14 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 14 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-14=K-15 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ15 : Z 15=17 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 15 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 15 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-15=K-16 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ16 : Z 16=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 16 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 16 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-16=K-17 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ17 : Z 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 17 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 17 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-17=K-18 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ18 : Z 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 18 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 18 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-18=K-19 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ19 : Z 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 19 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 19 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-19=K-20 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ20 : Z 20=17 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 20 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 20 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-20=K-21 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ21 : Z 21=9 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 21 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 21 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-21=K-22 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ22 : Z 22=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 22 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 22 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-22=K-23 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ23 : Z 23=2 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 23 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 23 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-23=K-24 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hFone : iterPairs F K 1=(K,U) := by
    change (nextWidth F K,nextColumns F K)=(K,U)
    rw [hwF,hmapU]
  have hFtwo : iterPairs F K 2=(K,T) := by
    change (nextWidth (iterPairs F K 1).2 (iterPairs F K 1).1,
      nextColumns (iterPairs F K 1).2 (iterPairs F K 1).1)=(K,T)
    rw [hFone]
    change (nextWidth U K,nextColumns U K)=(K,T)
    rw [hwU,hmapT]
  have hFthree : iterPairs F K 3=(K,Z) := by
    change (nextWidth (iterPairs F K 2).2 (iterPairs F K 2).1,
      nextColumns (iterPairs F K 2).2 (iterPairs F K 2).1)=(K,Z)
    rw [hFtwo]
    change (nextWidth T K,nextColumns T K)=(K,Z)
    rw [hwT,hmapZ]
  have hqone : iterPairs q L 1=(K,F) := by
    change (nextWidth q L,nextColumns q L)=(K,F)
    rw [hw,hmapF]
  have hfour : iterPairs q L 4=(K,Z) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 3) hqone
    exact ((doubleZeroFuturePrior% iterPairs_add) q L 1 3).symm.trans (h.trans hFthree)
  have hZ0 : Z 0=10 := by
    have h := ((thirtyFourPrior% three_nongrowing_front) F K hfa
      (by omega) hF0 hF1 hF2 hF3).2
    simpa only [hFthree] using h
  have hZ1 : Z 1=5 := by
    have h := ((twentySixPrior% three_nongrowing_second) F K hfa
      (by omega) hF0 hF1 hF2 hF3 hF4).2
    simpa only [hFthree] using h
  refine ⟨Z,hfour,hza,hZ0,hZ1,hZ13,hZ14,hZ15,?_,hZ20,hZ21,hZ22,hZ23⟩
  intro j hj hk
  have cases : j=16 ∨ j=17 ∨ j=18 ∨ j=19 := by omega
  rcases cases with h | h | h | h <;> subst j <;> assumption


private theorem middle_second_four
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 31<L)
    (h0 : q 0=10) (h1 : q 1=5) (h13 : q 13≤13)
    (h14 : q 14=11) (h15 : q 15=17)
    (hblock : ∀ j, 16≤j → j≤19 → q j=18)
    (h20 : q 20=17) (h21 : q 21=9) (h22 : q 22=18) (h23 : q 23=2) :
    ∃ Z : Nat → Nat, iterPairs q L 4=(L+1,Z) ∧ Admissible (L+1) Z ∧
      Z 0=10 ∧ (7≤Z 15 ∧ Z 15≤11) ∧ Z 16=7 ∧
      (∀ j, 17≤j → j≤19 → Z j=18) ∧ Z 20=6 ∧ Z 21=15 ∧ Z 22=9 := by
  let K := L+1
  have hmode : carry q L=1 :=
    OverflowNormalizationNine.outer_large_overflow q L ha (by omega)
  have hw : nextWidth q L=K := by
    simp only [nextWidth,hmode,if_neg (show (1:Nat)≠0 by decide),K]
  obtain ⟨F,hmapF⟩ : ∃ F : Nat → Nat, nextColumns q L=F := ⟨_,rfl⟩
  have hfa : Admissible K F := by
    have h := admissible_next q L ha
    rw [hw,hmapF] at h
    exact h
  have hK : 30<K := by dsimp [K]; omega
  have hc1 : carry q 1=1 := by
    change (q 0+0)/10=1
    rw [h0]
    all_goals decide +kernel
  have hF0 : F 0=1 := by
    have h := next_column_overflow_outer q L ha.1 hmode
    rw [hc1,h0,hmapF] at h
    omega
  have hmodeF : carry F K=0 := outer_small_no_overflow F K hfa (by omega)
  have hwF : nextWidth F K=K := by simp only [nextWidth,hmodeF,if_pos]
  obtain ⟨U,hmapU⟩ : ∃ U : Nat → Nat, nextColumns F K=U := ⟨_,rfl⟩
  have hua : Admissible K U := by
    have h := admissible_next F K hfa
    rw [hwF,hmapU] at h
    exact h
  have hU0 : U 0≤3 := by
    rw [← hmapU]
    exact (fortyExitPrior% nongrowing_small_head) F K 1 hfa hmodeF (by omega) (by decide)
  have hmodeU : carry U K=0 := outer_small_no_overflow U K hua (by omega)
  have hwU : nextWidth U K=K := by simp only [nextWidth,hmodeU,if_pos]
  obtain ⟨T,hmapT⟩ : ∃ T : Nat → Nat, nextColumns U K=T := ⟨_,rfl⟩
  have hta : Admissible K T := by
    have h := admissible_next U K hua
    rw [hwU,hmapT] at h
    exact h
  have hT0 : T 0≤7 := by
    rw [← hmapT]
    exact (fortyExitPrior% nongrowing_small_head) U K 3 hua hmodeU hU0 (by decide)
  have hmodeT : carry T K=0 := outer_small_no_overflow T K hta (by omega)
  have hwT : nextWidth T K=K := by simp only [nextWidth,hmodeT,if_pos]
  obtain ⟨Z,hmapZ⟩ : ∃ Z : Nat → Nat, nextColumns T K=Z := ⟨_,rfl⟩
  have hza : Admissible K Z := by
    have h := admissible_next T K hta
    rw [hwT,hmapZ] at h
    exact h
  have h16 : q 16=18 := hblock 16 (by decide) (by decide)
  have h17 : q 17=18 := hblock 17 (by decide) (by decide)
  have h18 : q 18=18 := hblock 18 (by decide) (by decide)
  have h19 : q 19=18 := hblock 19 (by decide) (by decide)
  have hF1 : F 1=6 := by
    have z0 : carry q 0=0 := rfl
    have l0 := carry_bounded q L ha.2.2.1 0 (by omega)
    have l1 := carry_bounded q L ha.2.2.1 1 (by omega)
    have t1 : carry q 1=(q 0+carry q 0)/10 := rfl
    have r1 := carry_bounded q L ha.2.2.1 (L-1) (by omega)
    have r2 := carry_bounded q L ha.2.2.1 (L-2) (by omega)
    have r3 := carry_bounded q L ha.2.2.1 (L-3) (by omega)
    have r4 := carry_bounded q L ha.2.2.1 (L-4) (by omega)
    have b1 := (folded_carry_transition q L 1 (by omega) ha.2.2.2.1).2
    rw [show L-1-1=L-2 by omega] at b1
    have b2 := (folded_carry_transition q L 2 (by omega) ha.2.2.2.1).2
    rw [show L-1-2=L-3 by omega] at b2
    have b3 := (folded_carry_transition q L 3 (by omega) ha.2.2.2.1).2
    rw [show L-1-3=L-4 by omega] at b3
    have he := (eThreeSevenFolded% growing_emission) q L 1 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceSub,SevenColumn.lowDigit] at he
    omega
  have hF14 : F 14≤10 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 14 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 14 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    have hr14 : carry q (L-14)=1 := by omega
    rw [h14,hr14] at he
    by_cases h13small : q 13≤8
    · have hf14 : carry q 14=0 := by omega
      rw [hf14] at he
      omega
    · by_cases h13nine : q 13=9
      · rw [h13nine] at he
        omega
      · have hf14 : carry q 14=1 := by omega
        rw [hf14] at he
        omega
  have hF15 : F 15=10 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 15 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 15 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF16 : F 16=17 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 16 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 16 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF17 : F 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 17 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 17 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF18 : F 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 18 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 18 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF19 : F 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 19 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 19 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF20 : F 20=17 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 20 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 20 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF21 : F 21=8 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 21 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 21 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF22 : F 22=9 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 22 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 22 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hF23 : F 23=11 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) q L 23 ha (by decide) (by omega)
    have he := (eThreeSevenFolded% growing_emission) q L 23 ha (by omega) (by decide) hmode
    rw [hmapF] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU15 : 1≤U 15 ∧ U 15≤2 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 15 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 15 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-15=K-16 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  have hU16 : U 16=16 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 16 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 16 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-16=K-17 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU17 : U 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 17 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 17 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-17=K-18 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU18 : U 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 18 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 18 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-18=K-19 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU19 : U 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 19 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 19 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-19=K-20 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU20 : U 20=15 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 20 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 20 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-20=K-21 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU21 : U 21=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 21 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 21 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-21=K-22 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU22 : U 22=9 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 22 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 22 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-22=K-23 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hU23 : 2≤U 23 ∧ U 23≤3 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 23 hfa (by decide) (by omega)
    have he := folded_emission_no_overflow F K 23 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he
    rw [show K-1-23=K-24 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  have hU14when : U 15=2 → U 14≤2 := by
    intro hu15
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) F K 14 hfa (by decide) (by omega)
    have t15 : carry F 15=(F 14+carry F 14)/10 := rfl
    have he14 := folded_emission_no_overflow F K 14 (by omega) hfa.2.2.2.1 hmodeF
    have he15 := folded_emission_no_overflow F K 15 (by omega) hfa.2.2.2.1 hmodeF
    rw [hmapU] at he14 he15
    rw [show K-1-14=K-15 by omega] at he14
    rw [show K-1-15=K-16 by omega] at he15
    simp only [Nat.reduceAdd,Nat.reduceSub] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2
    omega
  have hT15 : 3≤T 15 ∧ T 15≤6 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 15 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 15 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-15=K-16 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  have hT16 : T 16=13 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 16 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 16 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-16=K-17 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT17 : T 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 17 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 17 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-17=K-18 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT18 : T 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 18 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 18 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-18=K-19 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT19 : T 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 19 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 19 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-19=K-20 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT20 : T 20=12 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 20 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 20 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-20=K-21 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT21 : T 21=17 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 21 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 21 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-21=K-22 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT22 : T 22=9 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 22 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 22 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-22=K-23 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hT23 : 5≤T 23 ∧ T 23≤8 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) U K 23 hua (by decide) (by omega)
    have he := folded_emission_no_overflow U K 23 (by omega) hua.2.2.2.1 hmodeU
    rw [hmapT] at he
    rw [show K-1-23=K-24 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    constructor <;> omega
  have hT15one : U 15=1 → T 15≤4 := by
    intro hu15
    have hT15 : T 15≤4 := by
      obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
        (doubleZeroFourPrior% local_carry_window) U K 15 hua (by decide) (by omega)
      have he := folded_emission_no_overflow U K 15 (by omega) hua.2.2.2.1 hmodeU
      rw [hmapT] at he
      rw [show K-1-15=K-16 by omega] at he
      simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
      omega
    exact hT15
  have hT15two : U 15=2 → T 15=5 ∧ T 14≤5 := by
    intro hu15
    have hu14 := hU14when hu15
    have hT15 : T 15=5 := by
      obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
        (doubleZeroFourPrior% local_carry_window) U K 15 hua (by decide) (by omega)
      have he := folded_emission_no_overflow U K 15 (by omega) hua.2.2.2.1 hmodeU
      rw [hmapT] at he
      rw [show K-1-15=K-16 by omega] at he
      simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
      omega
    have hT14 : T 14≤5 := by
      obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
        (doubleZeroFourPrior% local_carry_window) U K 14 hua (by decide) (by omega)
      have he := folded_emission_no_overflow U K 14 (by omega) hua.2.2.2.1 hmodeU
      rw [hmapT] at he
      rw [show K-1-14=K-15 by omega] at he
      simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
      omega
    exact ⟨hT15,hT14⟩
  have hZ15 : 7≤Z 15 ∧ Z 15≤11 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 15 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 15 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-15=K-16 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2
    by_cases hu15 : U 15=1
    · have ht15 := hT15one hu15
      constructor <;> omega
    · have hu2 : U 15=2 := by omega
      obtain ⟨ht15,ht14⟩ := hT15two hu2
      constructor <;> omega
  have hZ16 : Z 16=7 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 16 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 16 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-16=K-17 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ17 : Z 17=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 17 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 17 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-17=K-18 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ18 : Z 18=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 18 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 18 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-18=K-19 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ19 : Z 19=18 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 19 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 19 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-19=K-20 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ20 : Z 20=6 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 20 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 20 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-20=K-21 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ21 : Z 21=15 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 21 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 21 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-21=K-22 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hZ22 : Z 22=9 := by
    obtain ⟨l0,l1,l2,r0,r1,r2,r3,t1,t2,b0,b1,b2⟩ :=
      (doubleZeroFourPrior% local_carry_window) T K 22 hta (by decide) (by omega)
    have he := folded_emission_no_overflow T K 22 (by omega) hta.2.2.2.1 hmodeT
    rw [hmapZ] at he
    rw [show K-1-22=K-23 by omega] at he
    simp only [Nat.reduceAdd,Nat.reduceSub,SevenColumn.lowDigit] at l0 l1 l2 r0 r1 r2 r3 t1 t2 b0 b1 b2 he
    omega
  have hFone : iterPairs F K 1=(K,U) := by
    change (nextWidth F K,nextColumns F K)=(K,U)
    rw [hwF,hmapU]
  have hFtwo : iterPairs F K 2=(K,T) := by
    change (nextWidth (iterPairs F K 1).2 (iterPairs F K 1).1,
      nextColumns (iterPairs F K 1).2 (iterPairs F K 1).1)=(K,T)
    rw [hFone]
    change (nextWidth U K,nextColumns U K)=(K,T)
    rw [hwU,hmapT]
  have hFthree : iterPairs F K 3=(K,Z) := by
    change (nextWidth (iterPairs F K 2).2 (iterPairs F K 2).1,
      nextColumns (iterPairs F K 2).2 (iterPairs F K 2).1)=(K,Z)
    rw [hFtwo]
    change (nextWidth T K,nextColumns T K)=(K,Z)
    rw [hwT,hmapZ]
  have hqone : iterPairs q L 1=(K,F) := by
    change (nextWidth q L,nextColumns q L)=(K,F)
    rw [hw,hmapF]
  have hfour : iterPairs q L 4=(K,Z) := by
    have h := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 3) hqone
    exact ((doubleZeroFuturePrior% iterPairs_add) q L 1 3).symm.trans (h.trans hFthree)
  have hZ0 : Z 0=10 := by
    have h := ((twentySixPrior% one_six_three_head) F K hfa (by omega) hF0 hF1).2
    simpa only [hFthree] using h
  refine ⟨Z,hfour,hza,hZ0,hZ15,hZ16,?_,hZ20,hZ21,hZ22⟩
  intro j hj hk
  have cases : j=17 ∨ j=18 ∨ j=19 := by omega
  rcases cases with h | h | h <;> subst j <;> assumption


theorem double_zero_middle_eight
    (q : Nat → Nat) (L : Nat) (ha : Admissible L q) (hL : 30<L)
    (h0 : q 0=10) (h1 : q 1=4) (h2 : q 2=14) (h3 : q 3=16) (h4 : q 4=11)
    (h12 : q 12=13) (h13 : q 13=15)
    (hblock : ∀ j, 14≤j → j≤20 → q j=18)
    (h21 : q 21=16) (h22 : q 22=13) (h23 : q 23=12) (h24 : q 24=11) :
    ∃ X : Nat → Nat, iterPairs q L 8=(L+2,X) ∧ Admissible (L+2) X ∧
      X 0=10 ∧ (7≤X 15 ∧ X 15≤11) ∧ X 16=7 ∧
      (∀ j, 17≤j → j≤19 → X j=18) ∧ X 20=6 ∧ X 21=15 ∧ X 22=9 := by
  obtain ⟨Z,hZiter,hza,hZ0,hZ1,hZ13,hZ14,hZ15,hZblock,hZ20,hZ21,hZ22,hZ23⟩ :=
    middle_first_four q L ha hL h0 h1 h2 h3 h4 h12 h13 hblock h21 h22 h23 h24
  obtain ⟨X,hXiter,hxa,hX0,hX15,hX16,hXblock,hX20,hX21,hX22⟩ :=
    middle_second_four Z (L+1) hza (by omega)
      hZ0 hZ1 hZ13 hZ14 hZ15 hZblock hZ20 hZ21 hZ22 hZ23
  have hadd : (L+1)+1=L+2 := by omega
  rw [hadd] at hXiter hxa
  have he := congrArg (fun z : Nat × (Nat → Nat) => iterPairs z.2 z.1 4) hZiter
  have h8 : iterPairs q L 8=(L+2,X) :=
    ((doubleZeroFuturePrior% iterPairs_add) q L 4 4).symm.trans (he.trans hXiter)
  exact ⟨X,h8,hxa,hX0,hX15,hX16,hXblock,hX20,hX21,hX22⟩

#print axioms Actual196OriginalDoubleZeroMiddleEight.double_zero_middle_eight

end Actual196OriginalDoubleZeroMiddleEight
