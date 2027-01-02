import Lean
import P196.CapActualOriginalSeventeenNineSeedScalar
import P196.CapActualOriginalSeventeenNineSeedPrefix

/-! Extract the SAME physical boundary equations, then apply the opaque
scalar theorem. No arithmetic case analysis runs in the frame context. -/
namespace CapActualOriginalSeventeenNineSeedBoundary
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

theorem seventeen_nine_boundary
    (V W : Nat) (C B D R S : Nat → Nat)
    (frame : OriginalJZeroSuccessorFrame V W C B D R S)
    (hV : 25<V)
    (hC21 : C 21=18) (hB21 : B 21=18) (hD21 : D 21=18) (hR21 : R 21=18)
    (hB22 : 10≤B 22) (hD22 : 10≤D 22)
    (h22 : C 22=17) (h23 : C 23=9) (h24 : C 24≤9) :
    (S 22=14 ∧ 6≤S 23 ∧ S 23≤7) ∨
    (S 22=12 ∧ 12≤S 23 ∧ S 23≤13) ∨
    (S 22=13 ∧ S 23=4) ∨ (S 22=16 ∧ 10≤S 23 ∧ S 23≤11) := by
  have i21 : 21<V := by omega
  have i22 : 22<V := by omega
  have i23 : 23<V := by omega
  have i24 : 24<V := by omega
  have out22 : 22<W := by have hw := frame.width_RS; omega
  have out23 : 23<W := by have hw := frame.width_RS; omega
  have rev22 : V-1-22=V-23 := by omega
  have rev23 : V-1-23=V-24 := by omega
  have rev24 : V-1-24=V-25 := by omega
  have bound23 : V-23≤V := by omega
  have bound24 : V-24≤V := by omega
  have bound25 : V-25≤V := by omega
  have cBack24 : carry C (V-24)<2 := by
    have h := carry_bounded C V frame.admissible_C.2.2.1 (V-24) bound24
    omega
  have cBack25 : carry C (V-25)<2 := by
    have h := carry_bounded C V frame.admissible_C.2.2.1 (V-25) bound25
    omega
  have bBack24 : carry B (V-24)<2 := by
    have h := carry_bounded B V frame.admissible_B.2.2.1 (V-24) bound24
    omega
  have bBack25 : carry B (V-25)<2 := by
    have h := carry_bounded B V frame.admissible_B.2.2.1 (V-25) bound25
    omega
  have dBack24 : carry D (V-24)<2 := by
    have h := carry_bounded D V frame.admissible_D.2.2.1 (V-24) bound24
    omega
  have rBack23 : carry R (V-23)<2 := by
    have h := carry_bounded R V frame.admissible_R.2.2.1 (V-23) bound23
    omega
  have rBack24 : carry R (V-24)<2 := by
    have h := carry_bounded R V frame.admissible_R.2.2.1 (V-24) bound24
    omega
  have hCl22 : carry C 22=1 := by
    have h := (fortyExitPrior% high_forward_carry) C V 21 frame.admissible_C
      i21 (by rw [hC21]; decide)
    simpa only [Nat.reduceAdd] using h
  have hCl23 : carry C 23=1 := by
    have h := (fortyExitPrior% high_forward_carry) C V 22 frame.admissible_C
      i22 (by rw [h22]; decide)
    simpa only [Nat.reduceAdd] using h
  have hCl24 : carry C 24=1 := by
    change (C 23+carry C 23)/10=1
    rw [h23,hCl23]
    all_goals decide +kernel
  have hBl22 : carry B 22=1 := by
    have h := (fortyExitPrior% high_forward_carry) B V 21 frame.admissible_B
      i21 (by rw [hB21]; decide)
    simpa only [Nat.reduceAdd] using h
  have hBl23 : carry B 23=1 := by
    have h := (fortyExitPrior% high_forward_carry) B V 22 frame.admissible_B i22 hB22
    simpa only [Nat.reduceAdd] using h
  have hDl22 : carry D 22=1 := by
    have h := (fortyExitPrior% high_forward_carry) D V 21 frame.admissible_D
      i21 (by rw [hD21]; decide)
    simpa only [Nat.reduceAdd] using h
  have hDl23 : carry D 23=1 := by
    have h := (fortyExitPrior% high_forward_carry) D V 22 frame.admissible_D i22 hD22
    simpa only [Nat.reduceAdd] using h
  have hRl22 : carry R 22=1 := by
    have h := (fortyExitPrior% high_forward_carry) R V 21 frame.admissible_R
      i21 (by rw [hR21]; decide)
    simpa only [Nat.reduceAdd] using h
  have rForward23 : carry R 23=(R 22+1)/10 := by
    change (R 22+carry R 22)/10=(R 22+1)/10
    rw [hRl22]
  have cReverse23 := (folded_carry_transition C V 23 i23 frame.admissible_C.2.2.2.1).2
  rw [rev23,h23] at cReverse23
  have cReverse24 := (folded_carry_transition C V 24 i24 frame.admissible_C.2.2.2.1).2
  rw [rev24] at cReverse24
  have c22 := folded_emission_no_overflow C V 22 i22
    frame.admissible_C.2.2.2.1 frame.mode_C
  rw [frame.map_CB 22 i22,h22,hCl22,rev22] at c22
  have c23 := folded_emission_no_overflow C V 23 i23
    frame.admissible_C.2.2.2.1 frame.mode_C
  rw [frame.map_CB 23 i23,h23,hCl23,rev23] at c23
  have c24 := folded_emission_no_overflow C V 24 i24
    frame.admissible_C.2.2.2.1 frame.mode_C
  rw [frame.map_CB 24 i24,hCl24,rev24] at c24
  have bReverse23 := (folded_carry_transition B V 23 i23 frame.admissible_B.2.2.2.1).2
  rw [rev23] at bReverse23
  have bReverse24 := (folded_carry_transition B V 24 i24 frame.admissible_B.2.2.2.1).2
  rw [rev24] at bReverse24
  have b22 := folded_emission_no_overflow B V 22 i22
    frame.admissible_B.2.2.2.1 frame.mode_B
  rw [frame.map_BD 22 i22,hBl22,rev22] at b22
  have b23 := folded_emission_no_overflow B V 23 i23
    frame.admissible_B.2.2.2.1 frame.mode_B
  rw [frame.map_BD 23 i23,hBl23,rev23] at b23
  have dReverse23 := (folded_carry_transition D V 23 i23 frame.admissible_D.2.2.2.1).2
  rw [rev23] at dReverse23
  have d22 := folded_emission_no_overflow D V 22 i22
    frame.admissible_D.2.2.2.1 frame.mode_D
  rw [frame.map_DR 22 i22,hDl22,rev22] at d22
  have d23 := folded_emission_no_overflow D V 23 i23
    frame.admissible_D.2.2.2.1 frame.mode_D
  rw [frame.map_DR 23 i23,hDl23,rev23] at d23
  have rReverse22 := (folded_carry_transition R V 22 i22 frame.admissible_R.2.2.2.1).2
  rw [rev22] at rReverse22
  have rReverse23 := (folded_carry_transition R V 23 i23 frame.admissible_R.2.2.2.1).2
  rw [rev23] at rReverse23
  have r22 := (eThreeSevenFolded% growing_emission) R V 22 frame.admissible_R
    i22 (by decide) frame.mode_R
  rw [frame.map_RS 22 out22,hRl22] at r22
  simp only [Nat.reduceSub,hR21,SevenColumn.lowDigit] at r22
  have r23 := (eThreeSevenFolded% growing_emission) R V 23 frame.admissible_R
    i23 (by decide) frame.mode_R
  rw [frame.map_RS 23 out23] at r23
  simp only [Nat.reduceSub,SevenColumn.lowDigit] at r23
  exact CapActualOriginalSeventeenNineSeedScalar.seventeen_nine_scalar_rows
    (C 24) (carry C (V-23)) (carry C (V-24)) (carry C (V-25))
    (B 22) (B 23) (B 24) (carry B (V-23)) (carry B (V-24)) (carry B (V-25))
    (D 22) (D 23) (carry D (V-23)) (carry D (V-24))
    (R 22) (R 23) (carry R (V-22)) (carry R (V-23)) (carry R (V-24))
    (carry R 23) (S 22) (S 23)
    h24 cBack24 cBack25 cReverse23 cReverse24 c22 c23 c24
    bBack24 bBack25 bReverse23 bReverse24 b22 b23 dBack24 dReverse23
    d22 d23 rBack23 rBack24 rReverse22 rReverse23 rForward23 r22 r23

#print axioms CapActualOriginalSeventeenNineSeedBoundary.seventeen_nine_boundary
end CapActualOriginalSeventeenNineSeedBoundary
