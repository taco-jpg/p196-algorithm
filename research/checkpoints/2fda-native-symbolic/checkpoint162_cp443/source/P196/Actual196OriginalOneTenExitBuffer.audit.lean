import P196.Actual196OriginalOneTenExitBuffer

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenEThreeSevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenCoupling
open Actual196FirstGrowingFifteenEThreeTwelveSevenElevenActual
open Actual196FirstGrowingFifteenEThreeTwelveSevenTwelfth
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunTwelveContact
open Actual196OneGrowthFirstHitNine
open Actual196OneGrowthFirstHitWord

open OverflowCarryNormalization CarryHistory
open SevenColumnKernel.PalindromeBridge
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneSameCOriginalSuccessor
open Actual196FirstGrowingFifteenEThreeTwelveFourteenRefinement
open Actual196FirstGrowingFifteenEThreeTwelveFourteenTenNineRunParity
open CapActualFirstHitNineRunLengthBound

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

example
    (E A P C : Nat → Nat) (L N M V : Nat)
    (haE : Admissible L E) (haA : Admissible N A) (haP : Admissible M P)
    (hEA : L+1=N) (hAP : N+1=M) (hPC : M+1=V)
    (hmE : carry E L=1) (hmA : carry A N=1) (hmP : carry P M=1)
    (mapEA : ∀ j, j<N → nextColumns E L j=A j)
    (mapAP : ∀ j, j<M → nextColumns A N j=P j)
    (mapPC : ∀ j, j<V → nextColumns P M j=C j)
    (hL : 26<L) (hA12 : A 12=18) (hP12 : P 12=18) (hC12 : C 12=18)
    (h9 : ∀ j, 12≤j → j<22 → E j=9)
    (h22 : E 22=3) (h23 : E 23=16) (h24 : E 24=1 ∨ E 24=10) :
    (∀ j, 12≤j → j<22 → C j=18) ∧
    C 22=12 ∧ C 23=7 ∧ P 24=9 ∧ 8≤P 25 ∧
    C 24=13+carry P (M-25) ∧ (C 24=13 → 17≤C 25) ∧
    (C 24=14 → C 25≤9) := by
  exact Actual196OriginalOneTenExitBuffer.one_ten_exit_buffer
    E A P C L N M V haE haA haP hEA hAP hPC hmE hmA hmP mapEA mapAP mapPC hL hA12 hP12 hC12 h9 h22 h23 h24

#print axioms Actual196OriginalOneTenExitBuffer.one_ten_exit_buffer
