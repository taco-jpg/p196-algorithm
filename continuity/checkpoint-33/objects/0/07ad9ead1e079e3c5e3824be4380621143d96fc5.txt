import P196.Actual196FirstGrowingFifteenEThreePortsOriginal

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196C2BOneJZeroCaseOneGrowingHistory
open Actual196C2BOneJZeroFirstGrowingEighthCoupling
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196FirstGrowingFifteenOriginalAttachment
open Actual196FirstGrowingFifteenETwoOriginalAttachment
open Actual196FirstGrowingFifteenETwoHeadTailOriginal
open Actual196FirstGrowingFifteenETwoTenthOriginal
open Actual196FirstGrowingFifteenRemainingCoupling
open Actual196FirstGrowingFifteenRemainingOriginal
open Actual196FirstGrowingFifteenEThreePortsActual
open Actual196FirstGrowingFifteenEThreePortsOriginal

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_history : FirstGrowingFifteenRemainingHistory t L N M V v e a p c), FirstGrowingFifteenEThreePortsHistory t L N M V v e a p c :=
  @Actual196FirstGrowingFifteenEThreePortsOriginal.refine_first_growing_fifteen_e_three_ports

#check @Actual196FirstGrowingFifteenEThreePortsOriginal.refine_first_growing_fifteen_e_three_ports
#print axioms Actual196FirstGrowingFifteenEThreePortsOriginal.refine_first_growing_fifteen_e_three_ports

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_history : FirstGrowingFifteenAttachedHistory t L N M V v e a p c), FirstGrowingFifteenEThreePortsHistory t L N M V v e a p c :=
  @Actual196FirstGrowingFifteenEThreePortsOriginal.refine_first_growing_fifteen_e_three_ports_from_original

#check @Actual196FirstGrowingFifteenEThreePortsOriginal.refine_first_growing_fifteen_e_three_ports_from_original
#print axioms Actual196FirstGrowingFifteenEThreePortsOriginal.refine_first_growing_fifteen_e_three_ports_from_original

example : ∀ (t L N M V v : Nat) (e a p c : Nat → Nat)
    (_history : FirstGrowingFifteenEThreePortsHistory t L N M V v e a p c), FirstGrowingFifteenRemainingHistory t L N M V v e a p c :=
  @Actual196FirstGrowingFifteenEThreePortsOriginal.first_growing_fifteen_e_three_ports_preserves

#check @Actual196FirstGrowingFifteenEThreePortsOriginal.first_growing_fifteen_e_three_ports_preserves
#print axioms Actual196FirstGrowingFifteenEThreePortsOriginal.first_growing_fifteen_e_three_ports_preserves

#check @Actual196FirstGrowingFifteenEThreePortsOriginal.refine_first_growing_fifteen_e_three_ports
#check @Actual196FirstGrowingFifteenEThreePortsOriginal.refine_first_growing_fifteen_e_three_ports_from_original
#check @Actual196FirstGrowingFifteenEThreePortsOriginal.first_growing_fifteen_e_three_ports_preserves
