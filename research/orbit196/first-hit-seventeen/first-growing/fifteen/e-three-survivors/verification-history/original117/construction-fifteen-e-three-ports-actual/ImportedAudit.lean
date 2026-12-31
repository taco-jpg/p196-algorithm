import P196.Actual196FirstGrowingFifteenEThreePortsActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196C2BOneJZeroFirstGrowingEighthActual
open Actual196C2BOneJZeroPositiveEarlierActual
open Actual196FirstGrowingFifteenTwoMapCoupling
open Actual196FirstGrowingFifteenIncomingHistory
open Actual196FirstGrowingFifteenHeadEighteenIncoming
open Actual196FirstGrowingFifteenRemainingCoupling
open Actual196FirstGrowingFifteenRemainingActual
open Actual196FirstGrowingFifteenEThreePortsCoupling
open Actual196FirstGrowingFifteenEThreePortsActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example : ∀ (t L N M V K W v : Nat) (e a p c s I H G F : Nat → Nat)
    (_actual : FirstGrowingActualFrame t L N M V v e a p c)
    (_hs : FifteenRemainingTerminalFrame L N M V v I H G F
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (_original : OriginalFifthActualSuccessorHistory t K W s), columnSum e L 6=3 ∧
      ((I 7=10 ∧ DecimalDigits.carry I (L-8)=1) ∨
       (I 7=11 ∧ DecimalDigits.carry I (L-8)=0)) :=
  @Actual196FirstGrowingFifteenEThreePortsActual.fifteen_e_three_actual_reverse_cases

#check @Actual196FirstGrowingFifteenEThreePortsActual.fifteen_e_three_actual_reverse_cases
#print axioms Actual196FirstGrowingFifteenEThreePortsActual.fifteen_e_three_actual_reverse_cases

example : ∀ (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (_actual : FirstGrowingActualFrame t L N M V v e a p c)
    (_hs : FifteenRemainingTerminalFrame L N M V v
      (columnSum i L) (columnSum h L) (columnSum g L) (columnSum f L)
      (columnSum e L) (columnSum a N) (columnSum p M) (columnSum c V))
    (_incoming : FifteenIncomingHistory tI L i)
    (_original : OriginalFifthActualSuccessorHistory t K0 W0 s), FifteenEThreeActualIncomingHistory t tI L N M V K0 W0 v i h g f e a p c s :=
  @Actual196FirstGrowingFifteenEThreePortsActual.refine_fifteen_e_three_actual_incoming

#check @Actual196FirstGrowingFifteenEThreePortsActual.refine_fifteen_e_three_actual_incoming
#print axioms Actual196FirstGrowingFifteenEThreePortsActual.refine_fifteen_e_three_actual_incoming

example : ∀ (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (_history : FifteenEThreeActualIncomingHistory t tI L N M V K0 W0 v i h g f e a p c s), FirstGrowingActualFrame t L N M V v e a p c ∧
      OriginalFifthActualSuccessorHistory t K0 W0 s ∧ FifteenIncomingHistory tI L i :=
  @Actual196FirstGrowingFifteenEThreePortsActual.fifteen_e_three_actual_incoming_preserves

#check @Actual196FirstGrowingFifteenEThreePortsActual.fifteen_e_three_actual_incoming_preserves
#print axioms Actual196FirstGrowingFifteenEThreePortsActual.fifteen_e_three_actual_incoming_preserves

#check @Actual196FirstGrowingFifteenEThreePortsActual.fifteen_e_three_actual_reverse_cases
#check @Actual196FirstGrowingFifteenEThreePortsActual.refine_fifteen_e_three_actual_incoming
#check @Actual196FirstGrowingFifteenEThreePortsActual.fifteen_e_three_actual_incoming_preserves
