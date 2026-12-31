import P196.Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open Actual196FirstGrowingFifteenEThreeEightTwelveIncomingCoupling
open Actual196FirstGrowingFifteenEThreeTwelvePositiveActual
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsCoupling
open Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelvePositiveActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeTwelveFivePortsActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  exact Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual.refine_fifteen_e_three_twelve_five_ports_actual t tI L N M V K0 W0 v i h g f e a p c s history

example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (history : FifteenEThreeTwelveFivePortsActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s) :
    FifteenEThreeTwelvePositiveActualHistory t tI L N M V K0 W0 v
      i h g f e a p c s := by
  exact Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual.fifteen_e_three_twelve_five_ports_actual_preserves t tI L N M V K0 W0 v i h g f e a p c s history

#print Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual.refine_fifteen_e_three_twelve_five_ports_actual
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual.refine_fifteen_e_three_twelve_five_ports_actual
#check @Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual.refine_fifteen_e_three_twelve_five_ports_actual
#print Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual.fifteen_e_three_twelve_five_ports_actual_preserves
#print axioms Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual.fifteen_e_three_twelve_five_ports_actual_preserves
#check @Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual.fifteen_e_three_twelve_five_ports_actual_preserves

#check @Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual.refine_fifteen_e_three_twelve_five_ports_actual
#check @Actual196FirstGrowingFifteenEThreeTwelveFivePortsActual.fifteen_e_three_twelve_five_ports_actual_preserves
