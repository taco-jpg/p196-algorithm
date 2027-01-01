import P196.Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts

open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open SevenColumnProjection
open Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts
open Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingTail

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_lower_fifth_high_fourth_upper_fifth_growing_fifth_ports_actual
example
    (t L b : Nat) (d : Nat → Nat)
    (old : LowerFifthHighFourthUpperFifthGrowingTailActualHistory t L b d) :
    LowerFifthHighFourthUpperFifthGrowingFifthPortActualHistory t L b d := by
  exact @Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_lower_fifth_high_fourth_upper_fifth_growing_fifth_ports_actual
    t L b d old
#print axioms Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_lower_fifth_high_fourth_upper_fifth_growing_fifth_ports_actual

#check @Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_four_fifth_even_high_fourth_upper_fifth_growing_fifth_ports_actual
example
    (t L b : Nat) (d : Nat → Nat)
    (old : FourFifthEvenHighFourthUpperFifthGrowingTailActualHistory t L b d) :
    FourFifthEvenHighFourthUpperFifthGrowingFifthPortActualHistory t L b d := by
  exact @Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_four_fifth_even_high_fourth_upper_fifth_growing_fifth_ports_actual
    t L b d old
#print axioms Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_four_fifth_even_high_fourth_upper_fifth_growing_fifth_ports_actual

#check @Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_selected_seventh_high_fourth_upper_fifth_growing_fifth_ports_ancestors
example
    (t L n : Nat) (r : Nat → Nat)
    (old : SelectedSeventhHighFourthUpperFifthGrowingTailActualAncestors t L n r) :
    SelectedSeventhHighFourthUpperFifthGrowingFifthPortActualAncestors t L n r := by
  exact @Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_selected_seventh_high_fourth_upper_fifth_growing_fifth_ports_ancestors
    t L n r old
#print axioms Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_selected_seventh_high_fourth_upper_fifth_growing_fifth_ports_ancestors

#check @Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_fifteen_selected_high_fourth_upper_fifth_growing_fifth_ports_actual
example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (old : FifteenSelectedHighFourthUpperFifthGrowingTailActualHistory t tI L N M V K0 W0 v i h g f e a p c s) :
    FifteenSelectedHighFourthUpperFifthGrowingFifthPortActualHistory t tI L N M V K0 W0 v i h g f e a p c s := by
  exact @Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_fifteen_selected_high_fourth_upper_fifth_growing_fifth_ports_actual
    t tI L N M V K0 W0 v i h g f e a p c s old
#print axioms Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_fifteen_selected_high_fourth_upper_fifth_growing_fifth_ports_actual

#check @Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_first_growing_fifteen_selected_high_fourth_upper_fifth_growing_fifth_ports
example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (old : FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingTailHistory t L N M V v e a p c) :
    FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPortHistory t L N M V v e a p c := by
  exact @Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_first_growing_fifteen_selected_high_fourth_upper_fifth_growing_fifth_ports
    t L N M V v e a p c old
#print axioms Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_first_growing_fifteen_selected_high_fourth_upper_fifth_growing_fifth_ports


#check @Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_lower_fifth_high_fourth_upper_fifth_growing_fifth_ports_actual
#check @Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_four_fifth_even_high_fourth_upper_fifth_growing_fifth_ports_actual
#check @Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_selected_seventh_high_fourth_upper_fifth_growing_fifth_ports_ancestors
#check @Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_fifteen_selected_high_fourth_upper_fifth_growing_fifth_ports_actual
#check @Actual196FirstGrowingFifteenSelectedHighFourthUpperFifthGrowingFifthPorts.refine_first_growing_fifteen_selected_high_fourth_upper_fifth_growing_fifth_ports
