import P196.Actual196FirstGrowingFifteenSelectedThreeFamily
open Lychrel196 DecimalDigits SevenColumnProjection
open Actual196FirstGrowingFifteenSelectedSeventhAncestor
open Actual196FirstGrowingFifteenSelectedSeventhActual
open Actual196FirstGrowingFifteenSelectedSeventhOriginal
open Actual196FirstGrowingFifteenSelectedThreeFamily

set_option autoImplicit false
set_option Elab.async false
set_option pp.deepTerms true
set_option pp.maxSteps 1000000

#check @Actual196FirstGrowingFifteenSelectedThreeFamily.refine_selected_seventh_three_family_ancestors
example
    (t L n : Nat) (r : Nat → Nat)
    (old : SelectedSeventhActualAncestors t L n r) :
    SelectedSeventhThreeFamilyActualAncestors t L n r :=
  Actual196FirstGrowingFifteenSelectedThreeFamily.refine_selected_seventh_three_family_ancestors t L n r old
#print axioms Actual196FirstGrowingFifteenSelectedThreeFamily.refine_selected_seventh_three_family_ancestors

#check @Actual196FirstGrowingFifteenSelectedThreeFamily.refine_fifteen_selected_three_family_actual
example
    (t tI L N M V K0 W0 v : Nat) (i h g f e a p c s : Nat → Nat)
    (old : FifteenSelectedSeventhActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s) :
    FifteenSelectedThreeFamilyActualHistory
      t tI L N M V K0 W0 v i h g f e a p c s :=
  Actual196FirstGrowingFifteenSelectedThreeFamily.refine_fifteen_selected_three_family_actual
    t tI L N M V K0 W0 v i h g f e a p c s old
#print axioms Actual196FirstGrowingFifteenSelectedThreeFamily.refine_fifteen_selected_three_family_actual

#check @Actual196FirstGrowingFifteenSelectedThreeFamily.refine_first_growing_fifteen_selected_three_family
example
    (t L N M V v : Nat) (e a p c : Nat → Nat)
    (old : FirstGrowingFifteenSelectedSeventhHistory t L N M V v e a p c) :
    FirstGrowingFifteenSelectedThreeFamilyHistory t L N M V v e a p c :=
  Actual196FirstGrowingFifteenSelectedThreeFamily.refine_first_growing_fifteen_selected_three_family
    t L N M V v e a p c old
#print axioms Actual196FirstGrowingFifteenSelectedThreeFamily.refine_first_growing_fifteen_selected_three_family

#check @Actual196FirstGrowingFifteenSelectedThreeFamily.refine_selected_seventh_three_family_ancestors
#check @Actual196FirstGrowingFifteenSelectedThreeFamily.refine_fifteen_selected_three_family_actual
#check @Actual196FirstGrowingFifteenSelectedThreeFamily.refine_first_growing_fifteen_selected_three_family
