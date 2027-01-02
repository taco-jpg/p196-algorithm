import P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl

open DecimalDigits FoldedDecimal
open Direct196Nongrowth
open Direct196Nongrowth.ThreeEntryIncomingAdjacent
open Direct196Nongrowth.ThreeEntryElevenReturnInterior
open P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl

set_option autoImplicit false
set_option Elab.async false

#check @P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_admissible
example :
    Admissible 27 b ∧
    Admissible 28 e ∧
    Admissible 28 u ∧
    Admissible 29 v ∧
    Admissible 29 x ∧
    Admissible 29 y ∧
    Admissible 29 s ∧
    Admissible 30 p ∧
    Admissible 30 r ∧
    Admissible 30 q ∧
    Admissible 31 terminal ∧
    Admissible 31 nextTerminal := @P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_admissible
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_admissible

#check @P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_step_chain
example :
    ControlStep 27 28 b e ∧
    ControlStep 28 28 e u ∧
    ControlStep 28 29 u v ∧
    ControlStep 29 29 v x ∧
    ControlStep 29 29 x y ∧
    ControlStep 29 29 y s ∧
    ControlStep 29 30 s p ∧
    ControlStep 30 30 p r ∧
    ControlStep 30 30 r q ∧
    ControlStep 30 31 q terminal ∧
    ControlStep 31 31 terminal nextTerminal := @P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_step_chain
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_step_chain

#check @P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_canonical_residues
example :
    Canonical controlNumber controlDigits 27 ∧
    (∀ i,i<27 → columnSum controlDigits 27 i=b i) ∧
    controlNumber%11=0 ∧ controlNumber%9=8 := @P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_canonical_residues
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_canonical_residues

#check @P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_return_rows
example :
    ReturnRows 29 30 31 s p r q terminal := @P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_return_rows
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_return_rows

#check @P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_return_event
example :
    ReturnInteriorAt 29 30 s p r q 2 := @P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_return_event
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_return_event

#check @P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_source_prefix
example :
    (List.range 10).map s=[11,7,9,17,1,8,10,8,1,8] ∧
    (List.range 10).map b=[14,3,11,0,9,5,2,8,1,1] ∧
    terminal 11=10 ∧ terminal 13=11 := @P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_source_prefix
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.control_source_prefix

#check @P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.no_prefix_only_exclusion
example :
    ¬ (∀ (K W L : Nat) (S P R Q B : Nat → Nat),
      ReturnRows K W L S P R Q B →
      ReturnInteriorAt K W S P R Q 2 →
      S 2=9 → S 3=17 → S 4=1 → S 5=8 → S 6=10 → False) := @P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.no_prefix_only_exclusion
#print axioms P196.Actual196NongrowthAdjacency.FreshFourteenSixthTenPhysicalControl.no_prefix_only_exclusion

