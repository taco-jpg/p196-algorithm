import CompactRootCoreCases
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactRootCoreCases
set_option autoImplicit false
example (n : Nat) (f : Block → Bit) (hs : ShorterSafe n) :
    Safe (Rec0Rotation.CompactVariableRoot.rootFamily f) n := root_step n f hs
example (n : Nat) (hs : ShorterSafe n) :
    Safe Rec0Rotation.CompactRootSecondLayer.branchOneInner n := branch_one_step n hs
example (n : Nat) (v : Block → Bit) (hs : ShorterSafe n) :
    Safe (Rec0Rotation.CompactRootOneThirdLayer.fourthProfile v) n := fourth_step n v hs
#print axioms Rec0Rotation.CompactRootCoreCases.root_step
#print axioms Rec0Rotation.CompactRootCoreCases.branch_one_step
#print axioms Rec0Rotation.CompactRootCoreCases.fourth_step
