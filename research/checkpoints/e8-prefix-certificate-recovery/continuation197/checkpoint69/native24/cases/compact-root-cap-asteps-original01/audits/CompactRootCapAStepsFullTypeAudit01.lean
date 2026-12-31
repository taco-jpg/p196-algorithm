import CompactRootCapASteps
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactRootZeroLayer
open Rec0Rotation.CompactRootTurnMerge
open Rec0Rotation.CompactRootCapASteps
set_option autoImplicit false
set_option Elab.async false

example (n : Nat) (hs : ShorterSafe n) :
    Safe branchZeroInner n :=
  branch_zero_step n hs

example (n : Nat) (hs : ShorterSafe n) :
    Safe mergeProfile n :=
  merge_step n hs

#print Rec0Rotation.CompactRootCapASteps.branch_zero_step
#print axioms Rec0Rotation.CompactRootCapASteps.branch_zero_step
#print Rec0Rotation.CompactRootCapASteps.merge_step
#print axioms Rec0Rotation.CompactRootCapASteps.merge_step
