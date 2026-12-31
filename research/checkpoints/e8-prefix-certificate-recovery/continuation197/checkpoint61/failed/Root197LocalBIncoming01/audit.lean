import CompactRootBranchOneIncoming
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer
open Rec0Rotation.CompactRootBranchOneIncoming
set_option autoImplicit false
set_option Elab.async false

example (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x) (liftEighty branchOneInner) ↔
      ∃ c d : Block → Bit, p=secondProfile c d ∧ x=secondColumn c :=
  branch_one_incoming_iff p x

#print axioms branch_one_incoming_iff
