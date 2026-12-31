import CompactRootFourthIncoming
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootOneThirdLayer
open Rec0Rotation.CompactRootFourthIncoming
set_option autoImplicit false
set_option Elab.async false

example (d e l : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x) (liftEighty (oneThirdProfile d e l)) ↔
      (∀ j, d j=0 ∧ e j=1 ∧ l j=0) ∧
      ∃ v : Block → Bit, p=fourthProfile v ∧ x=fourthColumn :=
  fourth_actual_incoming_iff d e l p x

#print axioms Rec0Rotation.CompactRootFourthIncoming.fourth_actual_incoming_iff
