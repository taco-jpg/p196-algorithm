import CompactTwelveSixPredecessor

open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactTwelveSixPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1000000

example
    (p : Time80 → Port) (x : Time80 → Nat) :
    Link (liftEighty p) (liftEighty x) (liftEighty stockProfile) ↔
      x=stockColumn ∧ ∃ e v : Block → Bit, p=incomingProfile e v :=
  twelve_six_predecessor_eighty_iff p x

example
    (p q : Time80 → Port) (x y : Time80 → Nat)
    (hin : Link (liftEighty p) (liftEighty x) (liftEighty stockProfile))
    (hout : Link (liftEighty q) (liftEighty y) (liftEighty p)) :
    p=stockProfile ∧ x=stockColumn :=
  twelve_six_two_column_return p q x y hin hout

#print axioms Rec0Rotation.CompactTwelveSixPredecessor.twelve_six_predecessor_eighty_iff
#print axioms Rec0Rotation.CompactTwelveSixPredecessor.twelve_six_two_column_return
