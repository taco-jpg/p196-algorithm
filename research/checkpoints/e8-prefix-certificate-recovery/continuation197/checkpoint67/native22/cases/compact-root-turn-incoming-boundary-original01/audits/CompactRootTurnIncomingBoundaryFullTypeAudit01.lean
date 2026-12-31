import CompactRootTurnIncomingBoundary
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootOneFourthLayer
open Rec0Rotation.CompactFreeOddRootBridge
open Rec0Rotation.CompactRootTurnIncomingBoundary
set_option autoImplicit false
set_option Elab.async false

example (f : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x) (liftEighty (turnProfile f))) :
    liftEighty p≠zeroDonorProfile :=
  turn_incoming_ne_donor f p x h

example (z : Block → Bit)
    (p : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x)
      (liftEighty (turnBoundaryLowSecond z))) :
    liftEighty p≠zeroDonorProfile :=
  low_second_incoming_ne_donor z p x h

#print axioms Rec0Rotation.CompactRootTurnIncomingBoundary.turn_incoming_ne_donor
#print axioms Rec0Rotation.CompactRootTurnIncomingBoundary.low_second_incoming_ne_donor
