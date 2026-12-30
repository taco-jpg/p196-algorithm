import CompactZeroRootOuterObstruction

open W20Spatial W20ScalarT240
open Rec0Rotation.CompactVariableRoot
open Rec0Rotation.CompactVariableRootExtraLink
open Rec0Rotation.CompactZeroRootOuterObstruction
set_option autoImplicit false

example
    (p q : Time80 → Port) (y x : Time80 → Nat)
    (hin : Link (liftEighty q) (liftEighty x)
      (liftEighty (outerProfile (fun _ => 0) (fun _ => 0)
        (fun _ => 0) (fun _ => 0)))) :
    ¬ Link (liftEighty p) (liftEighty y) (liftEighty q) :=
  zero_predecessor_no_two_incoming_links p q y x hin

example (l d : Block → Bit)
    (p : Time80 → Port) (y : Time80 → Nat) :
    ¬ Link (liftEighty p) (liftEighty y)
      (liftEighty (zeroExtraProfile l d)) :=
  zero_extra_no_incoming_link l d p y

#print axioms Rec0Rotation.CompactZeroRootOuterObstruction.zero_predecessor_no_two_incoming_links
#print axioms Rec0Rotation.CompactZeroRootOuterObstruction.zero_extra_no_incoming_link
