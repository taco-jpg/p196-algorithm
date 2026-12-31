import CompactRootShortBoundarySeparation
open W20Spatial
open Rec0Rotation
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
open Rec0Rotation.CompactRootShortBoundarySeparation

example (e a b : Block → Bit) :
    liftEighty (CompactRootZeroSecondLayer.zeroSecondProfile e a b) ≠
      zeroDonorProfile :=
  zero_second_profile_ne_donor e a b

example :
    liftEighty CompactRootZeroOneObstruction.zeroOneDeadProfile ≠
      zeroDonorProfile :=
  zero_one_dead_profile_ne_donor

example
    (p : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x)
      (liftEighty (CompactVariableRoot.outerProfile
        (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0)))) :
    liftEighty p ≠ zeroDonorProfile :=
  zero_predecessor_incoming_ne_donor p x h

#print Rec0Rotation.CompactRootShortBoundarySeparation.zero_second_profile_ne_donor
#print axioms Rec0Rotation.CompactRootShortBoundarySeparation.zero_second_profile_ne_donor
#print Rec0Rotation.CompactRootShortBoundarySeparation.zero_one_dead_profile_ne_donor
#print axioms Rec0Rotation.CompactRootShortBoundarySeparation.zero_one_dead_profile_ne_donor
#print Rec0Rotation.CompactRootShortBoundarySeparation.zero_predecessor_incoming_ne_donor
#print axioms Rec0Rotation.CompactRootShortBoundarySeparation.zero_predecessor_incoming_ne_donor
