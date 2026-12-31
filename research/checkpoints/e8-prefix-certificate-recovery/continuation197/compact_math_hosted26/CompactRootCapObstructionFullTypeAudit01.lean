import CompactRootCapObstruction
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactFreeOddRootBridge
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactRootCapObstruction
set_option autoImplicit false

example : ∀ (n : Nat) (p : Time80 → Port), Core p → Safe p n :=
  all_core_safe

example (n : Nat) (P : Nat → Time80 → Port) (X : Nat → Time80 → Nat)
    (hcore : Core (P 0)) (hpath : Path n P X) :
    liftEighty (P n) ≠ zeroDonorProfile :=
  no_finite_core_to_donor_path n P X hcore hpath

#print axioms Rec0Rotation.CompactRootCapObstruction.all_core_safe
#print axioms Rec0Rotation.CompactRootCapObstruction.no_finite_core_to_donor_path
