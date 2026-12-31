import CompactCoreRotation
open W20Spatial Rec0Rotation
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootCapFramework
open Rec0Rotation.CompactCapRotation
open Rec0Rotation.CompactCoreRotation
set_option autoImplicit false

example (r : Nat) (hr : r%4=0) (p : Time80 → Port)
    (hc : Core p) : Core (rotate80 r p) :=
  core_rotate80 r hr p hc

example (r : Nat) (hr : r%4=0) (n : Nat)
    (P : Nat → Time80 → Port) (X : Nat → Time80 → Nat)
    (hp : Path n P X) :
    Path n (fun i => rotate80 r (P i)) (fun i => rotate80 r (X i)) :=
  path_rotate80 r hr n P X hp

example (u : Fin 20) (n : Nat) (P : Nat → Time80 → Port)
    (X : Nat → Time80 → Nat) (hc : Core (P 0)) (hp : Path n P X) :
    liftEighty (P n) ≠
      liftEighty (fun t : Time80 => donorPort u.val t.val) :=
  no_finite_core_to_cut_donor_path u n P X hc hp

#print axioms Rec0Rotation.CompactCoreRotation.core_rotate80
#print axioms Rec0Rotation.CompactCoreRotation.path_rotate80
#print axioms Rec0Rotation.CompactCoreRotation.no_finite_core_to_cut_donor_path
