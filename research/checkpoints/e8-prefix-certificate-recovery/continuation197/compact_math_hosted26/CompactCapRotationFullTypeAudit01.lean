import CompactCapRotation

open W20Spatial
open Rec0Rotation
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactCapRotation

set_option autoImplicit false
set_option Elab.async false

example (r : Nat) (hr : r%4=0)
    (p q : Time80 → Port) (x : Time80 → Nat)
    (h : Link (liftEighty p) (liftEighty x) (liftEighty q)) :
    Link (liftEighty (rotate80 r p)) (liftEighty (rotate80 r x))
      (liftEighty (rotate80 r q)) :=
  rotate80_link r hr p q x h

example (u : Fin 20) :
    ((80-CompactCutRotation.cutShift u)%80)%4=0 :=
  inverse_cut_phase u

example (u : Fin 20) :
    liftEighty
      (rotate80 ((80-CompactCutRotation.cutShift u)%80)
        (fun t : Time80 => donorPort u.val t.val)) =
      CompactFreeOddRootBridge.zeroDonorProfile :=
  rotate80_donor_inverse u

#print axioms Rec0Rotation.CompactCapRotation.rotate80_link
#print axioms Rec0Rotation.CompactCapRotation.inverse_cut_phase
#print axioms Rec0Rotation.CompactCapRotation.rotate80_donor_inverse
