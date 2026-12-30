import CompactRootThirdLayer
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootSecondLayer
open Rec0Rotation.CompactRootThirdLayer

example (c d : Fin 20 → Fin 2) (p : Fin 80 → Port) (z : Fin 80 → Nat)
    (h : Link (liftEighty p) (liftEighty z) (liftEighty (secondProfile c d))) :
    ∃ v : Fin 2, (∀ j, c j=v) ∧ (v=0 → ∃ w : Fin 2, ∀ j, d j=w) :=
  third_link_forces_branch_constancy c d p z h

example (d : Fin 20 → Fin 2) (p : Fin 80 → Port) (z : Fin 80 → Nat) :
    ¬Link (liftEighty p) (liftEighty z)
      (liftEighty (secondProfile (fun j => if j.val=0 then 1 else 0) d)) :=
  isolated_single_block_family d p z

#print axioms Rec0Rotation.CompactRootThirdLayer.third_link_forces_branch_constancy
#print axioms Rec0Rotation.CompactRootThirdLayer.isolated_single_block_family
