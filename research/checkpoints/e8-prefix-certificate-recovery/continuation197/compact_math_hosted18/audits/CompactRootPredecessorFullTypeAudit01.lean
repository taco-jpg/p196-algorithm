import CompactRootPredecessor
open W20Spatial
open Rec0Rotation.CompactFixedRootCenter
open Rec0Rotation.CompactRootPredecessor

example (p : Fin 80 → Port) (x : Fin 80 → Nat) :
    Link (liftEighty p) (liftEighty x) (fun i => rootPort i.val) ↔
      ∃ a e : Fin 20 → Fin 2,
        p = predecessorProfile a e ∧ x = predecessorColumn a :=
  root_predecessor_eighty_iff p x

example (a e : Fin 20 → Fin 2) :
    Link (liftEighty (predecessorProfile a e))
      (liftEighty (predecessorColumn a)) (fun i => rootPort i.val) ∧
    rebuild (liftEighty (predecessorProfile a e)) (fun i => rootPort i.val) =
      liftEighty (predecessorColumn a) :=
  root_predecessor_eighty_construct a e

#print axioms Rec0Rotation.CompactRootPredecessor.root_predecessor_eighty_iff
#print axioms Rec0Rotation.CompactRootPredecessor.root_predecessor_eighty_construct

example (a e : Fin 20 → Fin 2) (p : Fin 80 → Port) (y : Fin 80 → Nat)
    (h : Link (liftEighty p) (liftEighty y)
      (liftEighty (predecessorProfile a e))) :
    ((∀ j, a j=0) ∧ ∀ j, e j=1) ∨
    ((∀ j, a j=1) ∧ ∀ j, e j=0) :=
  outer_link_forces_constant_words a e p y h

example (p q : Fin 80 → Port) (y x : Fin 80 → Nat)
    (hout : Link (liftEighty p) (liftEighty y) (liftEighty q))
    (hin : Link (liftEighty q) (liftEighty x) (fun i => rootPort i.val)) :
    (q = predecessorProfile (fun _ => 0) (fun _ => 1) ∧
      x = predecessorColumn (fun _ => 0)) ∨
    (q = predecessorProfile (fun _ => 1) (fun _ => 0) ∧
      x = predecessorColumn (fun _ => 1)) :=
  two_column_root_stock p q y x hout hin

#print axioms Rec0Rotation.CompactRootPredecessor.outer_link_forces_constant_words
#print axioms Rec0Rotation.CompactRootPredecessor.two_column_root_stock
