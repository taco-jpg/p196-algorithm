import CompactRootOneFourthLayer
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootOneThirdLayer
open Rec0Rotation.CompactRootOneFourthLayer

example (v : Fin 20 → Fin 2) (p : Fin 80 → Port) (y : Fin 80 → Nat) :
    Link (liftEighty p) (liftEighty y) (liftEighty (fourthProfile v)) ↔
    ((∀ j, v j=0) ∧ p=deadProfile ∧ y=(fun _ => 9)) ∨
    ((∀ j, v j=1) ∧ ∃ f : Fin 20 → Fin 2, p=turnProfile f ∧ y=turnColumn) :=
  fourth_incoming_iff v p y

example (v : Fin 20 → Fin 2)
    (p q : Fin 80 → Port) (y z : Fin 80 → Nat)
    (hin : Link (liftEighty p) (liftEighty y) (liftEighty (fourthProfile v)))
    (hout : Link (liftEighty q) (liftEighty z) (liftEighty p)) :
    (∀ j, v j=1) ∧ ∃ f : Fin 20 → Fin 2, p=turnProfile f ∧ y=turnColumn :=
  two_incoming_force_turn v p q y z hin hout

example (f : Fin 20 → Fin 2) :
    Link (liftEighty (turnProfile f)) (liftEighty turnColumn)
      (liftEighty (fourthProfile (fun _ => 1))) ∧
    rebuild (liftEighty (turnProfile f)) (liftEighty (fourthProfile (fun _ => 1))) =
      liftEighty turnColumn :=
  turn_link_construct f

#print axioms Rec0Rotation.CompactRootOneFourthLayer.fourth_incoming_iff
#print axioms Rec0Rotation.CompactRootOneFourthLayer.two_incoming_force_turn
#print axioms Rec0Rotation.CompactRootOneFourthLayer.turn_link_construct
