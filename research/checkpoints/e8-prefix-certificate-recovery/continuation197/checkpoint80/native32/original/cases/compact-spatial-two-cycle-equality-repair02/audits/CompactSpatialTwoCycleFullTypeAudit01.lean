import CompactSpatialTwoCycle
open W20Spatial
open Rec0Rotation.CompactSpatialTwoCycle
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000
set_option pp.universes true
set_option pp.explicit true
set_option pp.fullNames true

example (p q : Time160 → Port) (x y : Time160 → Nat)
    (hpq : Link160 p x q) (hqp : Link160 q y p) :
    p = q ∧ x = y :=
  two_column_cycle_collapses p q x y hpq hqp

example (p q : Time160 → Port) (x : Time160 → Nat)
    (h : Link160 p x q) :
    Link160 (halfTurn p) (halfTurn x) (halfTurn q) :=
  half_turn_link p q x h

example (p : Time160 → Port) (x : Time160 → Nat)
    (h : Link160 p x (halfTurn p)) :
    p = halfTurn p ∧ x = halfTurn x :=
  half_lap_one_column_collapses p x h

example (p q : Time160 → Port) (x y : Time160 → Nat)
    (hfirst : Link160 p x q) (hsecond : Link160 q y (halfTurn p)) :
    Link160 p x q ∧
    Link160 q y (halfTurn p) ∧
    Link160 (halfTurn p) (halfTurn x) (halfTurn q) ∧
    Link160 (halfTurn q) (halfTurn y) p :=
  two_column_half_lap_cycle p q x y hfirst hsecond

#print axioms Rec0Rotation.CompactSpatialTwoCycle.two_column_cycle_collapses
#print axioms Rec0Rotation.CompactSpatialTwoCycle.half_turn_link
#print axioms Rec0Rotation.CompactSpatialTwoCycle.half_lap_one_column_collapses
#print axioms Rec0Rotation.CompactSpatialTwoCycle.two_column_half_lap_cycle
