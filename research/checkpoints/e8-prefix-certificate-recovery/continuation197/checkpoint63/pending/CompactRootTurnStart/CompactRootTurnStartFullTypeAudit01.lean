import CompactRootTurnStart
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootTurnStart
set_option autoImplicit false

example (f g : Bit) (p0 p1 p2 : Port)
    (x0 x1 x2 x3 : Nat) (hg : p1.hi=g.val)
    (hs : Step 0 p0 x0 x1 ⟨f.val,1,8+f.val⟩ ∧
      Step 1 p1 x1 x2 ⟨1,0,0⟩ ∧ Step 2 p2 x2 x3 ⟨0,1,0⟩) :
    x0=5*g.val+9*f.val ∧ x1=9+5*g.val ∧ x2=9 :=
  turn_start f g p0 p1 p2 x0 x1 x2 x3 hg hs

#print axioms Rec0Rotation.CompactRootTurnStart.turn_start
