import CompactRootTurnPair
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootTurnPair
set_option autoImplicit false

example (f F g G e : Bit)
    (p0 p1 p2 p3 q0 q1 q2 : Port) (x0 x1 x2 x3 y0 y1 y2 y3 : Nat)
    (he : p0.lo=e.val) (hg : p1.hi=g.val)
    (hp : Four p0 p1 p2 p3 x0 x1 x2 x3 (5*G.val+9*F.val)
      ⟨f.val,1,8+f.val⟩ ⟨1,0,0⟩ ⟨0,1,0⟩ ⟨1,0,0⟩)
    (hq : Step 0 q0 y0 y1 p0 ∧ Step 1 q1 y1 y2 p1 ∧ Step 2 q2 y2 y3 p2) :
    (g.val=0 → G.val=0) ∧
    (g.val=0 → f.val=1 → F.val=1) ∧
    (g.val=0 → f.val=F.val → e.val=1) ∧
    (g.val=1 → G.val=1 →
      y0=5+3*F.val+9*e.val ∧ y1=10+3*F.val ∧ y2=2+5*F.val) :=
  turn_pair_constraints f F g G e p0 p1 p2 p3 q0 q1 q2
    x0 x1 x2 x3 y0 y1 y2 y3 he hg hp hq

#print axioms Rec0Rotation.CompactRootTurnPair.turn_pair_constraints
