import CompactRootLowSecondPair
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootLowSecondPair
set_option autoImplicit false

example (z Z e : Bit)
    (p0 p1 p2 p3 q0 q1 q2 : Port) (x0 x1 x2 x3 y0 y1 y2 y3 : Nat)
    (he : p0.lo=e.val)
    (hp : Four p0 p1 p2 p3 x0 x1 x2 x3 (9+9*Z.val)
      ⟨z.val,0,5+z.val⟩ ⟨1,1,0⟩ ⟨1,0,9⟩ ⟨0,1,0⟩)
    (hq : Step 0 q0 y0 y1 p0 ∧ Step 1 q1 y1 y2 p1 ∧ Step 2 q2 y2 y3 p2) :
    (z.val=0 → Z.val=0) ∧ (z.val=1 → Z.val=1 → e.val=0) ∧
      (z.val=0 → Z.val=0 → y0=0) :=
  low_second_pair z Z e p0 p1 p2 p3 q0 q1 q2
    x0 x1 x2 x3 y0 y1 y2 y3 he hp hq

#print axioms Rec0Rotation.CompactRootLowSecondPair.low_second_pair
