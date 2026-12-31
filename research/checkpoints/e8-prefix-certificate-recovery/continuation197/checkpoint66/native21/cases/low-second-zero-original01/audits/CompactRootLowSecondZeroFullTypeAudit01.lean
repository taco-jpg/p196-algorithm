import CompactRootLowSecondZero
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootLowSecondPair
open Rec0Rotation.CompactRootLowSecondZero
set_option autoImplicit false

example
    (p0 p1 p2 p3 q0 q1 q2 q3 : Port) (x0 x1 x2 x3 y0 y1 y2 y3 : Nat)
    (hp : Four p0 p1 p2 p3 x0 x1 x2 x3 9
      ⟨0,0,5⟩ ⟨1,1,0⟩ ⟨1,0,9⟩ ⟨0,1,0⟩)
    (hq : Four q0 q1 q2 q3 y0 y1 y2 y3 0 p0 p1 p2 p3) : False :=
  low_second_zero_impossible p0 p1 p2 p3 q0 q1 q2 q3
    x0 x1 x2 x3 y0 y1 y2 y3 hp hq

#print axioms Rec0Rotation.CompactRootLowSecondZero.low_second_zero_impossible
