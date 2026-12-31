import CompactRootLowSecondStart
open W20Spatial
open Rec0Rotation.CompactRootPredecessor
open Rec0Rotation.CompactRootLowSecondStart
set_option autoImplicit false

example (z : Bit) (p0 p1 p2 : Port)
    (x0 x1 x2 x3 : Nat)
    (hs : Step 0 p0 x0 x1 ⟨z.val,0,5+z.val⟩ ∧
      Step 1 p1 x1 x2 ⟨1,1,0⟩ ∧ Step 2 p2 x2 x3 ⟨1,0,9⟩) :
    x0=9+9*z.val :=
  low_second_start z p0 p1 p2 x0 x1 x2 x3 hs

#print axioms Rec0Rotation.CompactRootLowSecondStart.low_second_start
