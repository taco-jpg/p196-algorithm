import P196.UniformSixRelaxationProbe.MirroredOuterThreeIncompatibility

set_option autoImplicit false
set_option Elab.async false

example (start u0 u1 v0 w0 inlet0 w1 v1 inlet1 w2 z2 : Nat)
    (hfirst : UniformCapLeftTailTriples.ThreeTailStep
      (decide (start%2=0)) false u0 v0 w0 7 1 inlet0 w1 15 2)
    (hsecond : UniformCapLeftTailTriples.ThreeTailStep
      (decide ((start+1)%2=0)) false u1 v1 w1 15 2 inlet1 w2 z2 5) :
    False :=
  UniformSixRelaxationProbe.MirroredOuterThreeIncompatibility.no_two_consecutive_mirrored_outer_edges
    start u0 u1 v0 w0 inlet0 w1 v1 inlet1 w2 z2 hfirst hsecond

#print axioms UniformSixRelaxationProbe.MirroredOuterThreeIncompatibility.no_two_consecutive_mirrored_outer_edges
