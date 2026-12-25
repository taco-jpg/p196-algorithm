import P196.UniformSixRelaxationProbe.MirroredOuterThreeWordIncompatibility

set_option autoImplicit false
set_option Elab.async false

open DecimalDigits FoldedDecimal
open P196.Actual196NongrowthAdjacency.OuterElevenSupport

example
    (U : Nat → Nat) (L start u0 u1 : Nat)
    (hU : Admissible L U) (hL : 3≤L)
    (hcU : carry U L=0)
    (hcT : carry (T U L) L=0)
    (hcR : carry (R U L) L=0)
    (hQ : Q U L 0=11)
    (hUone : U 1=7) (hUtwo : U 2=10 ∨ U 2=11)
    (hfirst : UniformCapLeftTailTriples.ThreeTailStep
      (decide (start%2=0)) false u0
      (U (L-4)) (U (L-3)) (U (L-2)) (U (L-1))
      (carry U (L-4))
      (T U L (L-3)) (T U L (L-2)) (T U L (L-1)))
    (hsecond : UniformCapLeftTailTriples.ThreeTailStep
      (decide ((start+1)%2=0)) false u1
      (T U L (L-4)) (T U L (L-3)) (T U L (L-2)) (T U L (L-1))
      (carry (T U L) (L-4))
      (R U L (L-3)) (R U L (L-2)) (R U L (L-1))) :
    False :=
  UniformSixRelaxationProbe.MirroredOuterThreeWordIncompatibility.no_original_word_mirrored_edges
    U L start u0 u1 hU hL hcU hcT hcR hQ hUone hUtwo hfirst hsecond

#print axioms UniformSixRelaxationProbe.MirroredOuterThreeWordIncompatibility.no_original_word_mirrored_edges
