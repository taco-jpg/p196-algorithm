import P196.UniformSixRelaxationProbe.MirroredNongrowthThreeTail
open DecimalDigits FoldedDecimal
open UniformCapLeftTailTriples (ThreeTailStep)
set_option autoImplicit false
set_option Elab.async false
example (q : Nat → Nat) (L : Nat) (hq : Admissible L q)
    (hL : 4≤L) (hc : carry q L=0) :
    ThreeTailStep false false 0
      (q (L-4)) (q (L-3)) (q (L-2)) (q (L-1))
      (carry q (L-4))
      (nextColumns q L (L-3)) (nextColumns q L (L-2))
      (nextColumns q L (L-1)) :=
  UniformSixRelaxationProbe.MirroredNongrowthThreeTail.actual_nongrowth_three_tail
    q L hq hL hc
#print axioms UniformSixRelaxationProbe.MirroredNongrowthThreeTail.actual_nongrowth_three_tail
