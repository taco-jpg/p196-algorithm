import P196.UniformSixRelaxationProbe.StationaryTripleTailEquivalence

open UniformSixRelaxationProbe.StationaryTripleCycle
open UniformCapLeftTailTriples (ThreeTailStep)

set_option autoImplicit false
set_option Elab.async false

example (p : Phase) (s r : Row) :
    Step p s r ↔
      ThreeTailStep (decide (p.val % 2 = 0)) false
        (uniform p.val) s.v s.w s.z s.x s.inlet r.w r.z r.x ∧
      Valid (next p) r :=
  UniformSixRelaxationProbe.StationaryTripleTailEquivalence.step_iff_three_tail_step p s r

example (t : Nat) (s r : Row) :
    Step (phase t) s r ↔
      ThreeTailStep (decide (t % 2 = 0)) false
        (uniform t) s.v s.w s.z s.x s.inlet r.w r.z r.x ∧
      Valid (phase (t + 1)) r :=
  UniformSixRelaxationProbe.StationaryTripleTailEquivalence.reference_step_iff_three_tail_step t s r

#print axioms UniformSixRelaxationProbe.StationaryTripleTailEquivalence.step_iff_three_tail_step
#print axioms UniformSixRelaxationProbe.StationaryTripleTailEquivalence.reference_step_iff_three_tail_step
