import P196.UniformSixRelaxationProbe.StationaryTripleTailBridge

/-! Exact imported type/axiom audit for four original endpoints.
Original source SHA256:
66e4f59b30e40852371efd29f968c4770820e333c85497d49fa56a913138cf85.
This audit source itself remains uncompiled until the recorded gate runs.
-/
set_option autoImplicit false
set_option Elab.async false

open UniformSixRelaxationProbe.StationaryTripleCycle
open UniformCapLeftTailTriples (ThreeTailStep)

example :
    ∀ (p : Phase) (s r : Row),
      ThreeTailStep (decide (p.val % 2 = 0)) false
        (uniform p.val) s.v s.w s.z s.x s.inlet r.w r.z r.x →
      Valid p s ∧ r.w = nextW p s ∧ r.z = nextZ p s ∧ r.x = nextX p s :=
  UniformSixRelaxationProbe.StationaryTripleTailBridge.valid_and_updates_of_three_tail_step

example : ∀ t : Nat, phase (t + 1) = next (phase t) :=
  UniformSixRelaxationProbe.StationaryTripleTailBridge.reference_phase_successor

example :
    ∀ (t : Nat) (s r : Row),
      ThreeTailStep (decide (t % 2 = 0)) false
        (uniform t) s.v s.w s.z s.x s.inlet r.w r.z r.x →
      Valid (phase t) s ∧
        r.w = nextW (phase t) s ∧
        r.z = nextZ (phase t) s ∧
        r.x = nextX (phase t) s :=
  UniformSixRelaxationProbe.StationaryTripleTailBridge.reference_valid_and_updates_of_three_tail_step

example :
    ∀ (t : Nat) (s r : Row),
      ThreeTailStep (decide (t % 2 = 0)) false
        (uniform t) s.v s.w s.z s.x s.inlet r.w r.z r.x →
      Valid (phase (t + 1)) r →
      Step (phase t) s r :=
  UniformSixRelaxationProbe.StationaryTripleTailBridge.reference_step_of_three_tail_step

#print axioms UniformSixRelaxationProbe.StationaryTripleTailBridge.valid_and_updates_of_three_tail_step
#print axioms UniformSixRelaxationProbe.StationaryTripleTailBridge.reference_phase_successor
#print axioms UniformSixRelaxationProbe.StationaryTripleTailBridge.reference_valid_and_updates_of_three_tail_step
#print axioms UniformSixRelaxationProbe.StationaryTripleTailBridge.reference_step_of_three_tail_step
