import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.RemainingLookup

/-! Compose the five existing seed updates from separately supplied equalities.
No concrete monitor state, table entry, or transition admissibility is evaluated. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

set_option autoImplicit false
set_option Elab.async false

/-- The exact existing fiveAfter term, using opaque proofs of its five steps. -/
theorem fiveAfter_of_steps
    (x0 x1 x2 x3 x4 : Observation)
    (q1 q2 q3 q4 q5 : PackedState)
    (h1 : FiniteTenRowGapMonitor.packedDelta
      FiniteTenRowGapMonitor.packedReset x0=q1)
    (h2 : FiniteTenRowGapMonitor.packedDelta q1 x1=q2)
    (h3 : FiniteTenRowGapMonitor.packedDelta q2 x2=q3)
    (h4 : FiniteTenRowGapMonitor.packedDelta q3 x3=q4)
    (h5 : FiniteTenRowGapMonitor.packedDelta q4 x4=q5) :
    fiveAfter x0 x1 x2 x3 x4=q5 := by
  unfold fiveAfter
  rw [h1,h2,h3,h4,h5]

#print axioms fiveAfter_of_steps
end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingSeedStepComposition
