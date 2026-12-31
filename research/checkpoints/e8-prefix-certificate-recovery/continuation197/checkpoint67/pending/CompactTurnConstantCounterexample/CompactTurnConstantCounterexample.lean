import CompactRootPredecessor
namespace Rec0Rotation.CompactTurnConstantCounterexample
open W20Spatial
set_option autoImplicit false
set_option Elab.async false

/-- The old Four-only f=1,g=0 block has a second valid tail.
This is a local original-Step counterexample, not an outer Link witness. -/
theorem four_only_f1g0_counterexample :
    (⟨1,1,0⟩ : Port).lo=1 ∧
    (⟨1,0,0⟩ : Port).hi=0 ∧
    Step 0 ⟨1,1,0⟩ 9 9 ⟨1,1,9⟩ ∧
    Step 1 ⟨1,0,0⟩ 9 9 ⟨1,0,0⟩ ∧
    Step 2 ⟨0,1,5⟩ 9 14 ⟨0,1,0⟩ ∧
    Step 3 ⟨1,1,0⟩ 14 9 ⟨1,0,0⟩ ∧
    (⟨0,1,5⟩ : Port)≠⟨0,1,0⟩ ∧
    (⟨1,1,0⟩ : Port)≠⟨1,0,0⟩ := by
  simp [Step,Valid,Legal,Emit,W20Spatial.Bind,
    W20ScalarT240.clock,W20ScalarT240.advance,Port.mk.injEq]

#print axioms four_only_f1g0_counterexample
end Rec0Rotation.CompactTurnConstantCounterexample
