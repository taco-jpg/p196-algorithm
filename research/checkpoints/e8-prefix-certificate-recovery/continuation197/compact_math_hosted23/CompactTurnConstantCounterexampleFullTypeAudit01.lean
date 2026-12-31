import CompactTurnConstantCounterexample
open W20Spatial
open Rec0Rotation.CompactTurnConstantCounterexample
set_option autoImplicit false

example :
    (⟨1,1,0⟩ : Port).lo=1 ∧
    (⟨1,0,0⟩ : Port).hi=0 ∧
    Step 0 ⟨1,1,0⟩ 9 9 ⟨1,1,9⟩ ∧
    Step 1 ⟨1,0,0⟩ 9 9 ⟨1,0,0⟩ ∧
    Step 2 ⟨0,1,5⟩ 9 14 ⟨0,1,0⟩ ∧
    Step 3 ⟨1,1,0⟩ 14 9 ⟨1,0,0⟩ ∧
    (⟨0,1,5⟩ : Port)≠⟨0,1,0⟩ ∧
    (⟨1,1,0⟩ : Port)≠⟨1,0,0⟩ :=
  four_only_f1g0_counterexample

#print axioms Rec0Rotation.CompactTurnConstantCounterexample.four_only_f1g0_counterexample
