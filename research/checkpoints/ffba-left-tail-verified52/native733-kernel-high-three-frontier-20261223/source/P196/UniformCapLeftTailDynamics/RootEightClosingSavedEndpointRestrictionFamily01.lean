import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionFamily01Part14

/-! Combine the four complete original Family01 endpoint restrictions under the
unchanged whole parent. All 98 original bodies remain in their exact parts.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation ClosingOpeningSameWordPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingSavedEndpointRestrictionFamily01

theorem family01_actual_source_of_four_words
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10∈[case9Word,case737Word,case1177Word,case4960Word]) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=1 := by
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hTake
  rcases hTake with h9 | h737 | h1177 | h4960
  · exact case9_actual_source_endpoint Q B n hWhole h9
  · exact case737_actual_source_endpoint Q B n hWhole h737
  · exact case1177_actual_source_endpoint Q B n hWhole h1177
  · exact case4960_actual_source_endpoint Q B n hWhole h4960

#print axioms family01_actual_source_of_four_words
end ClosingSavedEndpointRestrictionFamily01
end UniformCapLeftTailDynamics
