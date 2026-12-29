import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreePairThirtySevenEntrance
import P196.UniformCapLeftTailDynamics.RootEightClosingSavedPairThirtySevenEndpointOne

/-! Exact original query1043 entrance versus the saved pair37 closing cover.
The entrance uses the actual Q1 and Q3 words, not an arbitrary inverse row.
The closing theorem supplies source1 for the SAME Q1.drop10 reverse0 port.
Only the joint two-prefix case is excluded. The whole parent is preserved.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open PhaseOneThreePairThirtySevenEntrance
open ClosingOpeningSameWordPredecessor ClosingSavedPairThirtySevenEndpointOne
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingPairThirtySevenQuery1043Exclusion

theorem pair37_query1043_two_prefix_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hOne : (Q 1).take 10=pair37Word)
    (hThree : (Q 3).take 10=pair37EntranceThree) :
    False := by
  have hEntrance := pair37_entrance_source_zero Q B n hWhole.1.1 hOne hThree
  exact pair37_actual_source_zero_impossible Q B n hWhole hOne hEntrance.2.2.2

theorem pair37_query1043_actual_exclusion
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) :
    ClosingOpeningWholeState Q B n ∧
      ¬((Q 1).take 10=pair37Word ∧ (Q 3).take 10=pair37EntranceThree) := by
  refine ⟨hWhole,?_⟩
  intro hPrefixes
  exact pair37_query1043_two_prefix_impossible Q B n hWhole
    hPrefixes.1 hPrefixes.2

#print axioms pair37_query1043_two_prefix_impossible
#print axioms pair37_query1043_actual_exclusion

end ClosingPairThirtySevenQuery1043Exclusion
end UniformCapLeftTailDynamics
