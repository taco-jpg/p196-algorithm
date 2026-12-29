import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionFamily01Part12

/-! Arbitrary-suffix coverage for the fixed leading eight cells [12,12,10,15,16,14,17,9].
The suffix covers are hypotheses until instantiated with recorded two-cell DAGs.
Actual conclusions preserve the whole original parent and leave its image endpoint unrestricted.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open CarryAnnotatedFilteredDAGCoverage TerminalSixteenExactReversePrefixBounds
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
open ClosingTailShortLongCover ClosingTailFiniteCover ClosingSyntheticTenFilteredCover
open ClosingOriginalOneEndpointCompatibility ClosingOriginalEndpointFiniteCover
open ClosingTerminalFilteredCoverage ClosingSavedEndpointRestrictionShared
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingSavedEndpointRestrictionFamily01

def case1177Word : List Nat := [12,12,10,15,16,14,17,9,3,3]
def case1177TerminalRows : List EndpointRow := [([4,6,13,9,3,3,9,9,16,14],0,0),([4,6,13,9,3,3,9,14,16,4],0,0),([4,6,13,9,3,3,9,14,16,9],0,0),([4,6,13,9,3,3,14,14,6,4],1,0),([4,6,13,8,13,13,9,4,6,9],1,0),([8,12,7,9,8,3,9,14,16,9],0,0)]

def case1177TailRows : TailPortState → List EndpointRow
  | (0,0,0,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0269
  | (0,0,1,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0270
  | (1,0,0,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0271
  | (1,0,1,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0272
  | _ => []

theorem case1177_tail_coverage :
    SavedTailCoverage [3,3] familyTailStates case1177TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0269
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0270
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0271
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0272

def case1177RawRows : List EndpointRow :=
  stemRows_072 case1177TailRows++stemRows_073 case1177TailRows

theorem case1177_saved_terminal_filter :
    case1177RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case1177TerminalRows := by
  decide

theorem case1177_terminal_cover :
    ClosingTerminalCover case1177Word [] case1177TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case1177Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case1177Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case1177Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case1177RawRows := by
    change row∈stemRows_072 case1177TailRows++stemRows_073 case1177TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_072 [3,3] case1177TailRows case1177_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_073 [3,3] case1177TailRows case1177_tail_coverage row hOne))
  have hKeep : row∈case1177RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case1177_saved_terminal_filter] at hKeep
  exact hKeep

theorem case1177_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case1177TerminalRows) :
    ClosingRowForcesSource row 1 := by
  simp only [case1177TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem case1177_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case1177Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=1 := by
  exact closing_ten_original_source_from_finite_rows Q B case1177Word n 1
    case1177TerminalRows hWhole (by decide) hTake
    case1177_terminal_cover case1177_terminal_rows_force_source

theorem case1177_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case1177Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case1177Word,0,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case1177Word n
    1 0 image case1177TerminalRows hWhole (by decide) hTake
    case1177_terminal_cover case1177_terminal_rows_force_source hOriginal (by decide)

end ClosingSavedEndpointRestrictionFamily01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case1177_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case1177_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case1177_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case1177_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case1177_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case1177_actual_original_forbidden_row
