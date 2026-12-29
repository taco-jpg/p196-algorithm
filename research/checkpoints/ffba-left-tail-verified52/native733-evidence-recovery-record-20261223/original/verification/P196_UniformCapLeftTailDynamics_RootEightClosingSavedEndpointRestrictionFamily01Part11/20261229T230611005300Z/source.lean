import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionFamily01Part10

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

def case9Word : List Nat := [12,12,10,15,16,14,17,9,0,0]
def case9TerminalRows : List EndpointRow := [([4,6,13,9,3,3,9,9,15,4],0,0),([4,6,13,9,3,3,9,9,15,9],0,0),([4,6,13,9,3,3,9,14,14,14],0,0),([4,6,13,9,3,3,14,14,4,9],1,0),([4,6,13,9,3,3,14,14,4,14],1,0),([4,6,13,8,13,13,9,4,5,4],1,0),([8,12,7,9,8,3,9,14,14,14],0,0)]

def case9TailRows : TailPortState → List EndpointRow
  | (0,0,0,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0179
  | (0,0,1,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0180
  | (1,0,0,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0181
  | (1,0,1,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailRows_0182
  | _ => []

theorem case9_tail_coverage :
    SavedTailCoverage [0,0] familyTailStates case9TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0179
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0180
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0181
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail02.tailCover_0182

def case9RawRows : List EndpointRow :=
  stemRows_072 case9TailRows++stemRows_073 case9TailRows

theorem case9_saved_terminal_filter :
    case9RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case9TerminalRows := by
  decide

theorem case9_terminal_cover :
    ClosingTerminalCover case9Word [] case9TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case9Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case9Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case9Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case9RawRows := by
    change row∈stemRows_072 case9TailRows++stemRows_073 case9TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_072 [0,0] case9TailRows case9_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_073 [0,0] case9TailRows case9_tail_coverage row hOne))
  have hKeep : row∈case9RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case9_saved_terminal_filter] at hKeep
  exact hKeep

theorem case9_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case9TerminalRows) :
    ClosingRowForcesSource row 1 := by
  simp only [case9TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem case9_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case9Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=1 := by
  exact closing_ten_original_source_from_finite_rows Q B case9Word n 1
    case9TerminalRows hWhole (by decide) hTake
    case9_terminal_cover case9_terminal_rows_force_source

theorem case9_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case9Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case9Word,0,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case9Word n
    1 0 image case9TerminalRows hWhole (by decide) hTake
    case9_terminal_cover case9_terminal_rows_force_source hOriginal (by decide)

end ClosingSavedEndpointRestrictionFamily01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case9_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case9_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case9_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case9_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case9_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case9_actual_original_forbidden_row
