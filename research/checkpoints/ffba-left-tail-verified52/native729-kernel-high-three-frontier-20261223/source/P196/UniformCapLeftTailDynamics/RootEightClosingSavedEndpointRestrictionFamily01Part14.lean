import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionFamily01Part13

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

def case4960Word : List Nat := [12,12,10,15,16,14,17,9,8,8]
def case4960TerminalRows : List EndpointRow := [([4,6,13,9,3,3,9,14,18,14],0,0),([4,6,13,9,3,3,14,14,8,9],1,0),([4,6,13,9,3,3,14,14,8,14],1,0),([4,6,13,8,13,13,9,4,9,4],1,0),([4,6,13,8,13,13,9,9,8,9],1,0),([4,6,13,8,13,13,9,9,8,14],1,0)]

def case4960TailRows : TailPortState → List EndpointRow
  | (0,0,0,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0285
  | (0,0,1,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0286
  | (1,0,0,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0287
  | (1,0,1,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0288
  | _ => []

theorem case4960_tail_coverage :
    SavedTailCoverage [8,8] familyTailStates case4960TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0285
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0286
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0287
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0288

def case4960RawRows : List EndpointRow :=
  stemRows_072 case4960TailRows++stemRows_073 case4960TailRows

theorem case4960_saved_terminal_filter :
    case4960RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case4960TerminalRows := by
  decide

theorem case4960_terminal_cover :
    ClosingTerminalCover case4960Word [] case4960TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case4960Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case4960Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case4960Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case4960RawRows := by
    change row∈stemRows_072 case4960TailRows++stemRows_073 case4960TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_072 [8,8] case4960TailRows case4960_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_073 [8,8] case4960TailRows case4960_tail_coverage row hOne))
  have hKeep : row∈case4960RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case4960_saved_terminal_filter] at hKeep
  exact hKeep

theorem case4960_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case4960TerminalRows) :
    ClosingRowForcesSource row 1 := by
  simp only [case4960TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem case4960_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case4960Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=1 := by
  exact closing_ten_original_source_from_finite_rows Q B case4960Word n 1
    case4960TerminalRows hWhole (by decide) hTake
    case4960_terminal_cover case4960_terminal_rows_force_source

theorem case4960_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case4960Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case4960Word,0,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case4960Word n
    1 0 image case4960TerminalRows hWhole (by decide) hTake
    case4960_terminal_cover case4960_terminal_rows_force_source hOriginal (by decide)

end ClosingSavedEndpointRestrictionFamily01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case4960_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case4960_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case4960_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case4960_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case4960_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case4960_actual_original_forbidden_row
