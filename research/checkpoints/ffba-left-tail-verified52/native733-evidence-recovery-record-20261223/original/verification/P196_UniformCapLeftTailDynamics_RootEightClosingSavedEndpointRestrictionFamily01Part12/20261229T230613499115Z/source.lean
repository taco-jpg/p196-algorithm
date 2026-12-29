import P196.UniformCapLeftTailDynamics.RootEightClosingSavedEndpointRestrictionFamily01Part11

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

def case737Word : List Nat := [12,12,10,15,16,14,17,9,2,2]
def case737TerminalRows : List EndpointRow := [([4,6,13,9,3,3,9,9,16,4],0,0),([4,6,13,9,3,3,9,9,16,9],0,0),([4,6,13,9,3,3,9,14,15,14],0,0),([4,6,13,9,3,3,14,14,5,9],1,0),([4,6,13,9,3,3,14,14,5,14],1,0),([4,6,13,8,13,13,9,4,6,4],1,0),([8,12,7,9,8,3,9,14,15,14],0,0)]

def case737TailRows : TailPortState → List EndpointRow
  | (0,0,0,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0243
  | (0,0,1,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0244
  | (1,0,0,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0245
  | (1,0,1,1,0) => UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailRows_0246
  | _ => []

theorem case737_tail_coverage :
    SavedTailCoverage [2,2] familyTailStates case737TailRows := by
  intro state hState
  simp only [familyTailStates,List.mem_cons,List.not_mem_nil,or_false] at hState
  rcases hState with rfl | rfl | rfl | rfl
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0243
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0244
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0245
  · exact UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionTail03.tailCover_0246

def case737RawRows : List EndpointRow :=
  stemRows_072 case737TailRows++stemRows_073 case737TailRows

theorem case737_saved_terminal_filter :
    case737RawRows.filter
      (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)=case737TerminalRows := by
  decide

theorem case737_terminal_cover :
    ClosingTerminalCover case737Word [] case737TerminalRows := by
  intro row hMember
  have hFiltered : row∈(ClosingOneRows case737Word []).filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) := hMember
  obtain ⟨hRaw,hCheck⟩ := List.mem_filter.mp hFiltered
  have hUnion : row∈prefixPreimagesWithPorts case737Word [] 0 1 0 0 3++
      prefixPreimagesWithPorts case737Word [] 0 1 0 1 4 := hRaw
  have hPlain : row∈case737RawRows := by
    change row∈stemRows_072 case737TailRows++stemRows_073 case737TailRows
    rcases List.mem_append.mp hUnion with hZero | hOne
    · exact List.mem_append.mpr (Or.inl
        (stemCover_072 [2,2] case737TailRows case737_tail_coverage row hZero))
    · exact List.mem_append.mpr (Or.inr
        (stemCover_073 [2,2] case737TailRows case737_tail_coverage row hOne))
  have hKeep : row∈case737RawRows.filter
      (fun e => terminal16ExactPrefixPossible e.1 1 e.2.1) :=
    List.mem_filter.mpr ⟨hPlain,hCheck⟩
  rw [case737_saved_terminal_filter] at hKeep
  exact hKeep

theorem case737_terminal_rows_force_source
    (row : EndpointRow) (hRow : row∈case737TerminalRows) :
    ClosingRowForcesSource row 1 := by
  simp only [case737TerminalRows,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem case737_actual_source_endpoint
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case737Word) :
    ClosingOpeningWholeState Q B n ∧
      exitCarry ((Q 1).drop 10).reverse 0=1 := by
  exact closing_ten_original_source_from_finite_rows Q B case737Word n 1
    case737TerminalRows hWhole (by decide) hTake
    case737_terminal_cover case737_terminal_rows_force_source

theorem case737_actual_original_forbidden_row
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 1).take 10=case737Word)
    (hOriginal : OriginalOneEndpoint Q 10=(case737Word,0,image)) :
    False := by
  exact closing_ten_original_wrong_source_impossible Q B case737Word n
    1 0 image case737TerminalRows hWhole (by decide) hTake
    case737_terminal_cover case737_terminal_rows_force_source hOriginal (by decide)

end ClosingSavedEndpointRestrictionFamily01
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case737_tail_coverage
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case737_saved_terminal_filter
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case737_terminal_cover
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case737_terminal_rows_force_source
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case737_actual_source_endpoint
#print axioms UniformCapLeftTailDynamics.ClosingSavedEndpointRestrictionFamily01.case737_actual_original_forbidden_row
