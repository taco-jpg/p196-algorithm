import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeSaved7187PrefixCover
import P196.UniformCapLeftTailDynamics.RootEightPhaseOneArbitraryAnnotatedCut

/-! Exact Q3 source endpoint0 for original saved Q1 query7187.
The complete original parent and its terminal Q1 alternative are retained.
The low seam excludes source endpoint1 with the Q3 image endpoint arbitrary.
No computational mask, count, or chosen independent witness is a premise.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open PhaseOneThreeSameWordPredecessor ClosingOpeningSameWordPredecessor
open ClosingOriginalOneEndpointCompatibility PhaseOneThreeEndpointCompatibility
open PhaseOneArbitraryAnnotatedCut PhaseOneThreeSaved7187PrefixCover
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseOneThreeSaved7187SourceZeroActual

theorem query7187_low_seam
    (row : EndpointRow) (hRow : row∈query7187Alternatives) :
    phaseOneRowPad row+phaseOneRowInlet row<row.2.2 := by
  simp only [query7187Alternatives,List.mem_cons,List.not_mem_nil,or_false] at hRow
  rcases hRow with rfl
  decide

theorem phase3_saved7187_source_zero
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseOneThreeWholeState Q B n)
    (hTake : (Q 3).take 10=query7187Target) :
    PhaseOneThreeWholeState Q B n ∧
      OriginalOneEndpoint Q 10∈query7187Alternatives ∧
      exitCarry ((Q 3).drop 10).reverse 1=0 := by
  have hs := hParent.2.2
  have hTargetLength : ((Q 3).take 10).length=10 := by
    rw [hTake]
    rfl
  have hLength : ((Q 3).take 10).length+((Q 3).drop 10).length=(Q 3).length := by
    simpa only [List.length_append] using
      congrArg List.length (List.take_append_drop 10 (Q 3))
  have hSameLength := hs.length_one_three
  have hSize : 10≤(Q 1).length := by omega
  obtain ⟨_,_,hMember,hCheck,_,_⟩ :=
    (phase1_arbitrary_annotated_cut Q B n 10 hParent hSize).2
  have hFixedMember : OriginalOneEndpoint Q 10∈
      prefixPreimagesWithPorts query7187Target [] 1 0 1 0 4 := by
    simpa only [hTake] using hMember
  have hAlternatives : OriginalOneEndpoint Q 10∈query7187Alternatives :=
    query7187_terminal_row_mem (OriginalOneEndpoint Q 10) hFixedMember hCheck
  have hCompatible :=
    (phase1_phase3_endpoint_compatibility Q B n 10 hParent hSize).2.compatible
  have hZero : exitCarry ((Q 3).drop 10).reverse 1=0 :=
    hCompatible.1 (query7187_low_seam (OriginalOneEndpoint Q 10) hAlternatives)
  exact ⟨hParent,hAlternatives,hZero⟩

theorem closing_phase3_saved7187_source_zero
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 3).take 10=query7187Target) :
    ClosingOpeningWholeState Q B n ∧
      OriginalOneEndpoint Q 10∈query7187Alternatives ∧
      exitCarry ((Q 3).drop 10).reverse 1=0 := by
  obtain ⟨_,hAlternatives,hZero⟩ :=
    phase3_saved7187_source_zero Q B n hWhole.1.1 hTake
  exact ⟨hWhole,hAlternatives,hZero⟩

theorem closing_phase3_saved7187_source_one_impossible
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hOriginal : OriginalThreeEndpoint Q 10=(query7187Target,1,image)) :
    False := by
  have hTake : (Q 3).take 10=query7187Target :=
    congrArg (fun row : EndpointRow => row.1) hOriginal
  have hZero := (closing_phase3_saved7187_source_zero Q B n hWhole hTake).2.2
  have hOne : exitCarry ((Q 3).drop 10).reverse 1=1 :=
    congrArg (fun row : EndpointRow => row.2.1) hOriginal
  omega

#print axioms query7187_low_seam
#print axioms phase3_saved7187_source_zero
#print axioms closing_phase3_saved7187_source_zero
#print axioms closing_phase3_saved7187_source_one_impossible

end PhaseOneThreeSaved7187SourceZeroActual
end UniformCapLeftTailDynamics
