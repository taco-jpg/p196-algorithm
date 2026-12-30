import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenQuery663Coverage
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenQuery652EmptyCoverage
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenQuery1764EmptyCoverage
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenQuery2819EmptyCoverage
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenFifteenSeededCarryAnnotatedPredecessor
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenQuery1768SourceEndpoint

/-! Exclusion of the original B663 nine-prefix under the SAME complete parent.
All five original Q13 endpoint occurrences are retained. The first three
have complete raw-empty Q11 covers; the last two have original source zero
and contradict the declared Q1768 source-one supplier. The original parent
index n is independent of the new Q13 cut10 and B cut9. No graph marginal,
empirical row count, or physical-existence assertion is a premise.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open CarryAnnotatedPrefixInverse
open PhaseTwelveFourteenSameWordTerminalState
open PhaseTwelveFourteenSameWordPredecessor
open PhaseThirteenFifteenCarryAnnotatedPredecessor
open PhaseThirteenFifteenSeededCarryAnnotatedPredecessor
open PhaseElevenThirteenSameWordPredecessor
open PhaseElevenThirteenCarryAnnotatedPredecessor
open ClosingOpeningSameWordPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingB663ActualExclusion

theorem phase13_raw_empty_ten_prefix_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (ys : List Nat) (hLength : ys.length=10)
    (hEmpty : ∀ result, result∈invWithPorts ys [] 1 1 2 → False)
    (hPrefix : (Q 13).take 10=ys) : False := by
  have hOld : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hTakeLength : ((Q 13).take 10).length=10 :=
    (congrArg List.length hPrefix).trans hLength
  have hSize13 : 10≤(Q 13).length := by
    calc
      10=((Q 13).take 10).length := hTakeLength.symm
      _≤(Q 13).length := List.length_take_le' 10 (Q 13)
  have hCutParent := phase11_phase13_predecessor_prefix Q B 10 hOld.1 hSize13
  have hAnnotated := phase11_phase13_carry_annotated_prefix Q B 10 hCutParent
  rcases hAnnotated with
    ⟨_,_,_,_,_,_,_,_,_,_,_,hMember,_⟩
  apply hEmpty
    ((Q 11).take 10,exitCarry ((Q 11).drop 10).reverse 1,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 11) 1 1).drop 10).reverse 0)
  simpa only [hPrefix] using hMember

theorem closing_b663_original_endpoint_coverage
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB : B.take 9=PhaseThirteenQuery663Coverage.savedB) :
    ClosingOpeningWholeState Q B n ∧
    PhaseThirteenFifteenSeededCarryAnnotatedPrefix Q B 9 ∧
    phase13EndpointRow Q 9∈PhaseThirteenQuery663Coverage.savedOutputs := by
  have hOld : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hState : PhaseTwelveFourteenSameWordState Q B := hOld.1.1
  have hTakeLength : (B.take 9).length=9 := congrArg List.length hB
  have hSizeB : 9≤B.length := by
    calc
      9=(B.take 9).length := hTakeLength.symm
      _≤B.length := List.length_take_le' 9 B
  have hCut := phase12_phase14_predecessor_prefix Q B 9 hState hSizeB
  have hAnnotated := phase13_phase15_carry_annotated_prefix Q B 9 hCut
  have hSeeded := phase13_phase15_seeded_carry_annotated_prefix Q B 9 hAnnotated
  have hMember :
      phase13EndpointRow Q 9∈
        invWithPorts PhaseThirteenQuery663Coverage.savedTarget [2] 0 0 7 ++
        invWithPorts PhaseThirteenQuery663Coverage.savedTarget [6] 0 0 7 := by
    simpa only [hB,PhaseThirteenQuery663Coverage.savedTarget] using hSeeded.2.2.1
  have hTerminal := (List.mem_filter.mp hSeeded.2.2.2).2
  have hRows := PhaseThirteenQuery663Coverage.saved_query663_coverage
    (phase13EndpointRow Q 9) hMember hTerminal
  exact ⟨hWhole,hSeeded,hRows⟩

theorem closing_b663_prefix_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB : B.take 9=PhaseThirteenQuery663Coverage.savedB) : False := by
  have hRows := (closing_b663_original_endpoint_coverage Q B n hWhole hB).2.2
  have hFive :
      phase13EndpointRow Q 9=([2,7,10,10,13,5,15,4,3,9],1,0) ∨
      phase13EndpointRow Q 9=([2,7,10,10,13,5,15,4,3,14],1,0) ∨
      phase13EndpointRow Q 9=([2,7,10,10,13,5,15,9,3,4],1,0) ∨
      phase13EndpointRow Q 9=([2,7,10,10,13,5,15,9,3,9],0,0) ∨
      phase13EndpointRow Q 9=([2,7,10,10,13,5,15,9,3,9],0,1) := by
    simpa only [PhaseThirteenQuery663Coverage.savedOutputs,
      List.mem_cons,List.not_mem_nil,or_false] using hRows
  rcases hFive with hFirst | hSecond | hThird | hFourth | hFifth
  · have hPrefix :
        (Q 13).take 10=PhaseElevenQuery1764EmptyCoverage.savedTarget :=
      congrArg (fun row : EndpointRow => row.1) hFirst
    exact phase13_raw_empty_ten_prefix_impossible Q B n hWhole
      PhaseElevenQuery1764EmptyCoverage.savedTarget (by rfl)
      PhaseElevenQuery1764EmptyCoverage.saved_query1764_impossible hPrefix
  · have hPrefix :
        (Q 13).take 10=PhaseElevenQuery2819EmptyCoverage.savedTarget :=
      congrArg (fun row : EndpointRow => row.1) hSecond
    exact phase13_raw_empty_ten_prefix_impossible Q B n hWhole
      PhaseElevenQuery2819EmptyCoverage.savedTarget (by rfl)
      PhaseElevenQuery2819EmptyCoverage.saved_query2819_impossible hPrefix
  · have hPrefix :
        (Q 13).take 10=PhaseElevenQuery652EmptyCoverage.savedTarget :=
      congrArg (fun row : EndpointRow => row.1) hThird
    exact phase13_raw_empty_ten_prefix_impossible Q B n hWhole
      PhaseElevenQuery652EmptyCoverage.savedTarget (by rfl)
      PhaseElevenQuery652EmptyCoverage.saved_query652_impossible hPrefix
  · have hPrefix : (Q 13).take 10=PhaseThirteenQuery1768SourceEndpoint.cPrefix :=
      congrArg (fun row : EndpointRow => row.1) hFourth
    have hSourceZero : exitCarry ((Q 13).drop 10).reverse 0=0 :=
      congrArg (fun row : EndpointRow => row.2.1) hFourth
    exact PhaseThirteenQuery1768SourceEndpoint.phase13_query1768_source_zero_impossible
      Q B n hWhole hPrefix hSourceZero
  · have hPrefix : (Q 13).take 10=PhaseThirteenQuery1768SourceEndpoint.cPrefix :=
      congrArg (fun row : EndpointRow => row.1) hFifth
    have hSourceZero : exitCarry ((Q 13).drop 10).reverse 0=0 :=
      congrArg (fun row : EndpointRow => row.2.1) hFifth
    exact PhaseThirteenQuery1768SourceEndpoint.phase13_query1768_source_zero_impossible
      Q B n hWhole hPrefix hSourceZero

theorem closing_b663_prefix_exclusion
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) :
    ClosingOpeningWholeState Q B n ∧
    B.take 9≠PhaseThirteenQuery663Coverage.savedB := by
  exact ⟨hWhole,fun hB => closing_b663_prefix_impossible Q B n hWhole hB⟩

#print axioms UniformCapLeftTailDynamics.ClosingB663ActualExclusion.phase13_raw_empty_ten_prefix_impossible
#print axioms UniformCapLeftTailDynamics.ClosingB663ActualExclusion.closing_b663_original_endpoint_coverage
#print axioms UniformCapLeftTailDynamics.ClosingB663ActualExclusion.closing_b663_prefix_impossible
#print axioms UniformCapLeftTailDynamics.ClosingB663ActualExclusion.closing_b663_prefix_exclusion
end ClosingB663ActualExclusion
end UniformCapLeftTailDynamics
