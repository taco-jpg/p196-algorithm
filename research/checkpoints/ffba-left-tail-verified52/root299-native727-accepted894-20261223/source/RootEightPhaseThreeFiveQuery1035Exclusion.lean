import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveArbitraryAnnotatedCut
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveMemoizedFilteredQuery1035
import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeMemoizedFilteredQuery505
import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeMemoizedFilteredQuery567
import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeMemoizedFilteredQuery1470
import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeMemoizedFilteredQuery2986

/-! Complete original Q7-prefix exclusion for saved Q5 query1035.
Every original Q5 endpoint alternative and all four original Q3 inverse
covers are retained. The surviving singleton contradicts the SAME actual
phase4 residual carry. The original parent n is independent of cut10.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open CarryAnnotatedPrefixInverse CarryAnnotatedFilteredDAGCoverage
open TerminalSixteenExactReversePrefixBounds
open PhaseThreeFiveSameWordPredecessor ClosingOpeningSameWordPredecessor
open PhaseThreeFiveEndpointCompatibility PhaseThreeFiveArbitraryAnnotatedCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThreeFiveQuery1035Exclusion

def query1035Seven : List Nat := [8,13,12,11,13,18,4,13,17,18]

theorem query1035_original_pair_impossible
    (three five : EndpointRow)
    (hFive : five∈Q5MemoizedFilteredQuery1035.savedOutputs)
    (hThree : three∈invWithPorts five.1 [] 1 1 1)
    (hCheck : terminal16ExactPrefixPossible three.1 4 three.2.1=true)
    (hCompatible : PhaseThreeFiveEndpointCompatible three five) :
    False := by
  simp only [Q5MemoizedFilteredQuery1035.savedOutputs,
    List.mem_cons,List.not_mem_nil,or_false] at hFive
  rcases hFive with rfl | rfl | rfl | rfl | rfl
  · have hEmpty := Q3MemoizedFilteredQuery505.saved_query505_memoized_coverage
      three hThree hCheck
    simpa only [Q3MemoizedFilteredQuery505.savedOutputs,List.not_mem_nil] using hEmpty
  · have hOnly := Q3MemoizedFilteredQuery567.saved_query567_memoized_coverage
      three hThree hCheck
    have hEqual : three=([10,14,12,12,13,7,9,12,6,9],1,0) := by
      simpa only [Q3MemoizedFilteredQuery567.savedOutputs,
        List.mem_cons,List.not_mem_nil,or_false] using hOnly
    subst three
    have hWrong : (0 : Nat)=1 := hCompatible.2 (by decide)
    omega
  · have hEmpty := Q3MemoizedFilteredQuery1470.saved_query1470_memoized_coverage
      three hThree hCheck
    simpa only [Q3MemoizedFilteredQuery1470.savedOutputs,List.not_mem_nil] using hEmpty
  · have hEmpty := Q3MemoizedFilteredQuery2986.saved_query2986_memoized_coverage
      three hThree hCheck
    simpa only [Q3MemoizedFilteredQuery2986.savedOutputs,List.not_mem_nil] using hEmpty
  · have hEmpty := Q3MemoizedFilteredQuery2986.saved_query2986_memoized_coverage
      three hThree hCheck
    simpa only [Q3MemoizedFilteredQuery2986.savedOutputs,List.not_mem_nil] using hEmpty


theorem phase3_phase5_query1035_seven_prefix_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseThreeFiveWholeState Q B n)
    (hSeven : (Q 7).take 10=query1035Seven) : False := by
  have hTakeLength : ((Q 7).take 10).length=10 := by
    rw [hSeven]
    rfl
  have hTakeBound := List.length_take_le' 10 (Q 7)
  have hkSeven : 10≤(Q 7).length := by omega
  obtain ⟨_,hThree,hFive,hData⟩ :=
    phase3_phase5_arbitrary_annotated_cuts Q B n 10 hParent hkSeven
  rcases hThree with ⟨hkThree,hThreeMem,hThreeCheck,hThreeFiltered,hFullThree⟩
  rcases hFive with ⟨hkFive,hCarry,hFiveMem,hFiveCheck,hFiveFiltered,hFullFive⟩
  have hFiveRows :
      PhaseFiveTargetEndpoint Q 10∈Q5MemoizedFilteredQuery1035.savedOutputs :=
    Q5MemoizedFilteredQuery1035.saved_query1035_memoized_coverage
      (PhaseFiveTargetEndpoint Q 10)
      (by simpa only [PhaseFiveTargetEndpoint,hSeven,query1035Seven] using hFiveMem)
      (by simpa only [PhaseFiveTargetEndpoint] using hFiveCheck)
  exact query1035_original_pair_impossible
    (PhaseThreeSourceEndpoint Q 10) (PhaseFiveTargetEndpoint Q 10) hFiveRows
    (by simpa only [PhaseThreeSourceEndpoint,PhaseFiveTargetEndpoint] using hThreeMem)
    (by simpa only [PhaseThreeSourceEndpoint] using hThreeCheck)
    hData.compatible

theorem closing_query1035_seven_prefix_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hSeven : (Q 7).take 10=query1035Seven) : False :=
  phase3_phase5_query1035_seven_prefix_impossible Q B n hWhole.1.1.1 hSeven

#print axioms query1035_original_pair_impossible
#print axioms phase3_phase5_query1035_seven_prefix_impossible
#print axioms closing_query1035_seven_prefix_impossible
end PhaseThreeFiveQuery1035Exclusion
end UniformCapLeftTailDynamics
