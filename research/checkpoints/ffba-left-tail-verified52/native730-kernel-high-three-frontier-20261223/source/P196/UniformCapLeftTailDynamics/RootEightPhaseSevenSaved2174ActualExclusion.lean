import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenArbitraryAnnotatedCut
import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveArbitraryAnnotatedCut
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenMemoizedFilteredQuery2174
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveMemoizedFilteredQuery62

/-! A whole-parent exclusion from both complete original saved inverse covers.
The original Q/B/n parent is unchanged; ten is an independent actual cut.
Q7 strict/full alternatives and both original Q5 rows remain in the covers.
No projected graph mask is a completeness premise. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open CarryAnnotatedPrefixInverse
open ClosingOpeningSameWordPredecessor
open PhaseSevenAnnotatedTerminalPrefix PhaseSevenArbitraryAnnotatedCut
open PhaseThreeFiveArbitraryAnnotatedCut PhaseThreeFiveEndpointCompatibility
open PhaseFiveSevenEndpointCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSevenSaved2174ActualExclusion

def savedV : List Nat := [13,12,11,12,11,9,11,9,2,9]

theorem saved_pair_rows_incompatible
    (five : EndpointRow) (hFive : five∈Q5MemoizedFilteredQuery62.savedOutputs) :
    ¬ PhaseFiveSevenEndpointCompatible five (savedV,0,0) := by
  simp only [Q5MemoizedFilteredQuery62.savedOutputs,List.mem_cons,
    List.not_mem_nil,or_false] at hFive
  rcases hFive with rfl | rfl <;> decide

theorem phase9_saved2174_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 9).take 10=Q7MemoizedFilteredQuery2174.savedTarget) :
    False := by
  have hTakeLength : ((Q 9).take 10).length=10 := by
    rw [hPrefix]
    rfl
  have hk9 : 10≤(Q 9).length := by
    rw [←hTakeLength]
    exact List.length_take_le' 10 (Q 9)
  have hSeven :=
    (phase7_arbitrary_annotated_cut Q B n 10 hWhole.1.1.1.1.1 hk9).2
  have hVMember :
      PhaseSevenExtendedEndpoint Q 10∈Q7MemoizedFilteredQuery2174.savedOutputs :=
    Q7MemoizedFilteredQuery2174.saved_query2174_memoized_coverage
      (PhaseSevenExtendedEndpoint Q 10)
      (by simpa only [hPrefix] using hSeven.raw) hSeven.checked
  have hVRow : PhaseSevenExtendedEndpoint Q 10=(savedV,0,0) := by
    simpa only [Q7MemoizedFilteredQuery2174.savedOutputs,savedV,
      List.mem_cons,List.not_mem_nil,or_false] using hVMember
  have hVPrefix : (phaseSevenExtension Q).take 10=savedV :=
    congrArg (fun row : EndpointRow => row.1) hVRow
  have hVPrefix9 : (phaseSevenExtension Q).take 9=savedV.take 9 := by
    simpa only [List.take_take] using
      congrArg (fun xs : List Nat => xs.take 9) hVPrefix
  have hPhysical :=
    (phase7_arbitrary_physical_prefix Q B n 9 hWhole.1.1.1.1.1 hk9).2
  have hQ7 : (Q 7).take 10=Q5MemoizedFilteredQuery62.savedTarget :=
    hPhysical.trans (congrArg (fun xs : List Nat => 8::xs) hVPrefix9)
  have hCuts := phase3_phase5_arbitrary_annotated_cuts
    Q B n 10 hWhole.1.1.1 hSeven.physical_length
  have hFive := hCuts.2.2.1
  have hFiveMember :
      PhaseFiveTargetEndpoint Q 10∈Q5MemoizedFilteredQuery62.savedOutputs := by
    apply Q5MemoizedFilteredQuery62.saved_query62_memoized_coverage
    · simpa only [PhaseFiveTargetEndpoint,hQ7] using hFive.2.2.1
    · exact hFive.2.2.2.1
  have hCompatible :=
    (closing_phase5_phase7_endpoint_compatibility Q B n 10 hWhole hFive.1).2.compatible
  exact saved_pair_rows_incompatible (PhaseFiveTargetEndpoint Q 10) hFiveMember
    (by simpa only [hVRow] using hCompatible)

theorem closing_saved_q7_query2174_exclusion
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) :
    ClosingOpeningWholeState Q B n ∧
      (Q 9).take 10≠Q7MemoizedFilteredQuery2174.savedTarget := by
  exact ⟨hWhole,fun hPrefix => phase9_saved2174_impossible Q B n hWhole hPrefix⟩

#print axioms saved_pair_rows_incompatible
#print axioms phase9_saved2174_impossible
#print axioms closing_saved_q7_query2174_exclusion
end PhaseSevenSaved2174ActualExclusion
end UniformCapLeftTailDynamics
