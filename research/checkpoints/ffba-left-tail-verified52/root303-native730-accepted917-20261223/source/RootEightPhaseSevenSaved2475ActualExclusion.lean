import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenArbitraryAnnotatedCut
import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveArbitraryAnnotatedCut
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenMemoizedFilteredQuery2475
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveMemoizedFilteredQuery142
import P196.UniformCapLeftTailDynamics.RootEightPhaseFiveMemoizedFilteredQuery418

/-! A same-parent exclusion using all original Query2475 alternatives.
The two V rows select their own original Q5 queries142/418.
Every source/image endpoint and the strict/full terminal disjunction are retained.
The original Q/B/n parent is unchanged; ten is an independent actual cut.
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
namespace PhaseSevenSaved2475ActualExclusion

def savedV142 : List Nat := [13,12,16,8,9,3,6,8,4,9]
def savedV418 : List Nat := [13,12,16,8,9,7,11,13,8,9]

theorem saved_pair142_rows_incompatible
    (five : EndpointRow) (hFive : five∈Q5MemoizedFilteredQuery142.savedOutputs) :
    ¬ PhaseFiveSevenEndpointCompatible five (savedV142,0,0) := by
  simp only [Q5MemoizedFilteredQuery142.savedOutputs,List.mem_cons,
    List.not_mem_nil,or_false] at hFive
  rcases hFive with rfl | rfl | rfl <;> decide

theorem saved_pair418_rows_incompatible
    (five : EndpointRow) (hFive : five∈Q5MemoizedFilteredQuery418.savedOutputs) :
    ¬ PhaseFiveSevenEndpointCompatible five (savedV418,0,0) := by
  simp only [Q5MemoizedFilteredQuery418.savedOutputs,List.mem_cons,
    List.not_mem_nil,or_false] at hFive
  rcases hFive with rfl
  decide

theorem phase9_saved2475_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 9).take 10=Q7MemoizedFilteredQuery2475.savedTarget) :
    False := by
  have hTakeLength : ((Q 9).take 10).length=10 :=
    congrArg List.length hPrefix
  have hk9 : 10≤(Q 9).length := by
    rw [←hTakeLength]
    exact List.length_take_le' 10 (Q 9)
  have hSeven :=
    (phase7_arbitrary_annotated_cut Q B n 10 hWhole.1.1.1.1.1 hk9).2
  have hVMember :
      PhaseSevenExtendedEndpoint Q 10∈Q7MemoizedFilteredQuery2475.savedOutputs :=
    Q7MemoizedFilteredQuery2475.saved_query2475_memoized_coverage
      (PhaseSevenExtendedEndpoint Q 10)
      (by simpa only [hPrefix] using hSeven.raw) hSeven.checked
  have hVRows :
      PhaseSevenExtendedEndpoint Q 10=(savedV142,0,0) ∨
      PhaseSevenExtendedEndpoint Q 10=(savedV418,0,0) := by
    simpa only [Q7MemoizedFilteredQuery2475.savedOutputs,savedV142,savedV418,
      List.mem_cons,List.not_mem_nil,or_false] using hVMember
  have hPhysical :=
    (phase7_arbitrary_physical_prefix Q B n 9 hWhole.1.1.1.1.1 hk9).2
  have hCuts := phase3_phase5_arbitrary_annotated_cuts
    Q B n 10 hWhole.1.1.1 hSeven.physical_length
  have hFive := hCuts.2.2.1
  have hCompatible :=
    (closing_phase5_phase7_endpoint_compatibility Q B n 10 hWhole hFive.1).2.compatible
  rcases hVRows with hVRow | hVRow
  · have hVPrefix : (phaseSevenExtension Q).take 10=savedV142 :=
      congrArg (fun row : EndpointRow => row.1) hVRow
    have hVPrefix9 : (phaseSevenExtension Q).take 9=savedV142.take 9 := by
      simpa only [List.take_take] using
        congrArg (fun xs : List Nat => xs.take 9) hVPrefix
    have hQ7 : (Q 7).take 10=Q5MemoizedFilteredQuery142.savedTarget :=
      hPhysical.trans (congrArg (fun xs : List Nat => 8::xs) hVPrefix9)
    have hFiveMember :
        PhaseFiveTargetEndpoint Q 10∈Q5MemoizedFilteredQuery142.savedOutputs := by
      apply Q5MemoizedFilteredQuery142.saved_query142_memoized_coverage
      · simpa only [PhaseFiveTargetEndpoint,hQ7] using hFive.2.2.1
      · exact hFive.2.2.2.1
    exact saved_pair142_rows_incompatible (PhaseFiveTargetEndpoint Q 10) hFiveMember
      (by simpa only [hVRow] using hCompatible)
  · have hVPrefix : (phaseSevenExtension Q).take 10=savedV418 :=
      congrArg (fun row : EndpointRow => row.1) hVRow
    have hVPrefix9 : (phaseSevenExtension Q).take 9=savedV418.take 9 := by
      simpa only [List.take_take] using
        congrArg (fun xs : List Nat => xs.take 9) hVPrefix
    have hQ7 : (Q 7).take 10=Q5MemoizedFilteredQuery418.savedTarget :=
      hPhysical.trans (congrArg (fun xs : List Nat => 8::xs) hVPrefix9)
    have hFiveMember :
        PhaseFiveTargetEndpoint Q 10∈Q5MemoizedFilteredQuery418.savedOutputs := by
      apply Q5MemoizedFilteredQuery418.saved_query418_memoized_coverage
      · simpa only [PhaseFiveTargetEndpoint,hQ7] using hFive.2.2.1
      · exact hFive.2.2.2.1
    exact saved_pair418_rows_incompatible (PhaseFiveTargetEndpoint Q 10) hFiveMember
      (by simpa only [hVRow] using hCompatible)

theorem closing_saved_q7_query2475_exclusion
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) :
    ClosingOpeningWholeState Q B n ∧
      (Q 9).take 10≠Q7MemoizedFilteredQuery2475.savedTarget := by
  exact ⟨hWhole,fun hPrefix => phase9_saved2475_impossible Q B n hWhole hPrefix⟩

#print axioms saved_pair142_rows_incompatible
#print axioms saved_pair418_rows_incompatible
#print axioms phase9_saved2475_impossible
#print axioms closing_saved_q7_query2475_exclusion
end PhaseSevenSaved2475ActualExclusion
end UniformCapLeftTailDynamics
