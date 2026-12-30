import P196.UniformCapLeftTailDynamics.RootEightB581Row107OriginalQ11Coverage
import P196.UniformCapLeftTailDynamics.RootEightQ11NineThirteenOneEightSevenSameWord

/-! Original query642 retains only the two second-branch words after
the complete shared-prefix obstruction. Both original image endpoints
are retained for each word. The original whole Q/B/n and cut10 endpoint
record are returned unchanged. No new inverse evaluation or Q13 cover.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open CarryAnnotatedPrefixInverse
open ClosingOpeningSameWordPredecessor
open PhaseElevenThirteenEndpointCompatibility
open PhaseSixteenEighteenB581ForwardSources PhaseThirteenCommonSixTerminalCut
open B581Row107OriginalQ11Coverage Q11NineThirteenOneEightSevenSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107TwoQ11Rows

def remainingTwoWordRows : List EndpointRow :=
  [([9,13,5,13,17,9,3,5,0,16],0,0),
   ([9,13,5,13,17,9,3,5,0,16],0,1),
   ([9,13,5,13,17,9,3,5,5,6],0,0),
   ([9,13,5,13,17,9,3,5,5,6],0,1)]

theorem closing_b581_row107_original_two_q11_rows
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107) :
    ClosingOpeningWholeState Q B n ∧ OriginalRow107EndpointCoverage Q B ∧
      PhaseElevenSourceEndpoint Q 10∈remainingTwoWordRows := by
  have hSix := closing_b581_row107_original_six_q11_rows Q B n hWhole hB9 hC10
  have hFive := (closing_q11_shared_five_impossible Q B n hWhole).2
  have hNoShared : ((Q 11).take 10).take 5≠[9,13,1,8,7] := by
    intro hBad
    apply hFive
    simpa only [List.take_take] using hBad
  have hTransfer : remainingSixWordRows.all
      (fun row => decide
        (row.1.take 5≠[9,13,1,8,7] → row∈remainingTwoWordRows))=true := by
    decide +kernel
  have hRow := of_decide_eq_true
    ((List.all_eq_true.mp hTransfer) (PhaseElevenSourceEndpoint Q 10) hSix.2.2)
  exact ⟨hWhole,hSix.2.1,hRow hNoShared⟩

#print axioms closing_b581_row107_original_two_q11_rows
end B581Row107TwoQ11Rows
end UniformCapLeftTailDynamics
