import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q11Coverage
import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q11TwoTerminalOneSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q11SecondBranchSameWord
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenThirteenEndpointCompatibility

/-! Original saved query642 is connected to the SAME whole Q/B/n.
The cut10 annotation retains the complete phase12 equality and both
actual endpoints. The twelve remaining rows preserve both image ports.
No B581 Q13 finite-cover assertion is introduced. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open PhaseElevenThirteenSameWordPredecessor
open PhaseElevenThirteenCarryAnnotatedPredecessor
open PhaseElevenThirteenEndpointCompatibility ClosingOpeningSameWordPredecessor
open PhaseSixteenEighteenB581ForwardSources PhaseThirteenCommonSixTerminalCut
open B581Row107Q11FourElevenExclusion B581Row107Q11ZeroElevenExclusion
open B581Row107Q11TwoTerminalOneSameWord
open B581Row107Q11SecondBranchBounds B581Row107Q11SecondBranchSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107OriginalQ11Coverage

abbrev OriginalRow107EndpointCoverage
    (Q : Nat → List Nat) (B : List Nat) : Prop :=
  PhaseElevenThirteenCarryAnnotatedPrefix Q B 10 ∧
    PhaseElevenSourceEndpoint Q 10∈B581Row107Q11Coverage.savedOutputs

def remainingSixWordRows : List EndpointRow :=
  [([9,13,1,8,7,9,13,10,4,16],0,0),
   ([9,13,1,8,7,9,13,10,4,16],0,1),
   ([9,13,1,8,7,9,13,14,10,1],0,0),
   ([9,13,1,8,7,9,13,14,10,1],0,1),
   ([9,13,1,8,7,9,13,14,10,5],1,0),
   ([9,13,1,8,7,9,13,14,10,5],1,1),
   ([9,13,1,8,7,9,13,14,14,11],0,0),
   ([9,13,1,8,7,9,13,14,14,11],0,1),
   ([9,13,5,13,17,9,3,5,0,16],0,0),
   ([9,13,5,13,17,9,3,5,0,16],0,1),
   ([9,13,5,13,17,9,3,5,5,6],0,0),
   ([9,13,5,13,17,9,3,5,5,6],0,1)]

theorem closing_row107_original_q11_coverage
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hC10 : (Q 13).take 10=q13B581Row107) :
    ClosingOpeningWholeState Q B n ∧ OriginalRow107EndpointCoverage Q B := by
  have hOld : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hPrefix : (Q 13).take 10=B581Row107Q11Coverage.savedTarget := hC10
  have hTakeLength : ((Q 13).take 10).length=10 := congrArg List.length hPrefix
  have hSize13 : 10≤(Q 13).length := by
    calc
      10=((Q 13).take 10).length := hTakeLength.symm
      _≤(Q 13).length := List.length_take_le' 10 (Q 13)
  have hCut := phase11_phase13_predecessor_prefix Q B 10 hOld.1 hSize13
  have hAnnotated := phase11_phase13_carry_annotated_prefix Q B 10 hCut
  have hData := hAnnotated
  rcases hData with ⟨_,_,_,_,_,_,_,_,_,_,_,hMember,hKeep⟩
  have hMember11 : PhaseElevenSourceEndpoint Q 10∈
      invWithPorts B581Row107Q11Coverage.savedTarget [] 1 1 2 := by
    simpa only [PhaseElevenSourceEndpoint,hPrefix] using hMember
  have hKeep11 : terminal16ExactPrefixPossible
      (PhaseElevenSourceEndpoint Q 10).1 6
      (PhaseElevenSourceEndpoint Q 10).2.1=true := hKeep
  have hRows := B581Row107Q11Coverage.saved_query642_coverage
    (PhaseElevenSourceEndpoint Q 10) hMember11 hKeep11
  exact ⟨hWhole,hAnnotated,hRows⟩

theorem closing_b581_row107_original_six_q11_rows
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107) :
    ClosingOpeningWholeState Q B n ∧ OriginalRow107EndpointCoverage Q B ∧
      PhaseElevenSourceEndpoint Q 10∈remainingSixWordRows := by
  have hCoverage := closing_row107_original_q11_coverage Q B n hWhole hC10
  have hFirst := closing_b581_row107_excludes_q11_two_terminal_one_prefixes
    Q B n hWhole hB9 hC10
  have hSecond := closing_q11_second_branch_terminal_restrictions Q B n hWhole
  have hNoZero : ((Q 11).take 10).take 8≠q11SecondBranchZero := by
    intro hZero
    have hEight : (Q 11).take 8=q11SecondBranchZero := by
      simpa only [List.take_take] using hZero
    exact hSecond.2.1 hEight
  have hTransfer : B581Row107Q11Coverage.savedOutputs.all
      (fun row => decide
        ((row.1≠q11FourElevenPrefix ∧ row.1≠q11ZeroElevenPrefix ∧
          row.1.take 8≠q11SecondBranchZero ∧ row.1≠q11SecondBranchFiveFiveOne) →
          row∈remainingSixWordRows))=true := by
    decide +kernel
  have hRow := of_decide_eq_true
    ((List.all_eq_true.mp hTransfer) (PhaseElevenSourceEndpoint Q 10) hCoverage.2.2)
  have hSix : PhaseElevenSourceEndpoint Q 10∈remainingSixWordRows :=
    hRow ⟨hFirst.2.1,hFirst.2.2,hNoZero,hSecond.2.2⟩
  exact ⟨hWhole,hCoverage.2,hSix⟩

#print axioms closing_row107_original_q11_coverage
#print axioms closing_b581_row107_original_six_q11_rows
end B581Row107OriginalQ11Coverage
end UniformCapLeftTailDynamics
