import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenQuery537Coverage
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenQuery2931Coverage
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenQuery2930EmptyCoverage
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenThirteenTwoEightExclusion
import P196.UniformCapLeftTailDynamics.RootEightClosingB663ActualExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537Q11PositiveOriginalExclusion

/-! Attach the complete original B537 Q13/Q11 covers to the SAME actual parent.
The original parameter n is retained. The new seeded Q13 cut is9, giving
the original Q13 ten-prefix, and the new Q11 cut is10.
The [2,8] alternative uses the accepted SAME-B parent theorem. The [6,14,0]
alternative uses the accepted generic raw-empty consumer with the new2930 cover.
All original memberships precede the raw32 removal. The final two-row result
retains the genuine ReturningLeftCap and high-three entrance hypotheses.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open CarryAnnotatedPrefixInverse
open TerminalSixteenExactReversePrefixBounds
open PhaseTwelveFourteenSameWordTerminalState
open PhaseTwelveFourteenSameWordPredecessor
open PhaseThirteenFifteenCarryAnnotatedPredecessor
open PhaseThirteenFifteenSeededCarryAnnotatedPredecessor
open PhaseElevenThirteenSameWordPredecessor
open PhaseElevenThirteenCarryAnnotatedPredecessor
open PhaseElevenThirteenEndpointCompatibility
open PhaseElevenThirteenTwoEightExclusion
open ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537Q11PositiveResidualSources B537Q11PositiveOriginalExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalEndpointRestriction

def b537Q11ZeroFirstRow : EndpointRow :=
  ([9,11,10,4,3,10,17,12,11,14],0,1)

def b537Q11ZeroSecondRow : EndpointRow :=
  ([9,11,10,8,13,10,3,7,12,9],0,1)

abbrev B537OriginalEndpointCoverage
    (Q : Nat → List Nat) (B : List Nat) : Prop :=
  PhaseThirteenFifteenSeededCarryAnnotatedPrefix Q B 9 ∧
    phase13EndpointRow Q 9∈PhaseThirteenQuery537Coverage.savedOutputs ∧
    PhaseElevenThirteenCarryAnnotatedPrefix Q B 10 ∧
    PhaseThirteenTargetEndpoint Q 10=b537Q13FirstRow ∧
    PhaseElevenSourceEndpoint Q 10∈PhaseElevenQuery2931Coverage.savedOutputs

theorem closing_b537_original_q13_q11_coverage
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b537Prefix) :
    ClosingOpeningWholeState Q B n ∧ B537OriginalEndpointCoverage Q B := by
  have hOld : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hState : PhaseTwelveFourteenSameWordState Q B := hOld.1.1
  have hB : B.take 9=PhaseThirteenQuery537Coverage.savedB := hB9
  have hTakeLength : (B.take 9).length=9 := congrArg List.length hB
  have hSizeB : 9≤B.length := by
    calc
      9=(B.take 9).length := hTakeLength.symm
      _≤B.length := List.length_take_le' 9 B
  have hCut13 := phase12_phase14_predecessor_prefix Q B 9 hState hSizeB
  have hAnnotated13 := phase13_phase15_carry_annotated_prefix Q B 9 hCut13
  have hSeeded := phase13_phase15_seeded_carry_annotated_prefix Q B 9 hAnnotated13
  have hMember13 :
      phase13EndpointRow Q 9∈
        invWithPorts PhaseThirteenQuery537Coverage.savedTarget [2] 0 0 7 ++
        invWithPorts PhaseThirteenQuery537Coverage.savedTarget [6] 0 0 7 := by
    simpa only [hB,PhaseThirteenQuery537Coverage.savedTarget] using hSeeded.2.2.1
  have hTerminal13 := (List.mem_filter.mp hSeeded.2.2.2).2
  have hRows13 := PhaseThirteenQuery537Coverage.saved_query537_coverage
    (phase13EndpointRow Q 9) hMember13 hTerminal13
  have hThree13 :
      phase13EndpointRow Q 9=b537Q13FirstRow ∨
      phase13EndpointRow Q 9=([2,8,15,10,6,4,8,13,10,14],0,1) ∨
      phase13EndpointRow Q 9=([6,14,0,10,16,8,8,13,10,14],0,1) := by
    simpa only [PhaseThirteenQuery537Coverage.savedOutputs,
      b537Q13FirstRow,b537Q13FirstPrefix,
      List.mem_cons,List.not_mem_nil,or_false] using hRows13
  have hFirst13 : phase13EndpointRow Q 9=b537Q13FirstRow := by
    rcases hThree13 with hFirst | hSecond | hThird
    · exact hFirst
    · have hPrefix10 : (Q 13).take 10=[2,8,15,10,6,4,8,13,10,14] :=
        congrArg (fun row : EndpointRow => row.1) hSecond
      have hPrefix2 := congrArg (fun xs : List Nat => xs.take 2) hPrefix10
      rw [List.take_take] at hPrefix2
      have hNoTwoEight := (phase11_parent_excludes_phase13_two_eight Q B hOld.1).2
      exact False.elim (hNoTwoEight hPrefix2)
    · have hPrefix10 : (Q 13).take 10=PhaseElevenQuery2930EmptyCoverage.savedTarget :=
        congrArg (fun row : EndpointRow => row.1) hThird
      exact False.elim
        (ClosingB663ActualExclusion.phase13_raw_empty_ten_prefix_impossible
          Q B n hWhole PhaseElevenQuery2930EmptyCoverage.savedTarget (by rfl)
          PhaseElevenQuery2930EmptyCoverage.saved_query2930_impossible hPrefix10)
  have hCrow : PhaseThirteenTargetEndpoint Q 10=b537Q13FirstRow := by
    simpa only [phase13EndpointRow,PhaseThirteenTargetEndpoint] using hFirst13
  have hPrefix13 : (Q 13).take 10=PhaseElevenQuery2931Coverage.savedTarget :=
    congrArg (fun row : EndpointRow => row.1) hCrow
  have hTakeLength13 : ((Q 13).take 10).length=10 :=
    congrArg List.length hPrefix13
  have hSize13 : 10≤(Q 13).length := by
    calc
      10=((Q 13).take 10).length := hTakeLength13.symm
      _≤(Q 13).length := List.length_take_le' 10 (Q 13)
  have hCut11 := phase11_phase13_predecessor_prefix Q B 10 hOld.1 hSize13
  have hAnnotated11 := phase11_phase13_carry_annotated_prefix Q B 10 hCut11
  have hAnnotatedData := hAnnotated11
  rcases hAnnotatedData with
    ⟨hCutKeep,hImage,hSize11,hSize13Again,hSourceSplit,hImageSplit,
      hWhole12,hCut12,hBound,hTerminal,hCarry,hMember,hKeep⟩
  have hMember11 : PhaseElevenSourceEndpoint Q 10∈
      invWithPorts PhaseElevenQuery2931Coverage.savedTarget [] 1 1 2 := by
    simpa only [PhaseElevenSourceEndpoint,hPrefix13] using hMember
  have hKeep11 : terminal16ExactPrefixPossible
      (PhaseElevenSourceEndpoint Q 10).1 6
        (PhaseElevenSourceEndpoint Q 10).2.1=true := hKeep
  have hRows11 := PhaseElevenQuery2931Coverage.saved_query2931_coverage
    (PhaseElevenSourceEndpoint Q 10) hMember11 hKeep11
  exact ⟨hWhole,hSeeded,hRows13,hAnnotated11,hCrow,hRows11⟩

theorem closing_b537_original_two_source_zero_rows
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R)
    (hB9 : B.take 9=b537Prefix) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R ∧
      B537OriginalEndpointCoverage Q B ∧
      (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow ∨
        PhaseElevenSourceEndpoint Q 10=b537Q11ZeroSecondRow) := by
  have hCoverage := (closing_b537_original_q13_q11_coverage Q B n hWhole hB9).2
  have hExcluded := closing_b537_q11_positive_original_row_exclusion
    Q h B n R hWhole h29 hB9
  have hThree :
      PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow ∨
      PhaseElevenSourceEndpoint Q 10=b537Q11ZeroSecondRow ∨
      PhaseElevenSourceEndpoint Q 10=b537Q11OneRow := by
    simpa only [PhaseElevenQuery2931Coverage.savedOutputs,
      b537Q11ZeroFirstRow,b537Q11ZeroSecondRow,b537Q11OneRow,b537Q11OnePrefix,
      List.mem_cons,List.not_mem_nil,or_false] using hCoverage.2.2.2.2
  refine ⟨hWhole,hExcluded.2.1,hCoverage,?_⟩
  rcases hThree with hFirst | hSecond | hThird
  · exact Or.inl hFirst
  · exact Or.inr hSecond
  · exact False.elim (hExcluded.2.2 hThird)

#print axioms closing_b537_original_q13_q11_coverage
#print axioms closing_b537_original_two_source_zero_rows
end B537OriginalEndpointRestriction
end UniformCapLeftTailDynamics
