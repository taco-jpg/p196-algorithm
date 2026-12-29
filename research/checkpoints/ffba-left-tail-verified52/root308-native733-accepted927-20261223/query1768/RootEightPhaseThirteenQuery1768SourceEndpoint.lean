import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenQuery1768Coverage
import P196.UniformCapLeftTailDynamics.RootEightPhaseNineQuery1009EmptyCoverage
import P196.UniformCapLeftTailDynamics.RootEightPhaseElevenThirteenEndpointCompatibility

/-! Necessary SAME-parent consequences of the exact Q13 query1768 prefix.
The complete original parent at n is returned first. The new prefix cut is 10.
The third Q11 endpoint is excluded by the complete raw Q9 query1009 cover.
The two remaining endpoints force the actual Q13 source exit to one and retain
the complete phase12 residual and terminal state. No unconditional exclusion
of this Q13 prefix or of a marginal B prefix is asserted.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open CarryAnnotatedPrefixInverse CarryAnnotatedDAGCoverage
open TerminalSixteenExactReversePrefixBounds
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseNineElevenSameWordPredecessor
open PhaseElevenThirteenSameWordPredecessor
open PhaseElevenThirteenCarryAnnotatedPredecessor
open PhaseElevenThirteenEndpointCompatibility
open ClosingOpeningSameWordPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirteenQuery1768SourceEndpoint

def cPrefix : List Nat := [2,7,10,10,13,5,15,9,3,9]
def firstElevenRow : EndpointRow := ([9,13,5,13,17,9,2,6,9,9],1,0)
def secondElevenRow : EndpointRow := ([9,13,5,13,17,9,2,6,9,14],1,0)
def excludedElevenRow : EndpointRow := ([9,13,5,13,17,9,2,6,14,14],0,0)
def survivingElevenRows : List EndpointRow := [firstElevenRow,secondElevenRow]

theorem first_row_seam :
    phaseElevenRowPad firstElevenRow=9 ∧
    phaseElevenRowInlet firstElevenRow=1 ∧ firstElevenRow.2.2=0 := by
  decide +kernel

theorem second_row_seam :
    phaseElevenRowPad secondElevenRow=9 ∧
    phaseElevenRowInlet secondElevenRow=1 ∧ secondElevenRow.2.2=0 := by
  decide +kernel

theorem query1009_actual_prefix_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseNineElevenPredecessorPrefix Q B n)
    (hk : 10≤(Q 11).length)
    (hPrefix : (Q 11).take 10=Q9Query1009EmptyCoverage.savedTarget) : False := by
  have hData := hParent
  rcases hData with
    ⟨hEarlier,hQ8,hQ9,hPrefix8,hRow10,hForward,hReverse,hMap8,hMap10,
      hTerminal,hWhole,hLength9,hLength10,hLength11,hTakeOld,hOldMember,hOldKeep⟩
  have hImage : bounded (Q 10) := hEarlier.1.2.1
  have hG : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) := by
    simpa only [hRow10] using hImage
  have hSize9 : 10≤(Q 9).length := by
    simpa only [hLength11] using hk
  have hTakeLength : ((Q 11).take 10).length=10 :=
    List.length_take_of_le hk
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) 0 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).reverse 1) 4=
      (Q 11).take 10++((Q 11).drop 10++[10]) := by
    rw [hMap10,←List.append_assoc,List.take_append_drop]
  have hSeed : ∃ T, Q 9=[]++T :=
    ⟨Q 9,by simp only [List.nil_append]⟩
  have hMember0 := full_padded_prefix_mem_with_ports
    (Q 9) [] ((Q 11).take 10) ((Q 11).drop 10++[10])
    1 1 1 1 6 4 hQ9 hG (by decide) (by decide) (by decide)
    hReverse (by simpa only [hTakeLength] using hSize9) hSeed hCut
  have hMember :
      ((Q 9).take 10,exitCarry ((Q 9).drop 10).reverse 1,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).drop 10).reverse 1)∈
      invWithPorts Q9Query1009EmptyCoverage.savedTarget [] 1 1 6 := by
    simpa only [hTakeLength,hPrefix] using hMember0.2.2
  exact Q9Query1009EmptyCoverage.saved_query1009_impossible _ hMember

theorem phase13_query1768_source_one
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 13).take 10=cPrefix) :
    ClosingOpeningWholeState Q B n ∧
    PhaseElevenThirteenEndpointData Q 10 ∧
    PhaseElevenThirteenCarryAnnotatedPrefix Q B 10 ∧
    PhaseElevenSourceEndpoint Q 10∈survivingElevenRows ∧
    exitCarry ((Q 13).drop 10).reverse 0=1 ∧
    10<(Q 13).length ∧
    Terminal16State ((Q 13).drop 10++[4,10]) 10 ∧
    paddedScan ((Q 12).drop 10) 1 0 9 2=(Q 13).drop 10++[4] := by
  have hOld : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hTakeLength : ((Q 13).take 10).length=10 :=
    congrArg List.length hPrefix
  have hSize13 : 10≤(Q 13).length := by
    calc
      10=((Q 13).take 10).length := hTakeLength.symm
      _≤(Q 13).length := List.length_take_le' 10 (Q 13)
  have hCutParent := phase11_phase13_predecessor_prefix Q B 10 hOld.1 hSize13
  have hAnnotated := phase11_phase13_carry_annotated_prefix Q B 10 hCutParent
  have hAnnotatedData := hAnnotated
  rcases hAnnotatedData with
    ⟨hCutKeep,hImage,hSize11,hSize13Again,hSourceSplit,hImageSplit,
      hWhole12,hCut12,hBound,hTerminal,hCarry,hMember,hKeep⟩
  have hMember0 : PhaseElevenSourceEndpoint Q 10∈
      invWithPorts Q11Query1768Coverage.savedTarget [] 1 1 2 := by
    simpa only [PhaseElevenSourceEndpoint,hPrefix] using hMember
  have hKeep0 : terminal16ExactPrefixPossible
      (PhaseElevenSourceEndpoint Q 10).1 6 (PhaseElevenSourceEndpoint Q 10).2.1=true :=
    hKeep
  have hRows := Q11Query1768Coverage.saved_query1768_coverage
    (PhaseElevenSourceEndpoint Q 10) hMember0 hKeep0
  have hThree :
      PhaseElevenSourceEndpoint Q 10=firstElevenRow ∨
      PhaseElevenSourceEndpoint Q 10=secondElevenRow ∨
      PhaseElevenSourceEndpoint Q 10=excludedElevenRow := by
    simpa only [Q11Query1768Coverage.savedOutputs,
      List.mem_cons,List.not_mem_nil,or_false] using hRows
  have hTwo :
      PhaseElevenSourceEndpoint Q 10=firstElevenRow ∨
      PhaseElevenSourceEndpoint Q 10=secondElevenRow := by
    rcases hThree with hFirst | hSecond | hThird
    · exact Or.inl hFirst
    · exact Or.inr hSecond
    · have hBadPrefix : (Q 11).take 10=Q9Query1009EmptyCoverage.savedTarget :=
        congrArg (fun entry : EndpointRow => entry.1) hThird
      exact False.elim (query1009_actual_prefix_impossible Q B n
        hWhole.1.1.1.1.1.1 hSize11 hBadPrefix)
  have hSurvivors : PhaseElevenSourceEndpoint Q 10∈survivingElevenRows := by
    simpa only [survivingElevenRows,List.mem_cons,List.not_mem_nil,or_false] using hTwo
  have hSeam :
      phaseElevenRowPad (PhaseElevenSourceEndpoint Q 10)=9 ∧
      phaseElevenRowInlet (PhaseElevenSourceEndpoint Q 10)=1 ∧
      (PhaseElevenSourceEndpoint Q 10).2.2=0 := by
    rcases hTwo with hFirst | hSecond
    · rw [hFirst]
      exact first_row_seam
    · rw [hSecond]
      exact second_row_seam
  rcases hSeam with ⟨hPad,hInlet,hImageZero⟩
  have hData := (closing_phase11_phase13_endpoint_compatibility Q B n 10 hWhole hSize11).2
  have hHigh : (PhaseElevenSourceEndpoint Q 10).2.2+10≤
      phaseElevenRowPad (PhaseElevenSourceEndpoint Q 10)+
        phaseElevenRowInlet (PhaseElevenSourceEndpoint Q 10) := by omega
  have hSourceOne : exitCarry ((Q 13).drop 10).reverse 0=1 :=
    hData.compatible.2 hHigh
  have hStrict : 10<(Q 13).length := by
    by_cases hShort : (Q 13).length≤10
    · have hEmpty : (Q 13).drop 10=[] := List.drop_eq_nil_iff.mpr hShort
      have hImpossible := hSourceOne
      rw [hEmpty] at hImpossible
      change 0=1 at hImpossible
      cases hImpossible
    · omega
  have hNonnegative : (PhaseElevenSourceEndpoint Q 10).2.2≤
      phaseElevenRowPad (PhaseElevenSourceEndpoint Q 10)+
        phaseElevenRowInlet (PhaseElevenSourceEndpoint Q 10) := by omega
  have hResidual0 := hData.residual_state hNonnegative
  have hResidual : Terminal16State ((Q 13).drop 10++[4,10]) 10 := by
    simpa only [hPad,hInlet,hImageZero] using hResidual0
  have hMap : paddedScan ((Q 12).drop 10) 1 0 9 2=(Q 13).drop 10++[4] := by
    simpa only [hPad,hInlet] using hData.complete_residual
  exact ⟨hWhole,hData,hAnnotated,hSurvivors,hSourceOne,hStrict,hResidual,hMap⟩

theorem phase13_query1768_source_zero_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 13).take 10=cPrefix)
    (hSourceZero : exitCarry ((Q 13).drop 10).reverse 0=0) : False := by
  obtain ⟨_,_,_,_,hSourceOne,_,_,_⟩ :=
    phase13_query1768_source_one Q B n hWhole hPrefix
  rw [hSourceZero] at hSourceOne
  cases hSourceOne

#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery1768SourceEndpoint.first_row_seam
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery1768SourceEndpoint.second_row_seam
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery1768SourceEndpoint.query1009_actual_prefix_impossible
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery1768SourceEndpoint.phase13_query1768_source_one
#print axioms UniformCapLeftTailDynamics.PhaseThirteenQuery1768SourceEndpoint.phase13_query1768_source_zero_impossible
end PhaseThirteenQuery1768SourceEndpoint
end UniformCapLeftTailDynamics
