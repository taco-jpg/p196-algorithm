import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeSaved4858PrefixCover
import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeEndpointCompatibility

/-! Exact original-Q3 source restriction for saved original Q1 query4858.
The original whole parent and its parameter n are retained.
The ten-cell cut follows from the assumed Q3 prefix, including the full-cut
border. The finite cover concerns all original Q1 rows, without a mask premise.
Only source endpoint1 is excluded; the Q3 image endpoint is arbitrary.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open BackwardResidualCarryCompatibility
open PhaseOneThreeSameWordPredecessor ClosingOpeningSameWordPredecessor
open ClosingOriginalOneEndpointCompatibility PhaseOneThreeEndpointCompatibility
open PhaseOneThreeSaved4858PrefixCover
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseOneThreeSaved4858SourceZeroActual

private theorem actual_original_one_cut
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseOneThreeWholeState Q B n)
    (hTake : (Q 3).take 10=query4858Target) :
    10≤(Q 1).length ∧
      OriginalOneEndpoint Q 10∈
        prefixPreimagesWithPorts query4858Target [] 1 0 1 0 4 ∧
      terminal16ExactPrefixPossible (OriginalOneEndpoint Q 10).1 4
        (OriginalOneEndpoint Q 10).2.1=true := by
  have hs := hParent.2.2
  have hTargetLength : ((Q 3).take 10).length=10 := by
    rw [hTake]
    rfl
  have hLength : ((Q 3).take 10).length+((Q 3).drop 10).length=(Q 3).length := by
    simpa only [List.length_append] using
      congrArg List.length (List.take_append_drop 10 (Q 3))
  have hSameLength := hs.length_one_three
  have hSize : 10≤(Q 1).length := by omega
  have hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0) := by
    simpa only [hs.alignment] using hs.two_bounded
  have hImageReverse :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).reverse 0=0 := by
    simpa only [hs.alignment] using hs.image_reverse
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0) 0 0 4 8=
      query4858Target++((Q 3).drop 10++[16]) := by
    calc
      _ = Q 3++[16] := hs.same_one_three_map
      _ = (Q 3).take 10++((Q 3).drop 10++[16]) := by
        rw [←List.append_assoc,List.take_append_drop]
      _ = query4858Target++((Q 3).drop 10++[16]) := by rw [hTake]
  have hCover := prefix_preimages_with_ports_cover
    (Q 1) [] query4858Target ((Q 3).drop 10++[16]) 1 0 0 0 4 8
    hs.one_bounded hImage (by decide) (by decide) (by decide) (by decide)
    (by change 10≤(Q 1).length; exact hSize) ⟨Q 1,rfl⟩ hCut
  have hMember : OriginalOneEndpoint Q 10∈
      prefixPreimagesWithPorts query4858Target [] 1 0 1 0 4 := by
    simpa only [OriginalOneEndpoint,query4858Target,List.length_cons,
      List.length_nil,hs.one_reverse,hImageReverse] using hCover
  have hBoundWhole : bounded (Q 1++[4,10]) := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hs.one_bounded a ha
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl <;> decide
  have hBound : bounded
      ((Q 1).take 10++((Q 1).drop 10++[4,10])) := by
    rw [←List.append_assoc,List.take_append_drop]
    exact hBoundWhole
  have hState : Terminal16State
      ((Q 1).take 10++((Q 1).drop 10++[4,10])) 4 := by
    rw [←List.append_assoc,List.take_append_drop]
    exact hs.terminal_one
  have hCarry :
      exitCarry ((Q 1).drop 10++[4,10]).reverse 1=
        exitCarry ((Q 1).drop 10).reverse 0 := by
    have hTen := terminal_ten_reverse_one ((Q 1).drop 10++[4])
    have hFour := (terminal_four_reverse_ports ((Q 1).drop 10)).2
    simpa only [List.append_assoc,List.cons_append,List.nil_append]
      using hTen.trans hFour
  have hCheck := terminal16_exact_prefix_possible_of_state
    ((Q 1).take 10) ((Q 1).drop 10++[4,10]) 4
    (exitCarry ((Q 1).drop 10).reverse 0) hBound hState hCarry.symm
  exact ⟨hSize,hMember,hCheck⟩

theorem query4858_low_seam :
    phaseOneRowPad query4858One+phaseOneRowInlet query4858One<
      query4858One.2.2 := by
  decide

theorem phase3_saved4858_source_zero
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseOneThreeWholeState Q B n)
    (hTake : (Q 3).take 10=query4858Target) :
    PhaseOneThreeWholeState Q B n ∧
      OriginalOneEndpoint Q 10=query4858One ∧
      exitCarry ((Q 3).drop 10).reverse 1=0 := by
  obtain ⟨hSize,hMember,hCheck⟩ :=
    actual_original_one_cut Q B n hParent hTake
  have hOne : OriginalOneEndpoint Q 10=query4858One :=
    query4858_terminal_row_unique (OriginalOneEndpoint Q 10) hMember hCheck
  have hCompatible :=
    (phase1_phase3_endpoint_compatibility Q B n 10 hParent hSize).2.compatible
  rw [hOne] at hCompatible
  have hZero : exitCarry ((Q 3).drop 10).reverse 1=0 :=
    hCompatible.1 query4858_low_seam
  exact ⟨hParent,hOne,hZero⟩

theorem closing_phase3_saved4858_source_zero
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hTake : (Q 3).take 10=query4858Target) :
    ClosingOpeningWholeState Q B n ∧
      OriginalOneEndpoint Q 10=query4858One ∧
      exitCarry ((Q 3).drop 10).reverse 1=0 := by
  obtain ⟨_,hOne,hZero⟩ :=
    phase3_saved4858_source_zero Q B n hWhole.1.1 hTake
  exact ⟨hWhole,hOne,hZero⟩

theorem closing_phase3_saved4858_source_one_impossible
    (Q : Nat → List Nat) (B : List Nat) (n image : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hOriginal : OriginalThreeEndpoint Q 10=(query4858Target,1,image)) :
    False := by
  have hTake : (Q 3).take 10=query4858Target :=
    congrArg (fun row : EndpointRow => row.1) hOriginal
  have hZero := (closing_phase3_saved4858_source_zero Q B n hWhole hTake).2.2
  have hOne : exitCarry ((Q 3).drop 10).reverse 1=1 :=
    congrArg (fun row : EndpointRow => row.2.1) hOriginal
  omega

#print axioms actual_original_one_cut
#print axioms query4858_low_seam
#print axioms phase3_saved4858_source_zero
#print axioms closing_phase3_saved4858_source_zero
#print axioms closing_phase3_saved4858_source_one_impossible

end PhaseOneThreeSaved4858SourceZeroActual
end UniformCapLeftTailDynamics
