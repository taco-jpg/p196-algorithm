import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeEndpointCompatibility

/-! Arbitrary actual Q1 cuts with the original whole-parent parameter retained.
The source endpoint uses reflected inlet0; the terminal suffix[4,10] sends
checker inlet1 to that same endpoint. The complete cut retains ports(0,0).
This exposes the accepted full-map membership and checker interfaces at k
without replacing the original parent's parameter n.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open BackwardResidualCarryCompatibility
open PhaseOneThreeSameWordPredecessor ClosingOriginalOneEndpointCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseOneArbitraryAnnotatedCut

abbrev PhaseOneAnnotatedCut (Q : Nat → List Nat) (k : Nat) : Prop :=
  k≤(Q 1).length ∧
    exitCarry ((Q 1).drop k++[4,10]).reverse 1=
      (OriginalOneEndpoint Q k).2.1 ∧
    OriginalOneEndpoint Q k∈
      prefixPreimagesWithPorts ((Q 3).take k) [] 1 0 1 0 4 ∧
    terminal16ExactPrefixPossible (OriginalOneEndpoint Q k).1 4
      (OriginalOneEndpoint Q k).2.1=true ∧
    OriginalOneEndpoint Q k∈
      (prefixPreimagesWithPorts ((Q 3).take k) [] 1 0 1 0 4).filter
        (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) ∧
    (k=(Q 1).length →
      (OriginalOneEndpoint Q k).2.1=0 ∧ (OriginalOneEndpoint Q k).2.2=0)

theorem phase1_arbitrary_annotated_cut
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hParent : PhaseOneThreeWholeState Q B n)
    (hk : k≤(Q 1).length) :
    PhaseOneThreeWholeState Q B n ∧ PhaseOneAnnotatedCut Q k := by
  have hs := hParent.2.2
  have hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0) := by
    simpa only [hs.alignment] using hs.two_bounded
  have hImageReverse :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).reverse 0=0 := by
    simpa only [hs.alignment] using hs.image_reverse
  have hk3 : k≤(Q 3).length := by
    rw [←hs.length_one_three]
    exact hk
  have hTakeLength : ((Q 3).take k).length=k := List.length_take_of_le hk3
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0) 0 0 4 8=
      (Q 3).take k++((Q 3).drop k++[16]) := by
    rw [hs.same_one_three_map,←List.append_assoc,List.take_append_drop]
  have hCover := prefix_preimages_with_ports_cover
    (Q 1) [] ((Q 3).take k) ((Q 3).drop k++[16]) 1 0 0 0 4 8
    hs.one_bounded hImage (by decide) (by decide) (by decide) (by decide)
    (by rw [hTakeLength]; exact hk) ⟨Q 1,rfl⟩ hCut
  have hMember : OriginalOneEndpoint Q k∈
      prefixPreimagesWithPorts ((Q 3).take k) [] 1 0 1 0 4 := by
    simpa only [OriginalOneEndpoint,hTakeLength,hs.one_reverse,hImageReverse]
      using hCover
  have hBoundWhole : bounded (Q 1++[4,10]) := by
    intro a ha
    rcases List.mem_append.mp ha with ha | ha
    · exact hs.one_bounded a ha
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at ha
      rcases ha with rfl | rfl <;> decide
  have hBound : bounded ((Q 1).take k++((Q 1).drop k++[4,10])) := by
    rw [←List.append_assoc,List.take_append_drop]
    exact hBoundWhole
  have hState : Terminal16State
      ((Q 1).take k++((Q 1).drop k++[4,10])) 4 := by
    rw [←List.append_assoc,List.take_append_drop]
    exact hs.terminal_one
  have hCarry :
      exitCarry ((Q 1).drop k++[4,10]).reverse 1=
        exitCarry ((Q 1).drop k).reverse 0 := by
    have hTen := terminal_ten_reverse_one ((Q 1).drop k++[4])
    have hFour := (terminal_four_reverse_ports ((Q 1).drop k)).2
    simpa only [List.append_assoc,List.cons_append,List.nil_append]
      using hTen.trans hFour
  have hCheck : terminal16ExactPrefixPossible (OriginalOneEndpoint Q k).1 4
      (OriginalOneEndpoint Q k).2.1=true :=
    terminal16_exact_prefix_possible_of_state
      ((Q 1).take k) ((Q 1).drop k++[4,10]) 4
      (exitCarry ((Q 1).drop k).reverse 0) hBound hState hCarry.symm
  have hFiltered : OriginalOneEndpoint Q k∈
      (prefixPreimagesWithPorts ((Q 3).take k) [] 1 0 1 0 4).filter
        (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) :=
    List.mem_filter.mpr ⟨hMember,hCheck⟩
  have hFull : k=(Q 1).length →
      (OriginalOneEndpoint Q k).2.1=0 ∧ (OriginalOneEndpoint Q k).2.2=0 := by
    intro he
    simpa only [OriginalOneEndpoint,he] using
      complete_cut_endpoint_inlets (Q 1) 1 0 0
  exact ⟨hParent,hk,hCarry,hMember,hCheck,hFiltered,hFull⟩

#print axioms phase1_arbitrary_annotated_cut

end PhaseOneArbitraryAnnotatedCut
end UniformCapLeftTailDynamics
