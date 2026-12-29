import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveEndpointCompatibility

/-! Arbitrary common Q3/Q5 cuts under the unchanged original whole parent.
The original parent parameter n is independent of the requested cut k.
Complete raw memberships, terminal checks, filtered memberships and
inclusive full-cut endpoints are preserved. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiveSevenSameWordPredecessor PhaseThreeFiveSameWordPredecessor
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open BackwardResidualCarryCompatibility PhaseThreeFiveEndpointCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThreeFiveArbitraryAnnotatedCut

abbrev PhaseFiveAnnotatedCut
    (Q : Nat → List Nat) (k : Nat) : Prop :=
  k≤(Q 5).length ∧
    exitCarry ((Q 5).drop k++[10,13]).reverse 1=
      exitCarry ((Q 5).drop k).reverse 1 ∧
    ((Q 5).take k,exitCarry ((Q 5).drop k).reverse 1,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).drop k).reverse 0)∈
      invWithPorts ((Q 7).take k) [] 1 0 1 ∧
    terminal16ExactPrefixPossible ((Q 5).take k) 1
      (exitCarry ((Q 5).drop k).reverse 1)=true ∧
    ((Q 5).take k,exitCarry ((Q 5).drop k).reverse 1,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).drop k).reverse 0)∈
      (invWithPorts ((Q 7).take k) [] 1 0 1).filter
        (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1) ∧
    (k=(Q 5).length →
      exitCarry ((Q 5).drop k).reverse 1=1 ∧
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).drop k).reverse 0=0)

theorem phase5_arbitrary_annotated_cut
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hParent : PhaseThreeFiveWholeState Q B n)
    (hk : k≤(Q 5).length) :
    PhaseThreeFiveWholeState Q B n ∧ PhaseFiveAnnotatedCut Q k := by
  have hFive := hParent.1
  have hs := hParent.2.2
  rcases hFive.2 with
    ⟨U,V,a,A,b,C,hV,h7,h6,h5,h8,hQ5,hC,hCne,hAlign5,h5f,h5r,
      hRows,hCf,hAlignC,hMap,hResidual,hTerminalV,hLength56,hLength67,
      hTake5,hMember5⟩
  obtain ⟨U7,V7,a7,A7,hV7,hU7,hUne7,h7a,hUr7,hUf7,h8a,h8f7,
      hA7,hAne7,h6a,ha7,hP6,hR6,h6f7,h6r7,hQ6,_⟩ := hFive.1.2
  have hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1) := by
    simpa only [hAlign5] using hQ6
  have hk7 : k≤(Q 7).length := by
    rw [←hLength67,←hLength56]
    exact hk
  have hTargetTake : (Q 7++[4]).take k=(Q 7).take k :=
    List.take_append_of_le_length hk7
  have hAnnotated0 := full_padded_take_mem_with_ports
    (Q 5) [] (Q 7++[4]) k 1 1 0 0 1 2 hQ5 hImage
    (by decide) (by decide) (by decide) h5r hk
    ⟨Q 5,by simp only [List.nil_append]⟩ hMap
  have hAnnotated :
      ((Q 5).take k,exitCarry ((Q 5).drop k).reverse 1,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).drop k).reverse 0)∈
        invWithPorts ((Q 7).take k) [] 1 0 1 := by
    simpa only [hTargetTake] using hAnnotated0.2.2
  have hBound : bounded ((Q 5).take k++((Q 5).drop k++[10,13])) := by
    rw [←List.append_assoc,List.take_append_drop]
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hQ5 x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide
  have hState :
      Terminal16State ((Q 5).take k++((Q 5).drop k++[10,13])) 1 := by
    rw [←List.append_assoc,List.take_append_drop]
    exact hs.terminal_five
  have hCarry := terminal_ten_thirteen_reverse_one ((Q 5).drop k)
  have hCheck : terminal16ExactPrefixPossible ((Q 5).take k) 1
      (exitCarry ((Q 5).drop k).reverse 1)=true :=
    terminal16_exact_prefix_possible_of_state
      ((Q 5).take k) ((Q 5).drop k++[10,13]) 1
      (exitCarry ((Q 5).drop k).reverse 1) hBound hState hCarry.symm
  have hFiltered :
      ((Q 5).take k,exitCarry ((Q 5).drop k).reverse 1,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).drop k).reverse 0)∈
        (invWithPorts ((Q 7).take k) [] 1 0 1).filter
          (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1) :=
    List.mem_filter.mpr ⟨hAnnotated,hCheck⟩
  have hFull : k=(Q 5).length →
      exitCarry ((Q 5).drop k).reverse 1=1 ∧
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).drop k).reverse 0=0 := by
    intro he
    simpa only [he] using complete_cut_endpoint_inlets (Q 5) 1 1 0
  exact ⟨hParent,hk,hCarry,hAnnotated,hCheck,hFiltered,hFull⟩

abbrev PhaseThreeAnnotatedCut
    (Q : Nat → List Nat) (k : Nat) : Prop :=
  k≤(Q 3).length ∧
    ((Q 3).take k,exitCarry ((Q 3).drop k).reverse 1,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).drop k).reverse 1)∈
      invWithPorts ((Q 5).take k) [] 1 1 1 ∧
    terminal16ExactPrefixPossible ((Q 3).take k) 4
      (exitCarry ((Q 3).drop k).reverse 1)=true ∧
    ((Q 3).take k,exitCarry ((Q 3).drop k).reverse 1,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).drop k).reverse 1)∈
      (invWithPorts ((Q 5).take k) [] 1 1 1).filter
        (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) ∧
    (k=(Q 3).length →
      exitCarry ((Q 3).drop k).reverse 1=1 ∧
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).drop k).reverse 1=1)

theorem phase3_arbitrary_annotated_cut
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hParent : PhaseThreeFiveWholeState Q B n)
    (hk : k≤(Q 3).length) :
    PhaseThreeFiveWholeState Q B n ∧ PhaseThreeAnnotatedCut Q k := by
  have hs := hParent.2.2
  have hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1) := by
    simpa only [hs.alignment] using hs.four_bounded
  have hk5 : k≤(Q 5).length := by
    rw [←hs.length_three_five]
    exact hk
  have hTargetTake : (Q 5++[10]).take k=(Q 5).take k :=
    List.take_append_of_le_length hk5
  have hAnnotated0 := full_padded_take_mem_with_ports
    (Q 3) [] (Q 5++[10]) k 1 1 1 1 1 4 hs.three_bounded hImage
    (by decide) (by decide) (by decide) hs.three_reverse hk
    ⟨Q 3,by simp only [List.nil_append]⟩ hs.same_three_five_map
  have hAnnotated :
      ((Q 3).take k,exitCarry ((Q 3).drop k).reverse 1,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).drop k).reverse 1)∈
        invWithPorts ((Q 5).take k) [] 1 1 1 := by
    simpa only [hTargetTake] using hAnnotated0.2.2
  have hBound : bounded ((Q 3).take k++(Q 3).drop k) := by
    simpa only [List.take_append_drop] using hs.three_bounded
  have hState : Terminal16State ((Q 3).take k++(Q 3).drop k) 4 := by
    simpa only [List.take_append_drop] using hs.terminal_three
  have hCheck : terminal16ExactPrefixPossible ((Q 3).take k) 4
      (exitCarry ((Q 3).drop k).reverse 1)=true :=
    terminal16_exact_prefix_possible_of_state
      ((Q 3).take k) ((Q 3).drop k) 4
      (exitCarry ((Q 3).drop k).reverse 1) hBound hState rfl
  have hFiltered :
      ((Q 3).take k,exitCarry ((Q 3).drop k).reverse 1,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).drop k).reverse 1)∈
        (invWithPorts ((Q 5).take k) [] 1 1 1).filter
          (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) :=
    List.mem_filter.mpr ⟨hAnnotated,hCheck⟩
  have hFull : k=(Q 3).length →
      exitCarry ((Q 3).drop k).reverse 1=1 ∧
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).drop k).reverse 1=1 := by
    intro he
    simpa only [he] using complete_cut_endpoint_inlets (Q 3) 1 1 1
  exact ⟨hParent,hk,hAnnotated,hCheck,hFiltered,hFull⟩

theorem phase3_phase5_arbitrary_annotated_cuts
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hParent : PhaseThreeFiveWholeState Q B n)
    (hkSeven : k≤(Q 7).length) :
    PhaseThreeFiveWholeState Q B n ∧
      PhaseThreeAnnotatedCut Q k ∧ PhaseFiveAnnotatedCut Q k ∧
      PhaseThreeFiveEndpointData Q k := by
  have hs := hParent.2.2
  rcases hParent.1.2 with
    ⟨U,V,a,A,b,C,hV,h7,h6,h5,h8,hQ5,hC,hCne,hAlign5,h5f,h5r,
      hRows,hCf,hAlignC,hMap,hResidual,hTerminalV,hLength56,hLength67,
      hTake5,hMember5⟩
  have hkFive : k≤(Q 5).length := by
    rw [hLength56,hLength67]
    exact hkSeven
  have hkThree : k≤(Q 3).length := by
    rw [hs.length_three_five]
    exact hkFive
  exact ⟨hParent,
    (phase3_arbitrary_annotated_cut Q B n k hParent hkThree).2,
    (phase5_arbitrary_annotated_cut Q B n k hParent hkFive).2,
    (phase3_phase5_endpoint_compatibility Q B n k hParent hkThree).2⟩

#print axioms phase5_arbitrary_annotated_cut
#print axioms phase3_arbitrary_annotated_cut
#print axioms phase3_phase5_arbitrary_annotated_cuts
end PhaseThreeFiveArbitraryAnnotatedCut
end UniformCapLeftTailDynamics
