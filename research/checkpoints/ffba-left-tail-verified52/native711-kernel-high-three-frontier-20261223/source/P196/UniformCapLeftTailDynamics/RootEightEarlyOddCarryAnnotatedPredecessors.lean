import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeSameWordPredecessor
import P196.UniformCapLeftTailDynamics.RootEightCarryAnnotatedPrefixInverse
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExactReversePrefixBounds
import P196.UniformCapLeftTailDynamics.RootEightBackwardResidualCarryCompatibility

/-! Actual endpoint annotations for the same Q5, Q3 and Q1 words.
Each complete parent is returned first. Terminal residues match the inverse
source endpoints at every permitted prefix, including the full-word border:
Q5 has endpoint inlets1/0, Q3 has1/1, and Q1 has0/0.
Q1 keeps the actual image-carry0 inverse branch. No inverse is evaluated.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseFiveSevenSameWordPredecessor PhaseThreeFiveSameWordPredecessor
open PhaseOneThreeSameWordPredecessor
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace EarlyOddCarryAnnotatedPredecessors

private theorem bounded_append_pair
    (X : List Nat) (a b : Nat) (hX : bounded X) (ha : a≤18) (hb : b≤18) :
    bounded (X++[a,b]) := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · exact hX x hx
  · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl | rfl
    · exact ha
    · exact hb

abbrev PhaseFiveAnnotatedTerminalPrefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseThreeFiveWholeState Q B n ∧ n≤(Q 5).length ∧
    exitCarry ((Q 5).drop n++[10,13]).reverse 1=
      exitCarry ((Q 5).drop n).reverse 1 ∧
    ((Q 5).take n,exitCarry ((Q 5).drop n).reverse 1,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).drop n).reverse 0)∈
      invWithPorts ((Q 7).take n) [] 1 0 1 ∧
    terminal16ExactPrefixPossible ((Q 5).take n) 1
      (exitCarry ((Q 5).drop n).reverse 1)=true ∧
    ((Q 5).take n,exitCarry ((Q 5).drop n).reverse 1,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).drop n).reverse 0)∈
      (invWithPorts ((Q 7).take n) [] 1 0 1).filter
        (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1) ∧
    (n=(Q 5).length →
      exitCarry ((Q 5).drop n).reverse 1=1 ∧
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).drop n).reverse 0=0)

theorem phase5_annotated_terminal_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseThreeFiveWholeState Q B n)
    (hn : n≤(Q 5).length) :
    PhaseFiveAnnotatedTerminalPrefix Q B n := by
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
  have hn7 : n≤(Q 7).length := by
    rw [←hLength67,←hLength56]
    exact hn
  have hTargetTake : (Q 7++[4]).take n=(Q 7).take n :=
    List.take_append_of_le_length hn7
  have hAnnotated0 := full_padded_take_mem_with_ports
    (Q 5) [] (Q 7++[4]) n 1 1 0 0 1 2 hQ5 hImage
    (by decide) (by decide) (by decide) h5r hn
    ⟨Q 5,by simp only [List.nil_append]⟩ hMap
  have hAnnotated :
      ((Q 5).take n,exitCarry ((Q 5).drop n).reverse 1,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).drop n).reverse 0)∈
        invWithPorts ((Q 7).take n) [] 1 0 1 := by
    simpa only [hTargetTake] using hAnnotated0.2.2
  have hBound : bounded ((Q 5).take n++((Q 5).drop n++[10,13])) := by
    rw [←List.append_assoc,List.take_append_drop]
    exact bounded_append_pair (Q 5) 10 13 hQ5 (by decide) (by decide)
  have hState :
      Terminal16State ((Q 5).take n++((Q 5).drop n++[10,13])) 1 := by
    rw [←List.append_assoc,List.take_append_drop]
    exact hs.terminal_five
  have hCarry := terminal_ten_thirteen_reverse_one ((Q 5).drop n)
  have hCheck : terminal16ExactPrefixPossible ((Q 5).take n) 1
      (exitCarry ((Q 5).drop n).reverse 1)=true :=
    terminal16_exact_prefix_possible_of_state
      ((Q 5).take n) ((Q 5).drop n++[10,13]) 1
      (exitCarry ((Q 5).drop n).reverse 1) hBound hState hCarry.symm
  have hFiltered :
      ((Q 5).take n,exitCarry ((Q 5).drop n).reverse 1,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).drop n).reverse 0)∈
        (invWithPorts ((Q 7).take n) [] 1 0 1).filter
          (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1) :=
    List.mem_filter.mpr ⟨hAnnotated,hCheck⟩
  have hFull : n=(Q 5).length →
      exitCarry ((Q 5).drop n).reverse 1=1 ∧
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).drop n).reverse 0=0 := by
    intro he
    simpa only [he] using complete_cut_endpoint_inlets (Q 5) 1 1 0
  exact ⟨hParent,hn,hCarry,hAnnotated,hCheck,hFiltered,hFull⟩

abbrev PhaseThreeAnnotatedTerminalPrefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseThreeFiveWholeState Q B n ∧ n≤(Q 3).length ∧
    ((Q 3).take n,exitCarry ((Q 3).drop n).reverse 1,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).drop n).reverse 1)∈
      invWithPorts ((Q 5).take n) [] 1 1 1 ∧
    terminal16ExactPrefixPossible ((Q 3).take n) 4
      (exitCarry ((Q 3).drop n).reverse 1)=true ∧
    ((Q 3).take n,exitCarry ((Q 3).drop n).reverse 1,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).drop n).reverse 1)∈
      (invWithPorts ((Q 5).take n) [] 1 1 1).filter
        (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) ∧
    (n=(Q 3).length →
      exitCarry ((Q 3).drop n).reverse 1=1 ∧
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).drop n).reverse 1=1)

theorem phase3_annotated_terminal_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseThreeFiveWholeState Q B n)
    (hn : n≤(Q 3).length) :
    PhaseThreeAnnotatedTerminalPrefix Q B n := by
  have hs := hParent.2.2
  have hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1) := by
    simpa only [hs.alignment] using hs.four_bounded
  have hn5 : n≤(Q 5).length := by
    rw [←hs.length_three_five]
    exact hn
  have hTargetTake : (Q 5++[10]).take n=(Q 5).take n :=
    List.take_append_of_le_length hn5
  have hAnnotated0 := full_padded_take_mem_with_ports
    (Q 3) [] (Q 5++[10]) n 1 1 1 1 1 4 hs.three_bounded hImage
    (by decide) (by decide) (by decide) hs.three_reverse hn
    ⟨Q 3,by simp only [List.nil_append]⟩ hs.same_three_five_map
  have hAnnotated :
      ((Q 3).take n,exitCarry ((Q 3).drop n).reverse 1,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).drop n).reverse 1)∈
        invWithPorts ((Q 5).take n) [] 1 1 1 := by
    simpa only [hTargetTake] using hAnnotated0.2.2
  have hBound : bounded ((Q 3).take n++(Q 3).drop n) := by
    simpa only [List.take_append_drop] using hs.three_bounded
  have hState : Terminal16State ((Q 3).take n++(Q 3).drop n) 4 := by
    simpa only [List.take_append_drop] using hs.terminal_three
  have hCheck : terminal16ExactPrefixPossible ((Q 3).take n) 4
      (exitCarry ((Q 3).drop n).reverse 1)=true :=
    terminal16_exact_prefix_possible_of_state
      ((Q 3).take n) ((Q 3).drop n) 4
      (exitCarry ((Q 3).drop n).reverse 1) hBound hState rfl
  have hFiltered :
      ((Q 3).take n,exitCarry ((Q 3).drop n).reverse 1,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).drop n).reverse 1)∈
        (invWithPorts ((Q 5).take n) [] 1 1 1).filter
          (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) :=
    List.mem_filter.mpr ⟨hAnnotated,hCheck⟩
  have hFull : n=(Q 3).length →
      exitCarry ((Q 3).drop n).reverse 1=1 ∧
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).drop n).reverse 1=1 := by
    intro he
    simpa only [he] using complete_cut_endpoint_inlets (Q 3) 1 1 1
  exact ⟨hParent,hn,hAnnotated,hCheck,hFiltered,hFull⟩

abbrev PhaseOneAnnotatedTerminalPrefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) : Prop :=
  PhaseOneThreeWholeState Q B n ∧ n≤(Q 1).length ∧
    exitCarry ((Q 1).drop n++[4,10]).reverse 1=
      exitCarry ((Q 1).drop n).reverse 0 ∧
    ((Q 1).take n,exitCarry ((Q 1).drop n).reverse 0,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).drop n).reverse 0)∈
      prefixPreimagesWithPorts ((Q 3).take n) [] 1 0 1 0 4 ∧
    terminal16ExactPrefixPossible ((Q 1).take n) 4
      (exitCarry ((Q 1).drop n).reverse 0)=true ∧
    ((Q 1).take n,exitCarry ((Q 1).drop n).reverse 0,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).drop n).reverse 0)∈
      (prefixPreimagesWithPorts ((Q 3).take n) [] 1 0 1 0 4).filter
        (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) ∧
    (n=(Q 1).length →
      exitCarry ((Q 1).drop n).reverse 0=0 ∧
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).drop n).reverse 0=0)

theorem phase1_annotated_terminal_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseOneThreeWholeState Q B n)
    (hn : n≤(Q 1).length) :
    PhaseOneAnnotatedTerminalPrefix Q B n := by
  have hs := hParent.2.2
  have hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0) := by
    simpa only [hs.alignment] using hs.two_bounded
  have hImageReverse :
      exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).reverse 0=0 := by
    simpa only [hs.alignment] using hs.image_reverse
  have hn3 : n≤(Q 3).length := by
    rw [←hs.length_one_three]
    exact hn
  have hTake3 : ((Q 3).take n).length=n := List.length_take_of_le hn3
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0) 0 0 4 8=
      (Q 3).take n++((Q 3).drop n++[16]) := by
    rw [hs.same_one_three_map,←List.append_assoc,List.take_append_drop]
  have hAnnotated0 := prefix_preimages_with_ports_cover
    (Q 1) [] ((Q 3).take n) ((Q 3).drop n++[16]) 1 0 0 0 4 8
    hs.one_bounded hImage (by decide) (by decide) (by decide) (by decide)
    (by rw [hTake3]; exact hn) ⟨Q 1,by simp only [List.nil_append]⟩ hCut
  have hAnnotated :
      ((Q 1).take n,exitCarry ((Q 1).drop n).reverse 0,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).drop n).reverse 0)∈
        prefixPreimagesWithPorts ((Q 3).take n) [] 1 0 1 0 4 := by
    simpa only [hTake3,hs.one_reverse,hImageReverse] using hAnnotated0
  have hBound : bounded ((Q 1).take n++((Q 1).drop n++[4,10])) := by
    rw [←List.append_assoc,List.take_append_drop]
    exact bounded_append_pair (Q 1) 4 10 hs.one_bounded (by decide) (by decide)
  have hState :
      Terminal16State ((Q 1).take n++((Q 1).drop n++[4,10])) 4 := by
    rw [←List.append_assoc,List.take_append_drop]
    exact hs.terminal_one
  have hCarry :
      exitCarry ((Q 1).drop n++[4,10]).reverse 1=
        exitCarry ((Q 1).drop n).reverse 0 := by
    have hTen := terminal_ten_reverse_one ((Q 1).drop n++[4])
    have hFour := (terminal_four_reverse_ports ((Q 1).drop n)).2
    simpa only [List.append_assoc,List.cons_append,List.nil_append]
      using hTen.trans hFour
  have hCheck : terminal16ExactPrefixPossible ((Q 1).take n) 4
      (exitCarry ((Q 1).drop n).reverse 0)=true :=
    terminal16_exact_prefix_possible_of_state
      ((Q 1).take n) ((Q 1).drop n++[4,10]) 4
      (exitCarry ((Q 1).drop n).reverse 0) hBound hState hCarry.symm
  have hFiltered :
      ((Q 1).take n,exitCarry ((Q 1).drop n).reverse 0,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).drop n).reverse 0)∈
        (prefixPreimagesWithPorts ((Q 3).take n) [] 1 0 1 0 4).filter
          (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1) :=
    List.mem_filter.mpr ⟨hAnnotated,hCheck⟩
  have hFull : n=(Q 1).length →
      exitCarry ((Q 1).drop n).reverse 0=0 ∧
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).drop n).reverse 0=0 := by
    intro he
    simpa only [he] using complete_cut_endpoint_inlets (Q 1) 1 0 0
  exact ⟨hParent,hn,hCarry,hAnnotated,hCheck,hFiltered,hFull⟩

#print axioms UniformCapLeftTailDynamics.EarlyOddCarryAnnotatedPredecessors.bounded_append_pair
#print axioms UniformCapLeftTailDynamics.EarlyOddCarryAnnotatedPredecessors.phase5_annotated_terminal_prefix
#print axioms UniformCapLeftTailDynamics.EarlyOddCarryAnnotatedPredecessors.phase3_annotated_terminal_prefix
#print axioms UniformCapLeftTailDynamics.EarlyOddCarryAnnotatedPredecessors.phase1_annotated_terminal_prefix
end EarlyOddCarryAnnotatedPredecessors
end UniformCapLeftTailDynamics
