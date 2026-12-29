import P196.UniformCapLeftTailDynamics.RootEightClosingTailShortLongCover

/-! The short closing branch is a complete Q1 inverse cut as well.
Its original Q1 source and aligned-Q1 image both have empty ten-cut residues,
so the original annotated query retains exactly the endpoint pair (0,0).
The original parent index is unchanged.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open ClosingOpeningSameWordPredecessor ClosingTailNineAnnotatedPrefix
open ClosingTailShortLongCover
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingShortOneAnnotatedCut

structure ClosingShortOneAnnotation (Q : Nat → List Nat) (Y : List Nat) : Prop where
  one_word : Q 1=Y
  one_length : (Q 1).length=10
  image_length : (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).length=10
  one_prefix : (Q 1).take 10=Y
  source_drop_empty : (Q 1).drop 10=[]
  image_drop_empty :
    (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).drop 10=[]
  source_endpoint_zero : exitCarry ((Q 1).drop 10).reverse 0=0
  image_endpoint_zero :
    exitCarry
      ((N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).drop 10).reverse 0=0
  actual_row :
    ((Q 1).take 10,exitCarry ((Q 1).drop 10).reverse 0,
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).drop 10).reverse 0)=
      (Y,0,0)
  original_map :
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0)
      0 0 4 8=Q 3++[16]
  raw_member : (Y,0,0)∈prefixPreimagesWithPorts ((Q 3).take 10) [] 1 0 1 0 4
  exact_terminal_check : terminal16ExactPrefixPossible Y 4 0=true
  filtered_member :
    (Y,0,0)∈(prefixPreimagesWithPorts ((Q 3).take 10) [] 1 0 1 0 4).filter
      (fun row => terminal16ExactPrefixPossible row.1 4 row.2.1)

theorem closing_short_one_annotated_cut
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hShort : ClosingNineWholeMap Q Y) :
    ClosingOpeningWholeState Q B n ∧ ClosingNineWholeMap Q Y ∧
      ClosingShortOneAnnotation Q Y := by
  have hs := hWhole.1.1.2.2
  have hOneLength : (Q 1).length=10 := by
    have hLength := hWhole.2.length_one
    have hM := hShort.source_length
    omega
  have hThreeLength : (Q 3).length=10 := by
    have hLength := hs.length_one_three
    omega
  have hImageLength :
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).length=10 :=
    (aligned_length (Q 1) 1 0).trans hOneLength
  have hOneTake : (Q 1).take 10=Y :=
    (List.take_of_length_le (by omega)).trans hShort.target_whole_word
  have hThreeTake : (Q 3).take 10=Q 3 :=
    List.take_of_length_le (by omega)
  have hOneDrop : (Q 1).drop 10=[] := by
    simpa only [hOneLength] using (List.drop_length (l:=Q 1))
  have hImageDrop :
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).drop 10=[] := by
    simpa only [hImageLength] using
      (List.drop_length (l:=N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0))
  have hSourceZero : exitCarry ((Q 1).drop 10).reverse 0=0 := by
    simp only [hOneDrop,List.reverse_nil,exitCarry]
  have hImageZero :
      exitCarry
        ((N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).drop 10).reverse 0=0 := by
    simp only [hImageDrop,List.reverse_nil,exitCarry]
  have hImageBound :
      bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0) := by
    simpa only [hs.alignment] using hs.two_bounded
  have hImageReverse :
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).reverse 0=0 := by
    simpa only [hs.alignment] using hs.image_reverse
  have hCover := prefix_preimages_with_ports_cover
    (Q 1) [] (Q 3) [16] 1 0 0 0 4 8 hs.one_bounded hImageBound
    (by decide) (by decide) (by decide) (by decide)
    (by omega) ⟨Q 1,rfl⟩ hs.same_one_three_map
  have hRaw : (Y,0,0)∈prefixPreimagesWithPorts ((Q 3).take 10) [] 1 0 1 0 4 := by
    simpa only [hThreeLength,hOneTake,hOneDrop,hImageDrop,List.reverse_nil,
      exitCarry,hs.one_reverse,hImageReverse,hThreeTake] using hCover
  have hBound : bounded (Q 1++[4,10]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hs.one_bounded x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide
  have hCheckOne : terminal16ExactPrefixPossible (Q 1) 4 0=true :=
    terminal16_exact_prefix_possible_of_state (Q 1) [4,10] 4 0
      hBound hs.terminal_one (by rfl)
  have hCheck : terminal16ExactPrefixPossible Y 4 0=true := by
    simpa only [hShort.target_whole_word] using hCheckOne
  have hRow :
      ((Q 1).take 10,exitCarry ((Q 1).drop 10).reverse 0,
        exitCarry
          ((N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0).drop 10).reverse 0)=
        (Y,0,0) := by
    simp only [hOneTake,hSourceZero,hImageZero]
  exact ⟨hWhole,hShort,
    { one_word := hShort.target_whole_word
      one_length := hOneLength
      image_length := hImageLength
      one_prefix := hOneTake
      source_drop_empty := hOneDrop
      image_drop_empty := hImageDrop
      source_endpoint_zero := hSourceZero
      image_endpoint_zero := hImageZero
      actual_row := hRow
      original_map := hs.same_one_three_map
      raw_member := hRaw
      exact_terminal_check := hCheck
      filtered_member := List.mem_filter.mpr ⟨hRaw,hCheck⟩ }⟩

#print axioms UniformCapLeftTailDynamics.ClosingShortOneAnnotatedCut.closing_short_one_annotated_cut
end ClosingShortOneAnnotatedCut
end UniformCapLeftTailDynamics
