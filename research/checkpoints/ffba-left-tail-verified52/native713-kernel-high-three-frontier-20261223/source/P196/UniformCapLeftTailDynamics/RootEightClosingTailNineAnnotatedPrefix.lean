import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor
import Init.Data.List.Nat.TakeDrop

/-! Exact filtered closing-tail cuts on the same actual closing and opening words.
The nine-cell cover retains the full-cut endpoint pair (1,0). A ten-cell
Q1 prefix supplies only the nine-cell source bound used here.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open CarryAnnotatedPrefixInverse TerminalSixteenExactReversePrefixBounds
open BackwardResidualCarryCompatibility ClosingOpeningSameWordPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingTailNineAnnotatedPrefix

def ClosingTailEndpoint (Q : Nat → List Nat) (k : Nat) : EndpointRow :=
  ((ClosingTail Q).take k,exitCarry ((ClosingTail Q).drop k).reverse 1,
    exitCarry ((ClosingImage Q).drop k).reverse 0)

def ClosingTerminalRows (ys seed : List Nat) : List EndpointRow :=
  (ClosingOneRows ys seed).filter
    (fun row => terminal16ExactPrefixPossible row.1 1 row.2.1)

structure ClosingFilteredCut
    (Q : Nat → List Nat) (seed : List Nat) (k : Nat) : Prop where
  source_size : k≤(ClosingTail Q).length
  image_size : k≤(ClosingImage Q).length
  target_size : k≤(Q 1).length
  source_prefix_length : ((ClosingTail Q).take k).length=k
  image_prefix_length : ((ClosingImage Q).take k).length=k
  target_prefix_length : ((Q 1).take k).length=k
  source_split : ClosingTail Q=(ClosingTail Q).take k++(ClosingTail Q).drop k
  image_split : ClosingImage Q=(ClosingImage Q).take k++(ClosingImage Q).drop k
  target_split : Q 1=(Q 1).take k++(Q 1).drop k
  complete_cut_map :
    paddedScan (ClosingImage Q) 1 0 (3+exitCarry (ClosingImage Q).reverse 0) 2=
      (Q 1).take k++(Q 1).drop k
  bounded_terminal_cut :
    bounded ((ClosingTail Q).take k++((ClosingTail Q).drop k++[10,13]))
  terminal_cut :
    Terminal16State ((ClosingTail Q).take k++((ClosingTail Q).drop k++[10,13])) 1
  terminal_endpoint :
    exitCarry ((ClosingTail Q).drop k++[10,13]).reverse 1=
      exitCarry ((ClosingTail Q).drop k).reverse 1
  seed_prefix : ∃ R, ClosingTail Q=seed++R
  raw_member : ClosingTailEndpoint Q k∈ClosingOneRows ((Q 1).take k) seed
  exact_check :
    terminal16ExactPrefixPossible ((ClosingTail Q).take k) 1
      (exitCarry ((ClosingTail Q).drop k).reverse 1)=true
  filtered_member : ClosingTailEndpoint Q k∈ClosingTerminalRows ((Q 1).take k) seed
  full_cut_endpoints :
    k=(ClosingTail Q).length →
      exitCarry ((ClosingTail Q).drop k).reverse 1=1 ∧
      exitCarry ((ClosingImage Q).drop k).reverse 0=0

theorem closing_tail_filtered_cut
    (Q : Nat → List Nat) (B seed : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hk : k≤(ClosingTail Q).length)
    (hSeed : ∃ R, ClosingTail Q=seed++R) :
    ClosingOpeningWholeState Q B n ∧ ClosingFilteredCut Q seed k := by
  obtain ⟨hParent,hSourceSize,hPrefix,hMember,hCheck,hFull⟩ :=
    closing_one_annotated_predecessor Q B seed n k hWhole hk hSeed
  have h := hWhole.2
  have hImageLength : (ClosingImage Q).length=(ClosingTail Q).length :=
    aligned_length (ClosingTail Q) 0 1
  have hImageSize : k≤(ClosingImage Q).length := by
    rw [hImageLength]
    exact hk
  have hTargetSize : k≤(Q 1).length := by
    rw [←h.length_one]
    exact Nat.le_trans hk (Nat.le_succ _)
  have hMap :
      paddedScan (ClosingImage Q) 1 0 (3+exitCarry (ClosingImage Q).reverse 0) 2=
        (Q 1).take k++(Q 1).drop k := by
    simpa only [List.take_append_drop] using h.same_one_map
  have hWholeBound : bounded (ClosingTail Q++[10,13]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact h.source_bounded x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      rcases hx with rfl | rfl <;> decide
  have hTerminalSplit :
      (ClosingTail Q).take k++((ClosingTail Q).drop k++[10,13])=
        ClosingTail Q++[10,13] := by
    rw [←List.append_assoc,List.take_append_drop]
  have hBound :
      bounded ((ClosingTail Q).take k++((ClosingTail Q).drop k++[10,13])) := by
    rw [hTerminalSplit]
    exact hWholeBound
  have hState :
      Terminal16State ((ClosingTail Q).take k++((ClosingTail Q).drop k++[10,13])) 1 := by
    rw [hTerminalSplit]
    exact h.source_terminal
  have hRaw : ClosingTailEndpoint Q k∈ClosingOneRows ((Q 1).take k) seed := by
    simpa only [ClosingTailEndpoint] using hMember
  have hFiltered :
      ClosingTailEndpoint Q k∈ClosingTerminalRows ((Q 1).take k) seed := by
    apply List.mem_filter.mpr
    exact ⟨hRaw,by simpa only [ClosingTailEndpoint] using hCheck⟩
  exact ⟨hParent,
    { source_size := hSourceSize
      image_size := hImageSize
      target_size := hTargetSize
      source_prefix_length := List.length_take_of_le hk
      image_prefix_length := List.length_take_of_le hImageSize
      target_prefix_length := List.length_take_of_le hTargetSize
      source_split := (List.take_append_drop k (ClosingTail Q)).symm
      image_split := (List.take_append_drop k (ClosingImage Q)).symm
      target_split := (List.take_append_drop k (Q 1)).symm
      complete_cut_map := hMap
      bounded_terminal_cut := hBound
      terminal_cut := hState
      terminal_endpoint := terminal_ten_thirteen_reverse_one ((ClosingTail Q).drop k)
      seed_prefix := hPrefix
      raw_member := hRaw
      exact_check := hCheck
      filtered_member := hFiltered
      full_cut_endpoints := hFull }⟩

theorem closing_tail_nine_filtered_cover
    (Q : Nat → List Nat) (B seed : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hNine : 9≤(ClosingTail Q).length)
    (hSeed : ∃ R, ClosingTail Q=seed++R) :
    ClosingOpeningWholeState Q B n ∧ ClosingFilteredCut Q seed 9 := by
  exact closing_tail_filtered_cut Q B seed n 9 hWhole hNine hSeed

theorem closing_tail_nine_from_one_take_ten
    (Q : Nat → List Nat) (B Y : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hY : Y.length=10) (hTake : (Q 1).take 10=Y) :
    ClosingOpeningWholeState Q B n ∧
      ClosingFilteredCut Q [] 9 ∧
      10≤(Q 1).length ∧ Q 1=Y++(Q 1).drop 10 ∧
      (Q 1).take 9=Y.take 9 ∧
      ClosingTailEndpoint Q 9∈ClosingTerminalRows (Y.take 9) [] := by
  have hTakeLength : ((Q 1).take 10).length=10 := by
    rw [hTake,hY]
  have hTargetSize : 10≤(Q 1).length := by
    have hBound := List.length_take_le' 10 (Q 1)
    rw [hTakeLength] at hBound
    exact hBound
  have hNine : 9≤(ClosingTail Q).length := by
    have hLength := hWhole.2.length_one
    omega
  obtain ⟨hParent,hCut⟩ := closing_tail_nine_filtered_cover Q B [] n hWhole
    hNine ⟨ClosingTail Q,rfl⟩
  have hWholeTarget : Q 1=Y++(Q 1).drop 10 := by
    simpa only [hTake] using (List.take_append_drop 10 (Q 1)).symm
  have hTargetNine : (Q 1).take 9=Y.take 9 := by
    simpa only [List.take_take] using congrArg (List.take 9) hTake
  have hFiltered : ClosingTailEndpoint Q 9∈ClosingTerminalRows (Y.take 9) [] := by
    rw [←hTargetNine]
    exact hCut.filtered_member
  exact ⟨hParent,hCut,hTargetSize,hWholeTarget,hTargetNine,hFiltered⟩

#print axioms UniformCapLeftTailDynamics.ClosingTailNineAnnotatedPrefix.closing_tail_filtered_cut
#print axioms UniformCapLeftTailDynamics.ClosingTailNineAnnotatedPrefix.closing_tail_nine_filtered_cover
#print axioms UniformCapLeftTailDynamics.ClosingTailNineAnnotatedPrefix.closing_tail_nine_from_one_take_ten
end ClosingTailNineAnnotatedPrefix
end UniformCapLeftTailDynamics
