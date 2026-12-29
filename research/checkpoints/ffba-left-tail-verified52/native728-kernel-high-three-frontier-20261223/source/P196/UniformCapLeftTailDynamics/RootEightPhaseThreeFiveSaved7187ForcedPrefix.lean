import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeSaved7187SourceZeroActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveSameWordPredecessor

/-! Complete saved query7187 source-zero restriction forces the next phase5 prefix.
The SAME whole parent and arbitrary n are retained. Forward exit is1;
the image suffix reverse endpoint is arbitrary. The original joint Q5
prefix is excluded by its final coefficient. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThreeFiveSameWordPredecessor
open PhaseOneThreeSameWordPredecessor ClosingOpeningSameWordPredecessor
open PhaseOneThreeSaved7187PrefixCover PhaseOneThreeSaved7187SourceZeroActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThreeFiveSaved7187ForcedPrefix

def saved7187ImageZero : List Nat := [2,1,11,14,12,12,18,5,13,13]
def saved7187ForcedFive : List Nat := [3,3,3,7,8,6,12,14,9,8]

private theorem saved7187_fixed_padded_prefix
    (H : List Nat) (hH : exitCarry H.reverse 1≤1) :
    (paddedScan (saved7187ImageZero++H) 0 1
      (1+exitCarry (saved7187ImageZero++H).reverse 1) 4).take 10=
      saved7187ForcedFive := by
  have hS : exitCarry H.reverse 1=0 ∨ exitCarry H.reverse 1=1 := by omega
  rcases hS with hs | hs <;>
    simp only [saved7187ImageZero,saved7187ForcedFive,
      List.cons_append,List.nil_append,padded_scan_cons,
      List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      List.take_succ_cons,List.take_zero]

theorem saved7187_forward_source_zero_prefix
    (R : List Nat) (hCarry : exitCarry R.reverse 1=0)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (query7187Target++R) 1 1)) :
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (query7187Target++R) 1 1)
      0 1 (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (query7187Target++R) 1 1).reverse 1) 4).take 10=
      saved7187ForcedFive := by
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
  have hForward : exitCarry query7187Target 1=1 := rfl
  have hSplit :
      N152CarrySeparation.NeutralRunInverse.aligned (query7187Target++R) 1 1=
        saved7187ImageZero++H := by
    rw [aligned_append,hForward,hCarry]
    rfl
  have hBoundH : bounded H := by
    intro x hx
    apply hImage x
    rw [hSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hReverseH : exitCarry H.reverse 1≤1 :=
    exit_bound H.reverse 1 (by decide)
      (fun x hx => hBoundH x (List.mem_reverse.mp hx))
  simpa only [hSplit] using (saved7187_fixed_padded_prefix H hReverseH)

theorem phase3_saved7187_forced_phase5_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseOneThreeWholeState Q B n)
    (hThree : (Q 3).take 10=query7187Target) :
    PhaseOneThreeWholeState Q B n ∧
      (Q 5).take 10=saved7187ForcedFive := by
  have hs := hParent.1.2.2
  have hZero : exitCarry ((Q 3).drop 10).reverse 1=0 :=
    (phase3_saved7187_source_zero Q B n hParent hThree).2.2
  have hSplitThree : Q 3=query7187Target++(Q 3).drop 10 := by
    rw [←hThree,List.take_append_drop]
  have hTakeLength : ((Q 3).take 10).length=10 := by
    rw [hThree]
    rfl
  have hTakeBound := List.length_take_le' 10 (Q 3)
  have hSizeThree : 10≤(Q 3).length := by omega
  have hSizeFive : 10≤(Q 5).length := by
    rw [←hs.length_three_five]
    exact hSizeThree
  have hImage :
      bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1) := by
    simpa only [←hs.alignment] using hs.four_bounded
  have hSplitImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned
        (query7187Target++(Q 3).drop 10) 1 1) := by
    rw [←hSplitThree]
    exact hImage
  have hOutput :=
    saved7187_forward_source_zero_prefix ((Q 3).drop 10) hZero hSplitImage
  rw [←hSplitThree,hs.same_three_five_map] at hOutput
  have hTarget : (Q 5++[10]).take 10=(Q 5).take 10 :=
    List.take_append_of_le_length hSizeFive
  exact ⟨hParent,hTarget.symm.trans hOutput⟩

theorem closing_saved7187_forced_phase5_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hThree : (Q 3).take 10=query7187Target) :
    ClosingOpeningWholeState Q B n ∧
      (Q 5).take 10=saved7187ForcedFive := by
  have hForced :=
    (phase3_saved7187_forced_phase5_prefix Q B n hWhole.1.1 hThree).2
  exact ⟨hWhole,hForced⟩

theorem closing_saved7187_original_target_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hThree : (Q 3).take 10=query7187Target)
    (hFive : (Q 5).take 10=[3,3,3,7,8,6,12,14,9,9]) :
    False := by
  have hForced := (closing_saved7187_forced_phase5_prefix Q B n hWhole hThree).2
  have hLast := congrArg (fun X : List Nat => (X.drop 9).headD 0) hForced
  rw [hFive] at hLast
  change (9 : Nat)=8 at hLast
  omega

#print axioms saved7187_fixed_padded_prefix
#print axioms saved7187_forward_source_zero_prefix
#print axioms phase3_saved7187_forced_phase5_prefix
#print axioms closing_saved7187_forced_phase5_prefix
#print axioms closing_saved7187_original_target_impossible
end PhaseThreeFiveSaved7187ForcedPrefix
end UniformCapLeftTailDynamics
