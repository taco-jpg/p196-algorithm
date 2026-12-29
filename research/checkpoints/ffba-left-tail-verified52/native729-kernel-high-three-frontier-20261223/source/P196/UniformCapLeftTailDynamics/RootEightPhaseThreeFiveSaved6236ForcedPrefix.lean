import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeSaved6236SourceZeroActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveSameWordPredecessor

/-! Complete saved query6236 source-zero restriction forces the next phase5 prefix.
The SAME whole parent and arbitrary n are retained. Forward exit is1;
the image suffix reverse endpoint is arbitrary. The original joint Q5
prefix is excluded by its final coefficient. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThreeFiveSameWordPredecessor
open PhaseOneThreeSameWordPredecessor ClosingOpeningSameWordPredecessor
open PhaseOneThreeSaved6236PrefixCover PhaseOneThreeSaved6236SourceZeroActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThreeFiveSaved6236ForcedPrefix

def saved6236ImageZero : List Nat := [6,16,9,16,1,5,8,8,18,8]
def saved6236ForcedFive : List Nat := [7,13,7,7,8,6,13,16,17,17]

private theorem saved6236_fixed_padded_prefix
    (H : List Nat) (hH : exitCarry H.reverse 1≤1) :
    (paddedScan (saved6236ImageZero++H) 0 1
      (1+exitCarry (saved6236ImageZero++H).reverse 1) 4).take 10=
      saved6236ForcedFive := by
  have hS : exitCarry H.reverse 1=0 ∨ exitCarry H.reverse 1=1 := by omega
  rcases hS with hs | hs <;>
    simp only [saved6236ImageZero,saved6236ForcedFive,
      List.cons_append,List.nil_append,padded_scan_cons,
      List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      List.take_succ_cons,List.take_zero]

theorem saved6236_forward_source_zero_prefix
    (R : List Nat) (hCarry : exitCarry R.reverse 1=0)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (query6236Target++R) 1 1)) :
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (query6236Target++R) 1 1)
      0 1 (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (query6236Target++R) 1 1).reverse 1) 4).take 10=
      saved6236ForcedFive := by
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
  have hForward : exitCarry query6236Target 1=1 := rfl
  have hSplit :
      N152CarrySeparation.NeutralRunInverse.aligned (query6236Target++R) 1 1=
        saved6236ImageZero++H := by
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
  simpa only [hSplit] using (saved6236_fixed_padded_prefix H hReverseH)

theorem phase3_saved6236_forced_phase5_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseOneThreeWholeState Q B n)
    (hThree : (Q 3).take 10=query6236Target) :
    PhaseOneThreeWholeState Q B n ∧
      (Q 5).take 10=saved6236ForcedFive := by
  have hs := hParent.1.2.2
  have hZero : exitCarry ((Q 3).drop 10).reverse 1=0 :=
    (phase3_saved6236_source_zero Q B n hParent hThree).2.2
  have hSplitThree : Q 3=query6236Target++(Q 3).drop 10 := by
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
        (query6236Target++(Q 3).drop 10) 1 1) := by
    rw [←hSplitThree]
    exact hImage
  have hOutput :=
    saved6236_forward_source_zero_prefix ((Q 3).drop 10) hZero hSplitImage
  rw [←hSplitThree,hs.same_three_five_map] at hOutput
  have hTarget : (Q 5++[10]).take 10=(Q 5).take 10 :=
    List.take_append_of_le_length hSizeFive
  exact ⟨hParent,hTarget.symm.trans hOutput⟩

theorem closing_saved6236_forced_phase5_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hThree : (Q 3).take 10=query6236Target) :
    ClosingOpeningWholeState Q B n ∧
      (Q 5).take 10=saved6236ForcedFive := by
  have hForced :=
    (phase3_saved6236_forced_phase5_prefix Q B n hWhole.1.1 hThree).2
  exact ⟨hWhole,hForced⟩

theorem closing_saved6236_original_target_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hThree : (Q 3).take 10=query6236Target)
    (hFive : (Q 5).take 10=[7,13,7,7,8,6,13,16,17,9]) :
    False := by
  have hForced := (closing_saved6236_forced_phase5_prefix Q B n hWhole hThree).2
  have hLast := congrArg (fun X : List Nat => (X.drop 9).headD 0) hForced
  rw [hFive] at hLast
  change (9 : Nat)=17 at hLast
  omega

#print axioms saved6236_fixed_padded_prefix
#print axioms saved6236_forward_source_zero_prefix
#print axioms phase3_saved6236_forced_phase5_prefix
#print axioms closing_saved6236_forced_phase5_prefix
#print axioms closing_saved6236_original_target_impossible
end PhaseThreeFiveSaved6236ForcedPrefix
end UniformCapLeftTailDynamics
