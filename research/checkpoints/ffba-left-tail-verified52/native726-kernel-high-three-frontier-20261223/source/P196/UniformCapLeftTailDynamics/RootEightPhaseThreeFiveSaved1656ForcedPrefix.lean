import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeSaved1656SourceOneActual
import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveSameWordPredecessor

/-! The accepted saved1656 source-one restriction forces the next phase5 prefix.
The SAME whole parent and parameter n are retained. The Q3 forward exit is0;
the image suffix reverse endpoint is arbitrary. Both original Q5 target
prefixes ending12 or13 are excluded jointly with this Q3 prefix.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThreeFiveSameWordPredecessor
open PhaseOneThreeSameWordPredecessor ClosingOpeningSameWordPredecessor
open PhaseOneThreeSaved1656PrefixCover PhaseOneThreeSaved1656SourceOneActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThreeFiveSaved1656ForcedPrefix

def saved1656ImageOne : List Nat := [6,16,9,16,1,5,8,13,3,10]
def saved1656ForcedFive : List Nat := [7,13,7,7,8,6,13,12,7,4]

private theorem saved1656_fixed_padded_prefix
    (H : List Nat) (hH : exitCarry H.reverse 1≤1) :
    (paddedScan (saved1656ImageOne++H) 0 1
      (1+exitCarry (saved1656ImageOne++H).reverse 1) 4).take 10=
      saved1656ForcedFive := by
  have hS : exitCarry H.reverse 1=0 ∨ exitCarry H.reverse 1=1 := by omega
  rcases hS with hs | hs <;>
    simp only [saved1656ImageOne,saved1656ForcedFive,
      List.cons_append,List.nil_append,padded_scan_cons,
      List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      List.take_succ_cons,List.take_zero]

theorem saved1656_forward_source_one_prefix
    (R : List Nat) (hCarry : exitCarry R.reverse 1=1)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (query1656Target++R) 1 1)) :
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (query1656Target++R) 1 1)
      0 1 (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (query1656Target++R) 1 1).reverse 1) 4).take 10=
      saved1656ForcedFive := by
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 0 1
  have hForward : exitCarry query1656Target 1=0 := rfl
  have hSplit :
      N152CarrySeparation.NeutralRunInverse.aligned (query1656Target++R) 1 1=
        saved1656ImageOne++H := by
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
  simpa only [hSplit] using (saved1656_fixed_padded_prefix H hReverseH)

theorem phase3_saved1656_forced_phase5_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseOneThreeWholeState Q B n)
    (hThree : (Q 3).take 10=query1656Target) :
    PhaseOneThreeWholeState Q B n ∧
      (Q 5).take 10=saved1656ForcedFive := by
  have hs := hParent.1.2.2
  have hOne : exitCarry ((Q 3).drop 10).reverse 1=1 :=
    (phase3_saved1656_source_one Q B n hParent hThree).2.2
  have hSplitThree : Q 3=query1656Target++(Q 3).drop 10 := by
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
        (query1656Target++(Q 3).drop 10) 1 1) := by
    rw [←hSplitThree]
    exact hImage
  have hOutput :=
    saved1656_forward_source_one_prefix ((Q 3).drop 10) hOne hSplitImage
  rw [←hSplitThree,hs.same_three_five_map] at hOutput
  have hTarget : (Q 5++[10]).take 10=(Q 5).take 10 := by
    simp only [List.take_append,Nat.sub_eq_zero_of_le hSizeFive,
      List.take_zero,List.append_nil]
  exact ⟨hParent,hTarget.symm.trans hOutput⟩

theorem closing_saved1656_forced_phase5_prefix
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hThree : (Q 3).take 10=query1656Target) :
    ClosingOpeningWholeState Q B n ∧
      (Q 5).take 10=saved1656ForcedFive := by
  have hForced :=
    (phase3_saved1656_forced_phase5_prefix Q B n hWhole.1.1 hThree).2
  exact ⟨hWhole,hForced⟩

theorem closing_saved1656_original_targets_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hThree : (Q 3).take 10=query1656Target)
    (hFive : (Q 5).take 10=[7,13,7,7,8,6,13,12,7,12] ∨
      (Q 5).take 10=[7,13,7,7,8,6,13,12,7,13]) :
    False := by
  have hForced := (closing_saved1656_forced_phase5_prefix Q B n hWhole hThree).2
  have hLast := congrArg (fun X : List Nat => (X.drop 9).headD 0) hForced
  rcases hFive with hFive | hFive
  · rw [hFive] at hLast
    change (12 : Nat)=4 at hLast
    omega
  · rw [hFive] at hLast
    change (13 : Nat)=4 at hLast
    omega

#print axioms saved1656_fixed_padded_prefix
#print axioms saved1656_forward_source_one_prefix
#print axioms phase3_saved1656_forced_phase5_prefix
#print axioms closing_saved1656_forced_phase5_prefix
#print axioms closing_saved1656_original_targets_impossible
end PhaseThreeFiveSaved1656ForcedPrefix
end UniformCapLeftTailDynamics
