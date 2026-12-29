import P196.UniformCapLeftTailDynamics.RootEightPhaseThreeFiveSameWordPredecessor

/-! Exact forward entrance for original saved Q1 query4858.
The tenth phase4 output coefficient is10 plus the SAME Q3 suffix's
reverse-inlet1 carry. The image suffix endpoint is arbitrary.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseThreeFiveSameWordPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThreeFiveSaved4858Entrance

def saved4858EntranceThree : List Nat := [12,17,14,7,10,12,3,12,3,11]
def saved4858EntranceFive : List Nat := [7,13,7,7,8,6,13,12,12,11]
def saved4858EntranceImage (r : Nat) : List Nat := [6,16,9,16,1,5,8,4,8,2+r]

private theorem saved4858_fixed_aligned_prefix
    (r : Nat) (hr : r≤1) :
    N152CarrySeparation.NeutralRunInverse.aligned saved4858EntranceThree 1 r=
      saved4858EntranceImage r := by
  have hCases : r=0 ∨ r=1 := by omega
  rcases hCases with rfl | rfl <;> rfl

private theorem saved4858_fixed_padded_prefix
    (H : List Nat) (r : Nat) (hr : r≤1)
    (hH : exitCarry H.reverse 1≤1) :
    (paddedScan (saved4858EntranceImage r++H) 0 1
      (1+exitCarry (saved4858EntranceImage r++H).reverse 1) 4).take 10=
      [7,13,7,7,8,6,13,12,12,10+r] := by
  have hR : r=0 ∨ r=1 := by omega
  have hS : exitCarry H.reverse 1=0 ∨ exitCarry H.reverse 1=1 := by omega
  rcases hR with rfl | rfl <;>
    rcases hS with hs | hs <;>
    simp only [saved4858EntranceImage,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      List.take_succ_cons,List.take_zero]

theorem saved4858_forward_prefix
    (R : List Nat) (hR : bounded R)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (saved4858EntranceThree++R) 1 1)) :
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (saved4858EntranceThree++R) 1 1)
      0 1 (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (saved4858EntranceThree++R) 1 1).reverse 1) 4).take 10=
      [7,13,7,7,8,6,13,12,12,10+exitCarry R.reverse 1] := by
  let r := exitCarry R.reverse 1
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
  have hr : r≤1 :=
    exit_bound R.reverse 1 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hForward : exitCarry saved4858EntranceThree 1=1 := rfl
  have hSplit :
      N152CarrySeparation.NeutralRunInverse.aligned (saved4858EntranceThree++R) 1 1=
        saved4858EntranceImage r++H := by
    rw [aligned_append,hForward,saved4858_fixed_aligned_prefix r hr]
  have hBoundH : bounded H := by
    intro x hx
    apply hImage x
    rw [hSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hReverseH : exitCarry H.reverse 1≤1 :=
    exit_bound H.reverse 1 (by decide)
      (fun x hx => hBoundH x (List.mem_reverse.mp hx))
  simpa only [hSplit,r] using
    (saved4858_fixed_padded_prefix H r hr hReverseH)

theorem saved4858_entrance_source_one
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseThreeFiveWholeState Q B n)
    (hThree : (Q 3).take 10=saved4858EntranceThree)
    (hFive : (Q 5).take 10=saved4858EntranceFive) :
    PhaseThreeFiveWholeState Q B n ∧
      10≤(Q 3).length ∧ 10≤(Q 5).length ∧
      exitCarry ((Q 3).drop 10).reverse 1=1 := by
  have hs := hParent.2.2
  have hSplitThree : Q 3=saved4858EntranceThree++(Q 3).drop 10 := by
    rw [←hThree,List.take_append_drop]
  have hSplitFive : Q 5=saved4858EntranceFive++(Q 5).drop 10 := by
    rw [←hFive,List.take_append_drop]
  have hSizeThree : 10≤(Q 3).length := by
    have hLength := congrArg List.length hSplitThree
    simp only [List.length_append] at hLength
    change (Q 3).length=10+((Q 3).drop 10).length at hLength
    omega
  have hSizeFive : 10≤(Q 5).length := by
    have hLength := congrArg List.length hSplitFive
    simp only [List.length_append] at hLength
    change (Q 5).length=10+((Q 5).drop 10).length at hLength
    omega
  have hR : bounded ((Q 3).drop 10) := by
    intro x hx
    apply hs.three_bounded x
    have hm : x∈(Q 3).take 10++(Q 3).drop 10 :=
      List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hImage :
      bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1) := by
    simpa only [←hs.alignment] using hs.four_bounded
  have hSplitImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned
        (saved4858EntranceThree++(Q 3).drop 10) 1 1) := by
    rw [←hSplitThree]
    exact hImage
  have hOutput := saved4858_forward_prefix ((Q 3).drop 10) hR hSplitImage
  rw [←hSplitThree,hs.same_three_five_map] at hOutput
  have hTarget : (Q 5++[10]).take 10=saved4858EntranceFive := by
    calc
      (Q 5++[10]).take 10=
          ((saved4858EntranceFive++(Q 5).drop 10)++[10]).take 10 :=
        congrArg (fun X : List Nat => (X++[10]).take 10) hSplitFive
      _=saved4858EntranceFive := rfl
  have hCell := congrArg (fun X : List Nat => (X.drop 9).headD 0)
    (hTarget.symm.trans hOutput)
  change (11 : Nat)=10+exitCarry ((Q 3).drop 10).reverse 1 at hCell
  have hOne : exitCarry ((Q 3).drop 10).reverse 1=1 := by omega
  exact ⟨hParent,hSizeThree,hSizeFive,hOne⟩

#print axioms saved4858_fixed_aligned_prefix
#print axioms saved4858_fixed_padded_prefix
#print axioms saved4858_forward_prefix
#print axioms saved4858_entrance_source_one

end PhaseThreeFiveSaved4858Entrance
end UniformCapLeftTailDynamics
