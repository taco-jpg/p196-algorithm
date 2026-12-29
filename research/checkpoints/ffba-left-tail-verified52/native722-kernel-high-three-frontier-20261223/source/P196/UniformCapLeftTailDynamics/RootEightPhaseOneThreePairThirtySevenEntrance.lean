import P196.UniformCapLeftTailDynamics.RootEightPhaseOneThreeSameWordPredecessor

/-! A fixed-source entrance for the saved pair37 word.
The tenth output cell is 3 plus the reverse0 carry of the SAME source suffix.
The image suffix remains arbitrary; its endpoint is only bounded by one.
No inverse list or terminal checker is evaluated by these proofs.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse PhaseOneThreeSameWordPredecessor
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseOneThreePairThirtySevenEntrance

def pair37EntranceOne : List Nat := [12,12,10,15,16,10,2,10,1,0]
def pair37EntranceThree : List Nat := [10,12,8,5,8,6,7,6,3,3]
def pair37EntranceImage (r : Nat) : List Nat := [6,6,2,12,14,1,6,0,3,r]

private theorem pair37_fixed_aligned_prefix
    (r : Nat) (hr : r≤1) :
    N152CarrySeparation.NeutralRunInverse.aligned pair37EntranceOne 1 r=
      pair37EntranceImage r := by
  have hCases : r=0 ∨ r=1 := by omega
  rcases hCases with rfl | rfl <;> rfl

private theorem pair37_fixed_padded_prefix
    (H : List Nat) (r : Nat) (hr : r≤1)
    (hH : exitCarry H.reverse 0≤1) :
    (paddedScan (pair37EntranceImage r++H) 0 0 4 8).take 10=
      [10,12,8,5,8,6,7,6,3,3+r] := by
  have hR : r=0 ∨ r=1 := by omega
  have hS : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
  rcases hR with rfl | rfl <;>
    rcases hS with hs | hs <;>
    simp only [pair37EntranceImage,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      List.take_succ_cons,List.take_zero]

theorem pair37_forward_prefix
    (R : List Nat) (hR : bounded R)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (pair37EntranceOne++R) 1 0)) :
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (pair37EntranceOne++R) 1 0)
      0 0 4 8).take 10=
      [10,12,8,5,8,6,7,6,3,3+exitCarry R.reverse 0] := by
  let r := exitCarry R.reverse 0
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 0 0
  have hr : r≤1 :=
    exit_bound R.reverse 0 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hForward : exitCarry pair37EntranceOne 1=0 := rfl
  have hSplit :
      N152CarrySeparation.NeutralRunInverse.aligned (pair37EntranceOne++R) 1 0=
        pair37EntranceImage r++H := by
    rw [aligned_append,hForward,pair37_fixed_aligned_prefix r hr]
  have hBoundH : bounded H := by
    intro x hx
    apply hImage x
    rw [hSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hReverseH : exitCarry H.reverse 0≤1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hBoundH x (List.mem_reverse.mp hx))
  simpa only [hSplit,r] using
    (pair37_fixed_padded_prefix H r hr hReverseH)

theorem pair37_entrance_source_zero
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hParent : PhaseOneThreeWholeState Q B n)
    (hOne : (Q 1).take 10=pair37EntranceOne)
    (hThree : (Q 3).take 10=pair37EntranceThree) :
    PhaseOneThreeWholeState Q B n ∧
      10≤(Q 1).length ∧ 10≤(Q 3).length ∧
      exitCarry ((Q 1).drop 10).reverse 0=0 := by
  have hs := hParent.2.2
  have hSplitOne : Q 1=pair37EntranceOne++(Q 1).drop 10 := by
    rw [←hOne,List.take_append_drop]
  have hSplitThree : Q 3=pair37EntranceThree++(Q 3).drop 10 := by
    rw [←hThree,List.take_append_drop]
  have hSizeOne : 10≤(Q 1).length := by
    have hLength := congrArg List.length hSplitOne
    simp only [List.length_append] at hLength
    change (Q 1).length=10+((Q 1).drop 10).length at hLength
    omega
  have hSizeThree : 10≤(Q 3).length := by
    have hLength := congrArg List.length hSplitThree
    simp only [List.length_append] at hLength
    change (Q 3).length=10+((Q 3).drop 10).length at hLength
    omega
  have hR : bounded ((Q 1).drop 10) := by
    intro x hx
    apply hs.one_bounded x
    have hm : x∈(Q 1).take 10++(Q 1).drop 10 :=
      List.mem_append.mpr (Or.inr hx)
    simpa only [List.take_append_drop] using hm
  have hImage :
      bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 1) 1 0) := by
    simpa only [←hs.alignment] using hs.two_bounded
  have hSplitImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned
        (pair37EntranceOne++(Q 1).drop 10) 1 0) := by
    rw [←hSplitOne]
    exact hImage
  have hOutput := pair37_forward_prefix ((Q 1).drop 10) hR hSplitImage
  rw [←hSplitOne,hs.same_one_three_map] at hOutput
  have hTarget : (Q 3++[16]).take 10=pair37EntranceThree := by
    calc
      (Q 3++[16]).take 10=
          ((pair37EntranceThree++(Q 3).drop 10)++[16]).take 10 :=
        congrArg (fun X : List Nat => (X++[16]).take 10) hSplitThree
      _=pair37EntranceThree := rfl
  have hCell := congrArg (fun X : List Nat => (X.drop 9).headD 0)
    (hTarget.symm.trans hOutput)
  change (3 : Nat)=3+exitCarry ((Q 1).drop 10).reverse 0 at hCell
  have hZero : exitCarry ((Q 1).drop 10).reverse 0=0 := by omega
  exact ⟨hParent,hSizeOne,hSizeThree,hZero⟩

#print axioms pair37_fixed_aligned_prefix
#print axioms pair37_fixed_padded_prefix
#print axioms pair37_forward_prefix
#print axioms pair37_entrance_source_zero

end PhaseOneThreePairThirtySevenEntrance
end UniformCapLeftTailDynamics
