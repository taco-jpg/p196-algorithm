import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import Init.Data.List.Nat.TakeDrop

/-! Exact phase28 continuation of the original U9 Q27 eighth5 prefix.
The source cut9 is independent of the earlier cut10. Its own source/image
reverse1 carries and the literal target10 border are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseTwentyEightCut

def u9SevenPhaseTwentySevenNinePrefix : List Nat :=
  [5,11,10,15,1,6,6,5,8]

def u9SevenPhaseTwentyNinePrefix (s : Nat) : List Nat :=
  [10,6,5,4,5,6,6,4,8+s]

theorem phase28_u9_seven_nine_cell_complete_cut
    (W V : List Nat) (hW : bounded W) (hV : bounded V)
    (hImage : bounded (aligned (u9SevenPhaseTwentySevenNinePrefix++W) 1 1))
    (hMap : paddedScan (aligned (u9SevenPhaseTwentySevenNinePrefix++W) 1 1)
      0 1 (7+exitCarry (aligned (u9SevenPhaseTwentySevenNinePrefix++W) 1 1).reverse 1)
      4=V++[10]) :
    ∃ T, V=u9SevenPhaseTwentyNinePrefix (exitCarry W.reverse 1)++T ∧
      V.drop 9=T ∧ V.take 9=u9SevenPhaseTwentyNinePrefix (exitCarry W.reverse 1) ∧
      bounded T ∧ T.length=W.length ∧ exitCarry W.reverse 1≤1 ∧
      Terminal16State (T++[10,13]) (7+exitCarry W.reverse 1) ∧
      AlignedPaddedState W (T++[10]) 0 1 1
        (7+exitCarry W.reverse 1) 4 (exitCarry W.reverse 1) ∧
      paddedScan (aligned W 0 1) 1 1
        (6+exitCarry W.reverse 1+exitCarry (aligned W 0 1).reverse 1)
        4=T++[10] := by
  let s := exitCarry W.reverse 1
  have hs : s≤1 := exit_bound W.reverse 1 (by decide)
    (fun a ha => hW a (List.mem_reverse.mp ha))
  let d := 16+s
  let G := aligned W 0 1
  have hsCases : s=0 ∨ s=1 := by omega
  have hForward : exitCarry u9SevenPhaseTwentySevenNinePrefix 1=0 := by rfl
  have hFixed : aligned u9SevenPhaseTwentySevenNinePrefix 1 s=
      [12,3,2,11,3,12,12,10,d] := by
    dsimp only [d]
    rcases hsCases with s0|s1
    · rw [s0]; rfl
    · rw [s1]; rfl
  have hForm : aligned (u9SevenPhaseTwentySevenNinePrefix++W) 1 1=
      [12,3,2,11,3,12,12,10,d]++G := by
    rw [aligned_append,hForward]
    change aligned u9SevenPhaseTwentySevenNinePrefix 1 s++G=
      [12,3,2,11,3,12,12,10,d]++G
    rw [hFixed]
  have hG : bounded G := fun a ha => hImage a
    (by rw [hForm]; exact List.mem_append.mpr (Or.inr ha))
  let u := exitCarry G.reverse 1
  have hu : u≤1 := exit_bound G.reverse 1 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hdq : (d+u)/10=1 := by dsimp only [d]; omega
  have hdm : (d+u)%10=6+s+u := by dsimp only [d]; omega
  have hd1q : (d+1)/10=1 := by dsimp only [d]; omega
  have hd1m : (d+1)%10=7+s := by dsimp only [d]; omega
  have hLast : (7+s)+1=8+s := by omega
  have hFixedScan :
      paddedScan (aligned (u9SevenPhaseTwentySevenNinePrefix++W) 1 1)
        0 1 (7+exitCarry (aligned (u9SevenPhaseTwentySevenNinePrefix++W) 1 1).reverse 1)
        4=u9SevenPhaseTwentyNinePrefix s++paddedScan G 1 1 (6+s+u) 4 := by
    rw [hForm]
    simp only [u9SevenPhaseTwentyNinePrefix,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      hdq,hdm,hd1q,hd1m,hLast,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add,u]
  have hFull : u9SevenPhaseTwentyNinePrefix s++
      paddedScan G 1 1 (6+s+u) 4=V++[10] := hFixedScan.symm.trans hMap
  have hVLength : 9≤V.length := by
    have hh := congrArg (fun A : List Nat => A.length) hFull
    simp only [u9SevenPhaseTwentyNinePrefix,List.length_append,List.length_cons,
      List.length_nil,padded_scan_length,Nat.reduceAdd] at hh
    omega
  have hTake : V.take 9=u9SevenPhaseTwentyNinePrefix s := by
    have hh := congrArg (fun A : List Nat => A.take 9) hFull
    rw [List.take_append_of_le_length hVLength] at hh
    simpa only [u9SevenPhaseTwentyNinePrefix,List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh.symm
  let T := V.drop 9
  have hWord : V=u9SevenPhaseTwentyNinePrefix s++T :=
    (List.take_append_drop 9 V).symm.trans
      (congrArg (fun A : List Nat => A++T) hTake)
  have hTargetDrop : (V++[10]).drop 9=T++[10] := by
    have hh := congrArg (fun A : List Nat => (A++[10]).drop 9) hWord
    simpa only [u9SevenPhaseTwentyNinePrefix,List.append_assoc,List.cons_append,
      List.nil_append,List.drop_succ_cons,List.drop_zero] using hh
  have hTail : paddedScan G 1 1 (6+s+u) 4=T++[10] := by
    have hh := congrArg (fun A : List Nat => A.drop 9) hFull
    simpa only [u9SevenPhaseTwentyNinePrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero,hTargetDrop] using hh
  have hFullBound : bounded (u9SevenPhaseTwentyNinePrefix s++T) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hWord) hV
  have hT : bounded T := fun a ha =>
    hFullBound a (List.mem_append.mpr (Or.inr ha))
  have hLength : T.length=W.length := by
    have hh := congrArg (fun A : List Nat => A.length) hTail
    simp only [padded_scan_length,G,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    omega
  have hState : Terminal16State (T++[10,13]) (7+s) := by
    have hh := padded_terminal16_state G (T++[10]) 1 1 (6+s+u) 4
      (7+s) hG (by decide) (by decide) (by decide)
      (by dsimp only [u]; omega) hTail.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
      List.nil_append] using hh
  have hFrame : AlignedPaddedState W (T++[10]) 0 1 1 (7+s) 4 s :=
    { source_bounded := hW
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := hs
      scan := ⟨1,6+s+u,by decide,by dsimp only [u,G]; omega,hTail⟩ }
  exact ⟨T,hWord,rfl,hTake,hT,hLength,hs,hState,hFrame,hTail⟩

#print axioms phase28_u9_seven_nine_cell_complete_cut
end B581U9SevenPhaseTwentyEightCut
end UniformCapLeftTailDynamics
