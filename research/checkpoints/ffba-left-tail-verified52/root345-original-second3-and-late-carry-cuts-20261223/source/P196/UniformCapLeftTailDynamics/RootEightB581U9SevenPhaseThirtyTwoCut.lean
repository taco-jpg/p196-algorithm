import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import Init.Data.List.Nat.TakeDrop

/-! Exact phase32 continuation of the retained original Q31 six-prefix.
The source reverse0 carry and its aligned-image reverse0 carry remain
independent. The full terminal16 border, canonical cut6, residual state,
bounds, lengths and complete original scan are retained.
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
namespace B581U9SevenPhaseThirtyTwoCut

def u9SevenPhaseThirtyThreePrefix (s : Nat) : List Nat :=
  [12,9,10,18,17,11+s]

theorem phase32_u9_seven_six_cell_complete_cut
    (W V : List Nat) (hW : bounded W) (hV : bounded V)
    (hImage : bounded (aligned ([4,5,9,9,4,6]++W) 0 0))
    (hMap : paddedScan (aligned ([4,5,9,9,4,6]++W) 0 0) 1 0
      (3+exitCarry (aligned ([4,5,9,9,4,6]++W) 0 0).reverse 0)
      8=V++[16]) :
    ∃ T, V=u9SevenPhaseThirtyThreePrefix (exitCarry W.reverse 0)++T ∧
      V.drop 6=T ∧ V.take 6=u9SevenPhaseThirtyThreePrefix (exitCarry W.reverse 0) ∧
      bounded T ∧ T.length=W.length ∧ T≠[] ∧ W≠[] ∧
      exitCarry W.reverse 0≤1 ∧ exitCarry (aligned W 0 0).reverse 0≤1 ∧
      Terminal16State (T++[16,16]) (3+exitCarry W.reverse 0) ∧
      AlignedPaddedState W (T++[16]) 0 0 0
        (3+exitCarry W.reverse 0) 8 (exitCarry W.reverse 0) ∧
      paddedScan (aligned W 0 0) 1 0
        (2+exitCarry W.reverse 0+exitCarry (aligned W 0 0).reverse 0)
        8=T++[16] := by
  let C : List Nat := [4,5,9,9,4,6]
  let s := exitCarry W.reverse 0
  have hs : s≤1 := exit_bound W.reverse 0 (by decide)
    (fun a ha => hW a (List.mem_reverse.mp ha))
  let d := 12+s
  let G := aligned W 0 0
  have hsCases : s=0 ∨ s=1 := by omega
  have hForward : exitCarry C 0=0 := by rfl
  have hFixed : aligned C 0 s=[8,10,18,18,8,d] := by
    dsimp only [d]
    rcases hsCases with s0|s1
    · rw [s0]; rfl
    · rw [s1]; rfl
  have hForm : aligned (C++W) 0 0=[8,10,18,18,8,d]++G := by
    rw [aligned_append,hForward]
    change aligned C 0 s++G=[8,10,18,18,8,d]++G
    rw [hFixed]
  have hG : bounded G := fun a ha => hImage a
    (by rw [hForm]; exact List.mem_append.mpr (Or.inr ha))
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hdq : (d+u)/10=1 := by dsimp only [d]; omega
  have hdm : (d+u)%10=2+s+u := by dsimp only [d]; omega
  have hdfq : d/10=1 := by dsimp only [d]; omega
  have hdfm : d%10=2+s := by dsimp only [d]; omega
  have hLast : (2+s)+9=11+s := by omega
  have hFixedScan : paddedScan (aligned (C++W) 0 0) 1 0
      (3+exitCarry (aligned (C++W) 0 0).reverse 0) 8=
      u9SevenPhaseThirtyThreePrefix s++paddedScan G 1 0 (2+s+u) 8 := by
    rw [hForm]
    simp only [u9SevenPhaseThirtyThreePrefix,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      hdq,hdm,hdfq,hdfm,hLast,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add,u]
  have hFull : u9SevenPhaseThirtyThreePrefix s++
      paddedScan G 1 0 (2+s+u) 8=V++[16] := hFixedScan.symm.trans hMap
  have hVLength : 6≤V.length := by
    have hh := congrArg List.length hFull
    simp only [u9SevenPhaseThirtyThreePrefix,List.length_append,List.length_cons,
      List.length_nil,padded_scan_length,Nat.reduceAdd] at hh
    omega
  have hTake : V.take 6=u9SevenPhaseThirtyThreePrefix s := by
    have hh := congrArg (fun A : List Nat => A.take 6) hFull
    rw [List.take_append_of_le_length hVLength] at hh
    simpa only [u9SevenPhaseThirtyThreePrefix,List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh.symm
  let T := V.drop 6
  have hWord : V=u9SevenPhaseThirtyThreePrefix s++T :=
    (List.take_append_drop 6 V).symm.trans
      (congrArg (fun A : List Nat => A++T) hTake)
  have hTargetDrop : (V++[16]).drop 6=T++[16] := by
    have hh := congrArg (fun A : List Nat => (A++[16]).drop 6) hWord
    simpa only [u9SevenPhaseThirtyThreePrefix,List.append_assoc,List.cons_append,
      List.nil_append,List.drop_succ_cons,List.drop_zero] using hh
  have hTail : paddedScan G 1 0 (2+s+u) 8=T++[16] := by
    have hh := congrArg (fun A : List Nat => A.drop 6) hFull
    simpa only [u9SevenPhaseThirtyThreePrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero,hTargetDrop] using hh
  have hFullBound : bounded (u9SevenPhaseThirtyThreePrefix s++T) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hWord) hV
  have hT : bounded T := fun a ha =>
    hFullBound a (List.mem_append.mpr (Or.inr ha))
  have hLength : T.length=W.length := by
    have hh := congrArg List.length hTail
    simp only [padded_scan_length,G,aligned_length,List.length_append,
      List.length_cons,List.length_nil,Nat.reduceAdd] at hh
    omega
  have hState : Terminal16State (T++[16,16]) (3+s) := by
    have hh := padded_terminal16_state G (T++[16]) 1 0 (2+s+u) 8
      (3+s) hG (by decide) (by decide) (by decide)
      (by dsimp only [u]; omega) hTail.symm
    simpa only [Nat.reduceAdd,List.append_assoc,List.cons_append,
      List.nil_append] using hh
  have hTne : T≠[] := by
    intro hn
    have hh := (terminal16_head_bounds (T++[16,16]) (3+s) hState).2
    simp only [hn,List.nil_append,List.cons_append,List.headD_cons] at hh
    omega
  have hWne : W≠[] := by
    intro hn
    have hTL : T.length=0 := by
      simpa only [hn,List.length_nil] using hLength
    exact hTne (List.length_eq_zero.mp hTL)
  have hFrame : AlignedPaddedState W (T++[16]) 0 0 0 (3+s) 8 s :=
    { source_bounded := hW
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := hs
      scan := ⟨1,2+s+u,by decide,by dsimp only [u,G]; omega,hTail⟩ }
  exact ⟨T,hWord,rfl,hTake,hT,hLength,hTne,hWne,hs,hu,hState,hFrame,hTail⟩

#print axioms phase32_u9_seven_six_cell_complete_cut
end B581U9SevenPhaseThirtyTwoCut
end UniformCapLeftTailDynamics
