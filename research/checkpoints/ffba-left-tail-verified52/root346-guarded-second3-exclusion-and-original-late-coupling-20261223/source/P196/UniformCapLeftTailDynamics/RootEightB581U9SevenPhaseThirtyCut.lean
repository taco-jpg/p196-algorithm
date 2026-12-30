import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import Init.Data.List.Nat.TakeDrop

/-! Exact phase30 continuation of the original D7 phase29 prefix.
The consumed initial image0 leaves pad1. The complete residual keeps
its terminal output, so its length is source length plus one.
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
namespace B581U9SevenPhaseThirtyCut

def u9SevenPhaseTwentyNineSevenPrefix : List Nat :=
  [10,6,5,4,5,6,6]

def u9SevenPhaseThirtyOneSixPrefix : List Nat :=
  [4,5,9,9,4,6]

theorem phase30_u9_seven_six_cell_complete_cut
    (R V : List Nat) (hR : bounded R) (hV : bounded V)
    (hReverse : exitCarry R.reverse 1=0)
    (hImage : bounded (aligned (u9SevenPhaseTwentyNineSevenPrefix++R) 0 1))
    (hMap : paddedScan (aligned (u9SevenPhaseTwentyNineSevenPrefix++R) 0 1)
      1 0 (5+exitCarry (aligned (u9SevenPhaseTwentyNineSevenPrefix++R) 0 1).reverse 0)
      2=6::V) :
    ∃ S, V=u9SevenPhaseThirtyOneSixPrefix++S ∧
      V.drop 6=S ∧ V.take 6=u9SevenPhaseThirtyOneSixPrefix ∧
      bounded S ∧ S.length=R.length+1 ∧
      Terminal16State (S++[10]) 3 ∧
      AlignedPaddedState R S 0 1 0 3 2 0 ∧
      paddedScan (aligned R 0 1) 1 0
        (2+exitCarry (aligned R 0 1).reverse 0) 2=S := by
  let G := aligned R 0 1
  have hForward : exitCarry u9SevenPhaseTwentyNineSevenPrefix 0=0 := by rfl
  have hFixed : aligned u9SevenPhaseTwentyNineSevenPrefix 0 0=
      [0,13,10,8,10,12,12] := by rfl
  have hForm : aligned (u9SevenPhaseTwentyNineSevenPrefix++R) 0 1=
      [0,13,10,8,10,12,12]++G := by
    rw [aligned_append,hForward,hReverse,hFixed]
  have hG : bounded G := fun a ha => hImage a
    (by rw [hForm]; exact List.mem_append.mpr (Or.inr ha))
  let u := exitCarry G.reverse 0
  have hu : u≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have h12q : (12+u)/10=1 := by omega
  have h12m : (12+u)%10=2+u := by omega
  have hFixedScan :
      paddedScan (aligned (u9SevenPhaseTwentyNineSevenPrefix++R) 0 1)
        1 0 (5+exitCarry (aligned (u9SevenPhaseTwentyNineSevenPrefix++R) 0 1).reverse 0)
        2=[6,4,5,9,9,4,6]++paddedScan G 1 0 (2+u) 2 := by
    rw [hForm]
    simp only [List.cons_append,List.nil_append,padded_scan_cons,
      List.reverse_cons,exit_append,exitCarry,h12q,h12m,
      Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,Nat.add_zero,Nat.zero_add,u]
  have hFull : 6::(u9SevenPhaseThirtyOneSixPrefix++
      paddedScan G 1 0 (2+u) 2)=6::V := by
    change [6,4,5,9,9,4,6]++paddedScan G 1 0 (2+u) 2=6::V
    exact hFixedScan.symm.trans hMap
  have hWordFull : V=u9SevenPhaseThirtyOneSixPrefix++
      paddedScan G 1 0 (2+u) 2 := by
    have hh := congrArg (fun A : List Nat => A.tail) hFull
    simpa only [List.tail_cons] using hh.symm
  let S := V.drop 6
  have hDrop : V.drop 6=paddedScan G 1 0 (2+u) 2 := by
    have hh := congrArg (fun A : List Nat => A.drop 6) hWordFull
    simpa only [u9SevenPhaseThirtyOneSixPrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero] using hh
  have hExact : paddedScan G 1 0 (2+u) 2=S := hDrop.symm
  have hWord : V=u9SevenPhaseThirtyOneSixPrefix++S :=
    hWordFull.trans (congrArg (fun A : List Nat =>
      u9SevenPhaseThirtyOneSixPrefix++A) hExact)
  have hTake : V.take 6=u9SevenPhaseThirtyOneSixPrefix := by
    have hh := congrArg (fun A : List Nat => A.take 6) hWord
    simpa only [u9SevenPhaseThirtyOneSixPrefix,List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh
  have hFullBound : bounded (u9SevenPhaseThirtyOneSixPrefix++S) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hWord) hV
  have hS : bounded S := fun a ha =>
    hFullBound a (List.mem_append.mpr (Or.inr ha))
  have hLength : S.length=R.length+1 := by
    have hh := congrArg (fun A : List Nat => A.length) hExact
    simpa only [padded_scan_length,G,aligned_length] using hh.symm
  have hState : Terminal16State (S++[10]) 3 := by
    have hh := padded_terminal16_state G S 1 0 (2+u) 2 3
      hG (by decide) (by decide) (by decide)
      (by dsimp only [u]; omega) hExact.symm
    simpa only [Nat.reduceAdd] using hh
  have hFrame : AlignedPaddedState R S 0 1 0 3 2 0 :=
    { source_bounded := hR
      image_bounded := hG
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,2+u,by decide,by dsimp only [u,G]; omega,hExact⟩ }
  exact ⟨S,hWord,rfl,hTake,hS,hLength,hState,hFrame,hExact⟩

#print axioms phase30_u9_seven_six_cell_complete_cut
end B581U9SevenPhaseThirtyCut
end UniformCapLeftTailDynamics
