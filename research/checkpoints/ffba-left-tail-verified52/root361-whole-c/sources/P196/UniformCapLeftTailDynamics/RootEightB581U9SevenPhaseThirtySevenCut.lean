import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import Init.Data.List.Nat.TakeDrop

/-! Exact phase37 word transport into the original phase38 source.
The last fixed source cell keeps separate forward and reflected quotients,
including b=9 with reflected inlet1. No phase38 entry theorem is inferred.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581U9SevenPhaseThirtySevenCut

def u9SevenPhaseThirtyEightFivePrefix (c g : Nat) : List Nat :=
  [12,12,16,16+c,g]

theorem phase37_u9_seven_six_cell_complete_cut
    (Z M : List Nat) (b : Nat) (hbLo : 6≤b) (hbHi : b≤13)
    (hZ : bounded Z)
    (hMap : aligned ([8,6,6,8,8,b]++Z) 1 0++
      [8+exitCarry ([8,6,6,8,8,b]++Z) 1]=17::M) :
    let zeta := exitCarry Z.reverse 0
    let k := b/10
    let c := (b+zeta)/10
    let g := b%10+(b+zeta)%10
    zeta≤1 ∧ k≤1 ∧ c≤1 ∧ g≤18 ∧ exitCarry Z k≤1 ∧
      M=u9SevenPhaseThirtyEightFivePrefix c g++
        (aligned Z k 0++[8+exitCarry Z k]) ∧
      M.drop 5=aligned Z k 0++[8+exitCarry Z k] ∧
      M.take 5=u9SevenPhaseThirtyEightFivePrefix c g ∧
      M.length=Z.length+6 ∧
      exitCarry ([8,6,6,8,8,b]++Z) 1=exitCarry Z k := by
  let C : List Nat := [8,6,6,8,8,b]
  let zeta := exitCarry Z.reverse 0
  let k := b/10
  let c := (b+zeta)/10
  let g := b%10+(b+zeta)%10
  have hZeta : zeta≤1 := exit_bound Z.reverse 0 (by decide)
    (fun a ha => hZ a (List.mem_reverse.mp ha))
  have hk : k≤1 := by dsimp only [k]; omega
  have hc : c≤1 := by dsimp only [c]; omega
  have hg : g≤18 := by dsimp only [g]; omega
  have hExitBit : exitCarry Z k≤1 := exit_bound Z k hk hZ
  have hForward : exitCarry C 1=k := by rfl
  have hEightQ : (8+c)/10=0 := by omega
  have hEightM : (8+c)%10=8+c := by omega
  have hPair : 8+(8+c)=16+c := by omega
  have hFixed : aligned C 1 zeta=[17,12,12,16,16+c,g] := by
    simp only [C,aligned_cons,List.reverse_cons,List.reverse_nil,
      List.cons_append,List.nil_append,exit_append,exitCarry,
      hEightQ,hEightM,hPair,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add,c,g] <;> rfl
  have hForm : aligned (C++Z) 1 0=
      [17,12,12,16,16+c,g]++aligned Z k 0 := by
    rw [aligned_append,hForward]
    change aligned C 1 zeta++aligned Z k 0=
      [17,12,12,16,16+c,g]++aligned Z k 0
    rw [hFixed]
  have hExit : exitCarry (C++Z) 1=exitCarry Z k := by
    rw [exit_append,hForward]
  have hFull : 17::(u9SevenPhaseThirtyEightFivePrefix c g++
      (aligned Z k 0++[8+exitCarry Z k]))=17::M := by
    simpa only [hForm,hExit,u9SevenPhaseThirtyEightFivePrefix,
      List.append_assoc,List.cons_append,List.nil_append] using hMap
  have hWord : M=u9SevenPhaseThirtyEightFivePrefix c g++
      (aligned Z k 0++[8+exitCarry Z k]) := (List.cons.inj hFull).2.symm
  have hDrop : M.drop 5=aligned Z k 0++[8+exitCarry Z k] := by
    have hh := congrArg (fun A : List Nat => A.drop 5) hWord
    simpa only [u9SevenPhaseThirtyEightFivePrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero] using hh
  have hTake : M.take 5=u9SevenPhaseThirtyEightFivePrefix c g := by
    have hh := congrArg (fun A : List Nat => A.take 5) hWord
    simpa only [u9SevenPhaseThirtyEightFivePrefix,List.cons_append,List.nil_append,
      List.take_succ_cons,List.take_zero] using hh
  have hLength : M.length=Z.length+6 := by
    have hh := congrArg List.length hWord
    simp only [u9SevenPhaseThirtyEightFivePrefix,List.length_append,
      List.length_cons,List.length_nil,aligned_length,Nat.reduceAdd] at hh
    omega
  exact ⟨hZeta,hk,hc,hg,hExitBit,hWord,hDrop,hTake,hLength,hExit⟩

#print axioms phase37_u9_seven_six_cell_complete_cut
end B581U9SevenPhaseThirtySevenCut
end UniformCapLeftTailDynamics
