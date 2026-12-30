import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Exact phase22 continuation of the shared U9 eleven-cell phase21 prefix.
The source residual R and its own reverse1 carry remain canonical.
The complete target after the consumed head10 is retained.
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
namespace B581U9PhaseTwentyTwoResidualCut

def u9PhaseTwentyOnePrefix (r : Nat) : List Nat :=
  [7,10,10,12,7,2,2,9,11,10,10+r]

def u9PhaseTwentyThreePrefix (r q : Nat) : List Nat :=
  [7,3,7,11,10,9,14,12,5,3+2*r+q]

theorem phase22_u9_eleven_cell_complete_cut
    (R V : List Nat) (r : Nat) (hr : r≤1)
    (hR : bounded R)
    (hImage : bounded (aligned (u9PhaseTwentyOnePrefix r++R) 0 1))
    (hMap : paddedScan (aligned (u9PhaseTwentyOnePrefix r++R) 0 1) 0 1
      (4+exitCarry (aligned (u9PhaseTwentyOnePrefix r++R) 0 1).reverse 1) 4=10::V) :
    ∃ U, V=u9PhaseTwentyThreePrefix r (exitCarry R.reverse 1)++U ∧
      V.drop 10=U ∧ exitCarry R.reverse 1≤1 ∧
      Terminal16State (U++[13]) (1+2*r+exitCarry R.reverse 1) ∧
      AlignedPaddedState R U 1 1 1
        (1+2*r+exitCarry R.reverse 1) 4 (exitCarry R.reverse 1) ∧
      paddedScan (aligned R 1 1) 0 1
        (1+2*r+exitCarry R.reverse 1+exitCarry (aligned R 1 1).reverse 1) 4=U := by
  let q := exitCarry R.reverse 1
  have hq : q≤1 := exit_bound R.reverse 1 (by decide)
    (fun a ha => hR a (List.mem_reverse.mp ha))
  let d := 1+2*r+q
  have hd : d≤4 := by dsimp only [d]; omega
  let H := aligned R 1 1
  have hrCases : r=0 ∨ r=1 := by omega
  have hqCases : q=0 ∨ q=1 := by omega
  have hForward : exitCarry (u9PhaseTwentyOnePrefix r) 0=1 := by
    rcases hrCases with h0|h1
    · rw [h0]; rfl
    · rw [h1]; rfl
  have hFixed : aligned (u9PhaseTwentyOnePrefix r) 0 q=
      [15,1,2,5,15,4,5,9,3,2,d] := by
    dsimp only [d]
    rcases hrCases with h0|h1 <;> rcases hqCases with q0|q1
    · rw [h0,q0]; rfl
    · rw [h0,q1]; rfl
    · rw [h1,q0]; rfl
    · rw [h1,q1]; rfl
  have hForm : aligned (u9PhaseTwentyOnePrefix r++R) 0 1=
      [15,1,2,5,15,4,5,9,3,2,d]++H := by
    rw [aligned_append,hForward]
    change aligned (u9PhaseTwentyOnePrefix r) 0 q++H=
      [15,1,2,5,15,4,5,9,3,2,d]++H
    rw [hFixed]
  have hH : bounded H := fun a ha => hImage a
    (by rw [hForm]; exact List.mem_append.mpr (Or.inr ha))
  have hHBit : exitCarry H.reverse 1≤1 :=
    exit_bound H.reverse 1 (by decide)
      (fun a ha => hH a (List.mem_reverse.mp ha))
  have hdq : (d+exitCarry H.reverse 1)/10=0 := by omega
  have hdm : (d+exitCarry H.reverse 1)%10=d+exitCarry H.reverse 1 := by omega
  have hd0q : d/10=0 := by omega
  have hd0m : d%10=d := by omega
  have hHead : d+2=3+2*r+q := by dsimp only [d]; omega
  let U := paddedScan H 0 1 (d+exitCarry H.reverse 1) 4
  have hFull : paddedScan (aligned (u9PhaseTwentyOnePrefix r++R) 0 1) 0 1
      (4+exitCarry (aligned (u9PhaseTwentyOnePrefix r++R) 0 1).reverse 1) 4=
      10::(u9PhaseTwentyThreePrefix r q++U) := by
    rw [hForm]
    simp only [u9PhaseTwentyThreePrefix,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
      hdq,hdm,hd0q,hd0m,hHead,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod,
      Nat.add_zero,Nat.zero_add,U]
  have hWord : V=u9PhaseTwentyThreePrefix r q++U :=
    (List.cons.inj (hMap.symm.trans hFull)).2
  have hDrop : V.drop 10=U := by
    rw [hWord]
    simp only [u9PhaseTwentyThreePrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero]
  have hEmbedded := padded_terminal16_state H U 0 1
    (d+exitCarry H.reverse 1) 4 d hH (by decide) (by decide) (by decide)
    (by omega) rfl
  have hState : Terminal16State (U++[13]) d := by
    simpa only [Nat.reduceAdd] using hEmbedded
  have hFrame : AlignedPaddedState R U 1 1 1 d 4 q :=
    { source_bounded := hR
      image_bounded := hH
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := rfl
      source_reverse_bit := hq
      scan := ⟨0,d+exitCarry H.reverse 1,by decide,
        by dsimp only [H]; omega,rfl⟩ }
  exact ⟨U,hWord,hDrop,hq,hState,hFrame,rfl⟩

#print axioms phase22_u9_eleven_cell_complete_cut
end B581U9PhaseTwentyTwoResidualCut
end UniformCapLeftTailDynamics
