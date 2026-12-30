import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates
import Init.Data.List.Nat.TakeDrop

/-! SAME-source phase16/18 refinement for the original B581 prefix.
The two residual ports are canonical expressions on B.drop9 and E.drop9.
Complete maps and inclusive nine-cell cuts remain explicit.
This is a necessary refinement, not a complete B581 exclusion.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseSixteenEighteenB581ForwardSources

def b581Prefix : List Nat := [10,7,3,9,10,8,13,12,14]
def b581DImage : List Nat := [1,15,7,9,0,18,7,6,9]
def b581EPrefix (z : Nat) : List Nat := [4,7,13,16,9,9,16,13,15+z]
def b581EImage (z e : Nat) : List Nat := [9,15,7,14,0,0,14,8,11+2*z+e]
def b581SPrefix (z e : Nat) : List Nat := [13,5,13,12,5,0,5,13,10+2*z+e]

theorem terminal16_b581_residual_reverse_zero
    (W : List Nat) (hW : bounded W)
    (hState : Terminal16State (b581Prefix++W) 4) :
    exitCarry W.reverse 1=0 := by
  have h0 : Terminal16State (10::7::3::9::10::8::13::12::14::W) 4 := by
    simpa only [b581Prefix,List.cons_append,List.nil_append] using hState
  have h1 : Terminal16State (7::3::9::10::8::13::12::14::W) 6 :=
    terminal16_normal_step _ 4 10 h0 (by decide) (by decide)
  have h2 : Terminal16State (3::9::10::8::13::12::14::W) 1 :=
    terminal16_normal_step _ 6 7 h1 (by decide) (by decide)
  have h3 : Terminal16State (9::10::8::13::12::14::W) 2 :=
    terminal16_normal_step _ 1 3 h2 (by decide) (by decide)
  have h4 : Terminal16State (10::8::13::12::14::W) 7 :=
    terminal16_normal_step _ 2 9 h3 (by decide) (by decide)
  have h5 : Terminal16State (8::13::12::14::W) 3 :=
    terminal16_normal_step _ 7 10 h4 (by decide) (by decide)
  have h6 : Terminal16State (13::12::14::W) 5 :=
    terminal16_normal_step _ 3 8 h5 (by decide) (by decide)
  have h7 : Terminal16State (12::14::W) 8 :=
    terminal16_normal_step _ 5 13 h6 (by decide) (by decide)
  have h8 : Terminal16State (14::W) 4 :=
    terminal16_normal_step _ 8 12 h7 (by decide) (by decide)
  have hBound : exitCarry W.reverse 1<=1 :=
    exit_bound W.reverse 1 (by decide)
      (fun x hx => hW x (List.mem_reverse.mp hx))
  by_cases hZero : exitCarry W.reverse 1=0
  · exact hZero
  · have hOne : exitCarry W.reverse 1=1 := by omega
    exact False.elim (terminal16_excess_reverse_impossible W 4 h8 hW hOne)

private theorem b581_fixed_B_alignment :
    N152CarrySeparation.NeutralRunInverse.aligned b581Prefix 1 0=b581DImage := by
  rfl

private theorem b581_fixed_phase16_prefix
    (H : List Nat) (hH : exitCarry H.reverse 1<=1) :
    (paddedScan (b581DImage++H) 0 1
      (3+exitCarry (b581DImage++H).reverse 1) 4).take 9=
      b581EPrefix (exitCarry H.reverse 1) := by
  have hBits : exitCarry H.reverse 1=0 ∨ exitCarry H.reverse 1=1 := by omega
  rcases hBits with hs | hs <;>
    simp only [b581DImage,b581EPrefix,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,
      List.take_succ_cons,List.take_zero]

theorem b581_phase16_prefix
    (R : List Nat) (hR : bounded R)
    (hRr : exitCarry R.reverse 1=0)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (b581Prefix++R) 1 1)) :
    let H := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
    exitCarry H.reverse 1<=1 ∧
      (paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned (b581Prefix++R) 1 1) 0 1
        (3+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned (b581Prefix++R) 1 1).reverse 1) 4).take 9=
        b581EPrefix (exitCarry H.reverse 1) := by
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
  have hForward : exitCarry b581Prefix 1=1 := by rfl
  have hSplit :
      N152CarrySeparation.NeutralRunInverse.aligned (b581Prefix++R) 1 1=
        b581DImage++H := by
    rw [aligned_append,hRr,hForward,b581_fixed_B_alignment]
  have hBoundH : bounded H := by
    intro x hx
    apply hImage x
    rw [hSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hReverseH : exitCarry H.reverse 1<=1 :=
    exit_bound H.reverse 1 (by decide)
      (fun x hx => hBoundH x (List.mem_reverse.mp hx))
  dsimp only
  refine ⟨hReverseH,?_⟩
  rw [hSplit]
  exact b581_fixed_phase16_prefix H hReverseH

private theorem b581_fixed_E_alignment
    (z e : Nat) (hz : z<=1) (he : e<=1) :
    N152CarrySeparation.NeutralRunInverse.aligned (b581EPrefix z) 1 e=
      b581EImage z e := by
  have hzBits : z=0 ∨ z=1 := by omega
  have heBits : e=0 ∨ e=1 := by omega
  rcases hzBits with rfl | rfl <;> rcases heBits with rfl | rfl <;> rfl

private theorem b581_fixed_phase18_prefix
    (H : List Nat) (z e : Nat) (hz : z<=1) (he : e<=1)
    (hH : exitCarry H.reverse 0<=1) :
    (paddedScan (b581EImage z e++H) 0 0
      (3+exitCarry (b581EImage z e++H).reverse 0) 2).take 9=b581SPrefix z e := by
  have hzBits : z=0 ∨ z=1 := by omega
  have heBits : e=0 ∨ e=1 := by omega
  have hBits : exitCarry H.reverse 0=0 ∨ exitCarry H.reverse 0=1 := by omega
  rcases hzBits with rfl | rfl <;> rcases heBits with rfl | rfl <;>
    rcases hBits with hs | hs <;>
    simp only [b581EImage,b581SPrefix,List.cons_append,List.nil_append,
      padded_scan_cons,List.reverse_cons,List.reverse_append,List.reverse_nil,
      List.singleton_append,exit_append,exitCarry,hs,
      Nat.reduceAdd,Nat.reduceMul,Nat.reduceDiv,Nat.reduceMod,
      List.take_succ_cons,List.take_zero]

theorem b581_phase18_prefix
    (R : List Nat) (z : Nat) (hz : z<=1) (hR : bounded R)
    (hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (b581EPrefix z++R) 1 1)) :
    (paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (b581EPrefix z++R) 1 1) 0 0
      (3+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (b581EPrefix z++R) 1 1).reverse 0) 2).take 9=
      b581SPrefix z (exitCarry R.reverse 1) := by
  let H := N152CarrySeparation.NeutralRunInverse.aligned R 1 1
  have hForward : exitCarry (b581EPrefix z) 1=1 := by
    have hBits : z=0 ∨ z=1 := by omega
    rcases hBits with rfl | rfl <;> rfl
  have he : exitCarry R.reverse 1<=1 :=
    exit_bound R.reverse 1 (by decide)
      (fun x hx => hR x (List.mem_reverse.mp hx))
  have hSplit :
      N152CarrySeparation.NeutralRunInverse.aligned (b581EPrefix z++R) 1 1=
        b581EImage z (exitCarry R.reverse 1)++H := by
    rw [aligned_append,hForward,b581_fixed_E_alignment z _ hz he]
  have hBoundH : bounded H := by
    intro x hx
    apply hImage x
    rw [hSplit]
    exact List.mem_append.mpr (Or.inr hx)
  have hReverseH : exitCarry H.reverse 0<=1 :=
    exit_bound H.reverse 0 (by decide)
      (fun x hx => hBoundH x (List.mem_reverse.mp hx))
  rw [hSplit]
  exact b581_fixed_phase18_prefix H z (exitCarry R.reverse 1) hz he hReverseH

theorem terminal16_b581_E_one_residual_zero
    (V : List Nat) (hV : bounded V)
    (hState : Terminal16State ((b581EPrefix 1++V)++[13]) 3) :
    exitCarry V.reverse 1=0 := by
  have h0 : Terminal16State (4::7::13::16::9::9::16::13::16::(V++[13])) 3 := by
    simpa only [b581EPrefix,List.append_assoc,List.cons_append,List.nil_append,
      Nat.reduceAdd] using hState
  have h1 : Terminal16State (7::13::16::9::9::16::13::16::(V++[13])) 1 :=
    terminal16_normal_step _ 3 4 h0 (by decide) (by decide)
  have h2 : Terminal16State (13::16::9::9::16::13::16::(V++[13])) 6 :=
    terminal16_normal_step _ 1 7 h1 (by decide) (by decide)
  have h3 : Terminal16State (16::9::9::16::13::16::(V++[13])) 7 :=
    terminal16_normal_step _ 6 13 h2 (by decide) (by decide)
  have h4 : Terminal16State (9::9::16::13::16::(V++[13])) 9 :=
    terminal16_normal_step _ 7 16 h3 (by decide) (by decide)
  have h5 : Terminal16State (9::16::13::16::(V++[13])) 0 :=
    terminal16_normal_step _ 9 9 h4 (by decide) (by decide)
  have h6 : Terminal16State (16::13::16::(V++[13])) 9 :=
    terminal16_normal_step _ 0 9 h5 (by decide) (by decide)
  have h7 : Terminal16State (13::16::(V++[13])) 7 :=
    terminal16_normal_step _ 9 16 h6 (by decide) (by decide)
  have h8 : Terminal16State (16::(V++[13])) 6 :=
    terminal16_normal_step _ 7 13 h7 (by decide) (by decide)
  have hBound : exitCarry V.reverse 1<=1 :=
    exit_bound V.reverse 1 (by decide)
      (fun x hx => hV x (List.mem_reverse.mp hx))
  have hTailBound : bounded (V++[13]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hV x hx
    · have heq : x=13 := by
        simpa only [List.mem_cons,List.not_mem_nil,or_false] using hx
      rw [heq]
      decide
  by_cases hZero : exitCarry V.reverse 1=0
  · exact hZero
  · have hOne : exitCarry V.reverse 1=1 := by omega
    have hTailOne : exitCarry (V++[13]).reverse 1=1 := by
      simpa only [List.reverse_append,List.reverse_cons,List.reverse_nil,
        List.nil_append,List.cons_append,exit_append,exitCarry,
        Nat.reduceAdd,Nat.reduceDiv] using hOne
    exact False.elim
      (terminal16_excess_reverse_impossible (V++[13]) 6 h8 hTailBound hTailOne)

structure B581PhaseSixteenEighteenData (B E S : List Nat) : Prop where
  phase16_map :
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=E
  phase18_map :
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
      S++[4]
  source_residual_reverse : exitCarry (B.drop 9).reverse 1=0
  image_residual_reverse_bit :
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1<=1
  phase17_prefix :
    E.take 9=b581EPrefix
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1)
  phase17_residual_reverse_bit : exitCarry (E.drop 9).reverse 1<=1
  phase19_prefix :
    S.take 9=b581SPrefix
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1)
      (exitCarry (E.drop 9).reverse 1)
  image_one_forces_phase17_residual_zero :
    exitCarry (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1=1 →
      exitCarry (E.drop 9).reverse 1=0
  phase17_terminal : Terminal16State (E++[13]) 3

theorem b581_complete_phase16_phase18_sources
    (B E S : List Nat)
    (hB : bounded B) (hE : bounded E)
    (hD : bounded (N152CarrySeparation.NeutralRunInverse.aligned B 1 1))
    (hGE : bounded (N152CarrySeparation.NeutralRunInverse.aligned E 1 1))
    (hState : Terminal16State B 4)
    (hB9 : B.take 9=b581Prefix)
    (h16 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) 0 1
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1) 4=E)
    (h18 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned E 1 1) 0 0
      (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned E 1 1).reverse 0) 2=
      S++[4]) :
    B581PhaseSixteenEighteenData B E S := by
  have hSplitB : B=b581Prefix++B.drop 9 := by
    rw [←hB9,List.take_append_drop]
  have hTailB : bounded (B.drop 9) := by
    intro x hx
    apply hB x
    rw [hSplitB]
    exact List.mem_append.mpr (Or.inr hx)
  have hBState : Terminal16State (b581Prefix++B.drop 9) 4 := by
    rw [←hSplitB]
    exact hState
  have hBr := terminal16_b581_residual_reverse_zero (B.drop 9) hTailB hBState
  have hDsplit : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (b581Prefix++B.drop 9) 1 1) := by
    rw [←hSplitB]
    exact hD
  obtain ⟨hz,hE9⟩ := b581_phase16_prefix (B.drop 9) hTailB hBr hDsplit
  rw [←hSplitB,h16] at hE9
  let z := exitCarry
    (N152CarrySeparation.NeutralRunInverse.aligned (B.drop 9) 1 1).reverse 1
  have hSplitE : E=b581EPrefix z++E.drop 9 := by
    rw [←hE9,List.take_append_drop]
  have hTailE : bounded (E.drop 9) := by
    intro x hx
    apply hE x
    rw [hSplitE]
    exact List.mem_append.mpr (Or.inr hx)
  have he : exitCarry (E.drop 9).reverse 1<=1 :=
    exit_bound (E.drop 9).reverse 1 (by decide)
      (fun x hx => hTailE x (List.mem_reverse.mp hx))
  have hGEframe : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (b581EPrefix z++E.drop 9) 1 1) := by
    rw [←hSplitE]
    exact hGE
  have hESize : 9<=E.length := by
    have hTake : (E.take 9).length=9 := by rw [hE9]; rfl
    rw [←hTake]
    exact List.length_take_le' 9 E
  have h18Size := congrArg List.length h18
  rw [padded_scan_length,PhaseFourteenThirtySmallOnePrefixInverse.aligned_length] at h18Size
  simp only [List.length_append,List.length_cons,List.length_nil] at h18Size
  have hSSize : 9<=S.length := by omega
  have hS9 := b581_phase18_prefix (E.drop 9) z hz hTailE hGEframe
  rw [←hSplitE,h18,List.take_append_of_le_length hSSize] at hS9
  have hEState : Terminal16State (E++[13]) 3 := by
    have hs := padded_terminal16_state
      (N152CarrySeparation.NeutralRunInverse.aligned B 1 1) E
      0 1 (3+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned B 1 1).reverse 1)
      4 3 hD (by decide) (by decide) (by decide)
      (by simp only [Nat.add_zero]) h16.symm
    simpa only [Nat.reduceAdd] using hs
  have hJoint : z=1 → exitCarry (E.drop 9).reverse 1=0 := by
    intro hOne
    have hSplitOne : E=b581EPrefix 1++E.drop 9 := by
      simpa only [hOne] using hSplitE
    have hStateOne : Terminal16State ((b581EPrefix 1++E.drop 9)++[13]) 3 := by
      rw [←hSplitOne]
      exact hEState
    exact terminal16_b581_E_one_residual_zero (E.drop 9) hTailE hStateOne
  exact
    { phase16_map := h16
      phase18_map := h18
      source_residual_reverse := hBr
      image_residual_reverse_bit := hz
      phase17_prefix := hE9
      phase17_residual_reverse_bit := he
      phase19_prefix := hS9
      image_one_forces_phase17_residual_zero := hJoint
      phase17_terminal := hEState }

#print axioms terminal16_b581_residual_reverse_zero
#print axioms b581_fixed_B_alignment
#print axioms b581_fixed_phase16_prefix
#print axioms b581_phase16_prefix
#print axioms b581_fixed_E_alignment
#print axioms b581_fixed_phase18_prefix
#print axioms b581_phase18_prefix
#print axioms terminal16_b581_E_one_residual_zero
#print axioms b581_complete_phase16_phase18_sources
end PhaseSixteenEighteenB581ForwardSources
end UniformCapLeftTailDynamics
