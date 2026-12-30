import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoTwelveTwelveTenSix

/-! The remaining phase2 zero arm meets the SAME phase4 residual head4.
Both source alternatives keep their exact inlet, pad, exits and literal borders.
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
namespace B581PhaseTwoZeroArmFourCut

def PhaseTwoZeroArmFourCases (A H : List Nat) : Prop :=
  (∃ E, A=2::E ∧ exitCarry E 0=0 ∧
    Terminal16State (E++[10]) 2 ∧
    AlignedPaddedState E (H++[16]) 0 0 0 4 8 0 ∧
    paddedScan (aligned E 0 0) 0 0
      (4+exitCarry (aligned E 0 0).reverse 0) 8=H++[16]) ∨
  (∃ E, A=6::E ∧ exitCarry E 0=0 ∧
    Terminal16State (E++[10]) 6 ∧
    AlignedPaddedState E (H++[16]) 0 0 0 4 8 1 ∧
    paddedScan (aligned E 0 0) 1 0
      (3+exitCarry (aligned E 0 0).reverse 0) 8=H++[16])

theorem phase2_zero_arm_target_four_complete_cut
    (A H : List Nat)
    (hForward : exitCarry A 0=0)
    (hState : Terminal16State (A++[10]) 0)
    (hMap : AlignedPaddedState A (4::(H++[16])) 0 0 0 0 8 0)
    (hExact : paddedScan (aligned A 0 0) 0 0
      (exitCarry (aligned A 0 0).reverse 0) 8=4::(H++[16])) :
    PhaseTwoZeroArmFourCases A H := by
  obtain ⟨a,E,s,k,hWord,ha,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step A (H++[16]) 0 0 0 0 8 0 4
      hMap (by simp) (by decide) (by decide)
  have hCases : (a=2 ∧ s=0) ∨ (a=6 ∧ s=1) := by omega
  let u := exitCarry (aligned E 0 0).reverse 0
  have hu : u≤1 := exit_bound (aligned E 0 0).reverse 0 (by decide)
    (fun x hx => hTail.image_bounded x (List.mem_reverse.mp hx))
  unfold PhaseTwoZeroArmFourCases
  rcases hCases with ⟨hTwo,hZero⟩ | ⟨hSix,hOne⟩
  · have hEMap : AlignedPaddedState E (H++[16]) 0 0 0 4 8 0 := by
      simpa only [hZero] using hTail
    have hEForward : exitCarry E 0=0 := by
      simpa only [hWord,hTwo,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
        using hForward
    have hEState : Terminal16State (E++[10]) 2 :=
      terminal16_normal_step (E++[10]) 0 2
        (by simpa only [hWord,hTwo,List.cons_append] using hState)
        (by decide) (by decide)
    have hForm : aligned A 0 0=4::aligned E 0 0 := by
      simp only [hWord,hTwo,aligned_cons,hEMap.source_reverse,
        Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hImageReverse : exitCarry (aligned A 0 0).reverse 0=0 := by
      calc
        exitCarry (aligned A 0 0).reverse 0=(4+u)/10 := by
          simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
        _=0 := by omega
    have hCut : 4::paddedScan (aligned E 0 0) 0 0
        ((4+u)%10) 8=4::(H++[16]) := by
      have hh := hExact
      rw [hImageReverse,hForm,padded_scan_cons] at hh
      simpa only [Nat.add_zero,Nat.reduceMod,Nat.reduceDiv] using hh
    have hPad : (4+u)%10=4+u := by omega
    have hEExact : paddedScan (aligned E 0 0) 0 0
        (4+exitCarry (aligned E 0 0).reverse 0) 8=H++[16] := by
      simpa only [hPad] using (List.cons.inj hCut).2
    exact Or.inl ⟨E,by simpa only [hTwo] using hWord,
      hEForward,hEState,hEMap,hEExact⟩
  · have hEMap : AlignedPaddedState E (H++[16]) 0 0 0 4 8 1 := by
      simpa only [hOne] using hTail
    have hEForward : exitCarry E 0=0 := by
      simpa only [hWord,hSix,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
        using hForward
    have hEState : Terminal16State (E++[10]) 6 :=
      terminal16_normal_step (E++[10]) 0 6
        (by simpa only [hWord,hSix,List.cons_append] using hState)
        (by decide) (by decide)
    have hForm : aligned A 0 0=13::aligned E 0 0 := by
      simp only [hWord,hSix,aligned_cons,hEMap.source_reverse,
        Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv]
    have hImageReverse : exitCarry (aligned A 0 0).reverse 0=1 := by
      calc
        exitCarry (aligned A 0 0).reverse 0=(13+u)/10 := by
          simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
        _=1 := by omega
    have hCut : 4::paddedScan (aligned E 0 0) 1 0
        ((13+u)%10) 8=4::(H++[16]) := by
      have hh := hExact
      rw [hImageReverse,hForm,padded_scan_cons] at hh
      simpa only [Nat.add_zero,Nat.reduceAdd,Nat.reduceMod,Nat.reduceDiv] using hh
    have hPad : (13+u)%10=3+u := by omega
    have hEExact : paddedScan (aligned E 0 0) 1 0
        (3+exitCarry (aligned E 0 0).reverse 0) 8=H++[16] := by
      simpa only [hPad] using (List.cons.inj hCut).2
    exact Or.inr ⟨E,by simpa only [hSix] using hWord,
      hEForward,hEState,hEMap,hEExact⟩

#print axioms phase2_zero_arm_target_four_complete_cut
end B581PhaseTwoZeroArmFourCut
end UniformCapLeftTailDynamics
