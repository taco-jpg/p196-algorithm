import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoZeroArmFourCut

/-! The surviving phase2 source-two arm is cut at either actual phase4 head.
The four source alternatives retain their terminal states, carries and full map.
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
namespace B581PhaseTwoSourceTwoHeadCut

def PhaseTwoSourceTwoHeadCases (E J : List Nat) (y : Nat) : Prop :=
  ∃ a F s k, E=a::F ∧
    ((y=10 ∧ a=3 ∧ s=0 ∧ k=0) ∨
     (y=10 ∧ a=7 ∧ s=1 ∧ k=1) ∨
     (y=12 ∧ a=4 ∧ s=0 ∧ k=0) ∨
     (y=12 ∧ a=8 ∧ s=1 ∧ k=1)) ∧
    exitCarry F 0=0 ∧ Terminal16State (F++[10]) (a-2) ∧
    AlignedPaddedState F (J++[16]) 0 0 0 (y-4) 8 s ∧
    paddedScan (aligned F 0 0) k 0
      (y-4-k+exitCarry (aligned F 0 0).reverse 0) 8=J++[16]

theorem phase2_source_two_ten_twelve_complete_cut
    (E J : List Nat) (y : Nat) (hy : y=10 ∨ y=12)
    (hForward : exitCarry E 0=0)
    (hState : Terminal16State (E++[10]) 2)
    (hMap : AlignedPaddedState E (y::(J++[16])) 0 0 0 4 8 0)
    (hExact : paddedScan (aligned E 0 0) 0 0
      (4+exitCarry (aligned E 0 0).reverse 0) 8=y::(J++[16])) :
    PhaseTwoSourceTwoHeadCases E J y := by
  have hTarget : 4+(y-4)=y := by omega
  have hNormal :
      AlignedPaddedState E ((4+(y-4))::(J++[16])) 0 0 0 4 8 0 := by
    simpa only [hTarget] using hMap
  obtain ⟨a,F,s,k,hWord,ha,hs,hk,hCell,hTail⟩ :=
    aligned_padded_normal_step E (J++[16]) 0 0 0 4 8 0 (y-4)
      hNormal (by simp) (by omega) (by omega)
  have hValues :
      (y=10 ∧ a=3 ∧ s=0 ∧ k=0) ∨
      (y=10 ∧ a=7 ∧ s=1 ∧ k=1) ∨
      (y=12 ∧ a=4 ∧ s=0 ∧ k=0) ∨
      (y=12 ∧ a=8 ∧ s=1 ∧ k=1) := by omega
  have haLower : 2≤a := by omega
  have haUpper : a≤8 := by omega
  have haDiv : a/10=0 := by omega
  have hFForward : exitCarry F 0=0 := by
    simpa only [hWord,exitCarry,Nat.add_zero,haDiv] using hForward
  have hFState : Terminal16State (F++[10]) (a-2) :=
    terminal16_normal_step (F++[10]) 2 a
      (by simpa only [hWord,List.cons_append] using hState)
      haLower (by omega)
  let g := a%10+(a+s)%10
  have hGDef : g=a%10+(a+s)%10 := rfl
  have hForm : aligned E 0 0=g::aligned F 0 0 := by
    simp only [hWord,aligned_cons,hTail.source_reverse,Nat.add_zero,haDiv,g]
  let u := exitCarry (aligned F 0 0).reverse 0
  have hu : u≤1 := exit_bound (aligned F 0 0).reverse 0 (by decide)
    (fun x hx => hTail.image_bounded x (List.mem_reverse.mp hx))
  have hImageReverse : exitCarry (aligned E 0 0).reverse 0=k := by
    calc
      exitCarry (aligned E 0 0).reverse 0=(g+u)/10 := by
        simp only [hForm,List.reverse_cons,exit_append,exitCarry,u]
      _=k := by omega
  have hGForward : g/10=k := by omega
  have hPad : (g+u)%10=y-4-k+u := by omega
  have hCut :
      (g%10+(4+k))::paddedScan (aligned F 0 0) (g/10) 0
        ((g+u)%10) 8=y::(J++[16]) := by
    have hh := hExact
    rw [hImageReverse,hForm,padded_scan_cons] at hh
    simpa only [Nat.add_zero] using hh
  have hFExact : paddedScan (aligned F 0 0) k 0
      (y-4-k+exitCarry (aligned F 0 0).reverse 0) 8=J++[16] := by
    simpa only [hGForward,hPad] using (List.cons.inj hCut).2
  exact ⟨a,F,s,k,hWord,hValues,hFForward,hFState,hTail,hFExact⟩

#print axioms phase2_source_two_ten_twelve_complete_cut
end B581PhaseTwoSourceTwoHeadCut
end UniformCapLeftTailDynamics
