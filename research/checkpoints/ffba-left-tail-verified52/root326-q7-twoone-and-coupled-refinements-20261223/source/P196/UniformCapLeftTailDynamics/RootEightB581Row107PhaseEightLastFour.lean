import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightCarryBridge
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightTenthCell

/-! The remaining four complete phase8 cells after the forced six-cell
source prefix. Both source2/source6 alternatives, and both source10/source15
continuations of the latter, are handled before the final zero-output claim.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open B581Row107PhaseEightCarryBridge B581Row107PhaseEightTenthCell
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseEightLastFour

theorem phase8_two_one_last_four
    (T H : List Nat)
    (hState : Terminal16State (T++[10]) 0)
    (hMap : AlignedPaddedState T (6::5::2::1::(H++[16])) 0 0 0 2 8 0) :
    ∃ Y, H=0::Y := by
  obtain ⟨x7,A,r7,k7,hW7,hx7,hr7,hk7,hC7,hM7⟩ :=
    aligned_padded_normal_step T (5::2::1::(H++[16]))
      0 0 0 2 8 0 4 hMap (by simp) (by decide) (by decide)
  have hSeventh : (x7=2 ∧ r7=0) ∨ (x7=6 ∧ r7=1) := by omega
  rcases hSeventh with ⟨hX7,hR7⟩ | ⟨hX7,hR7⟩
  · have hSA : Terminal16State (A++[10]) 2 :=
      terminal16_normal_step (A++[10]) 0 2
        (by simpa only [hW7,hX7,List.cons_append] using hState)
        (by decide) (by decide)
    have hMA : AlignedPaddedState A (5::2::1::(H++[16])) 0 0 0 4 8 0 := by
      simpa only [hR7] using hM7
    obtain ⟨x8,B,r8,k8,hW8,hx8,hr8,hk8,hC8,hM8⟩ :=
      aligned_padded_normal_step A (2::1::(H++[16]))
        0 0 0 4 8 0 1 hMA (by simp) (by decide) (by decide)
    have hLow8 : 2≤x8+1 := by
      have hh := (terminal16_head_bounds (A++[10]) 2 hSA).1
      simpa only [hW8,List.cons_append,List.headD_cons] using hh
    have hX8 : x8=5 := by omega
    have hR8 : r8=0 := by omega
    have hSB : Terminal16State (B++[10]) 3 :=
      terminal16_normal_step (B++[10]) 2 5
        (by simpa only [hW8,hX8,List.cons_append] using hSA)
        (by decide) (by decide)
    have hMB : AlignedPaddedState B (2::1::(H++[16])) 0 0 0 1 8 0 := by
      simpa only [hR8] using hM8
    obtain ⟨x9,C,r9,k9,hW9,hx9,hr9,hk9,hC9,hM9⟩ :=
      aligned_padded_normal_step B (1::(H++[16]))
        0 0 0 1 8 0 1 hMB (by simp) (by decide) (by decide)
    have hLow9 : 3≤x9+1 := by
      have hh := (terminal16_head_bounds (B++[10]) 3 hSB).1
      simpa only [hW9,List.cons_append,List.headD_cons] using hh
    have hX9 : x9=5 := by omega
    have hR9 : r9=0 := by omega
    have hSC : Terminal16State (C++[10]) 2 :=
      terminal16_normal_step (C++[10]) 3 5
        (by simpa only [hW9,hX9,List.cons_append] using hSB)
        (by decide) (by decide)
    have hMC : AlignedPaddedState C (1::(H++[16])) 0 0 0 1 8 0 := by
      simpa only [hR9] using hM9
    have hCReverse : exitCarry C.reverse 0=0 := hMC.source_reverse
    have hForm : aligned B 0 0=10::aligned C 0 0 := by
      simp only [hW9,hX9,aligned_cons,hCReverse,
        Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hImageBit : exitCarry (aligned C 0 0).reverse 0≤1 :=
      exit_bound _ 0 (by decide)
        (fun z hz => hMC.image_bounded z (List.mem_reverse.mp hz))
    obtain ⟨i,p,hi,hBalance,hScan⟩ := hMB.scan
    have hDiv : (10+i)/10=1 := by omega
    have hMod : (10+exitCarry (aligned C 0 0).reverse 0)%10=
        exitCarry (aligned C 0 0).reverse 0 := by omega
    have hExact : paddedScan (aligned C 0 0) 1 0
        (exitCarry (aligned C 0 0).reverse 0) 8=1::(H++[16]) := by
      have hh := congrArg List.tail hScan
      simpa only [hForm,padded_scan_cons,List.tail_cons,hDiv,hMod] using hh
    exact phase8_state_two_tenth_one_forces_zero C H
      hMC.source_bounded hMC.image_bounded hSC hCReverse hExact
  · have hSA : Terminal16State (A++[10]) 6 :=
      terminal16_normal_step (A++[10]) 0 6
        (by simpa only [hW7,hX7,List.cons_append] using hState)
        (by decide) (by decide)
    have hMA : AlignedPaddedState A (5::2::1::(H++[16])) 0 0 0 4 8 1 := by
      simpa only [hR7] using hM7
    obtain ⟨x8,B,r8,k8,hW8,hx8,hr8,hk8,hC8,hM8⟩ :=
      aligned_padded_normal_step A (2::1::(H++[16]))
        0 0 0 4 8 1 1 hMA (by simp) (by decide) (by decide)
    have hEighth : (x8=10 ∧ r8=1) ∨ (x8=15 ∧ r8=0) := by omega
    rcases hEighth with ⟨hX8,hR8⟩ | ⟨hX8,hR8⟩
    · have hSB : Terminal16State (B++[10]) 4 :=
        terminal16_normal_step (B++[10]) 6 10
          (by simpa only [hW8,hX8,List.cons_append] using hSA)
          (by decide) (by decide)
      have hMB : AlignedPaddedState B (2::1::(H++[16])) 1 0 0 1 8 1 := by
        simpa only [hR8] using hM8
      obtain ⟨x9,C,r9,k9,hW9,hx9,hr9,hk9,hC9,hM9⟩ :=
        aligned_padded_normal_step B (1::(H++[16]))
          1 0 0 1 8 1 1 hMB (by simp) (by decide) (by decide)
      have hNinth : x9=10 ∧ r9=0 := by
        have hCases : (x9=10 ∧ r9=0) ∨ (x9=14 ∧ r9=1) := by omega
        rcases hCases with hGood | ⟨hFourteen,hOne⟩
        · exact hGood
        · have hBadState : Terminal16State (14::(C++[10])) 4 := by
            simpa only [hW9,hFourteen,List.cons_append] using hSB
          have hPositive : exitCarry C.reverse 0=1 := by
            simpa only [hOne] using hM9.source_reverse
          exact False.elim
            (phase8_excess_four_positive_zero_impossible C
              hM9.source_bounded hBadState hPositive)
      obtain ⟨hX9,hR9⟩ := hNinth
      have hMC : AlignedPaddedState C (1::(H++[16])) 1 0 0 1 8 0 := by
        simpa only [hR9] using hM9
      have hCReverse : exitCarry C.reverse 0=0 := hMC.source_reverse
      have hForm : aligned B 1 0=1::aligned C 1 0 := by
        simp only [hW9,hX9,aligned_cons,hCReverse,
          Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hImageBit : exitCarry (aligned C 1 0).reverse 0≤1 :=
        exit_bound _ 0 (by decide)
          (fun z hz => hMC.image_bounded z (List.mem_reverse.mp hz))
      obtain ⟨i,p,hi,hBalance,hScan⟩ := hMB.scan
      have hDiv : (1+i)/10=0 := by omega
      have hMod : (1+exitCarry (aligned C 1 0).reverse 0)%10=
          1+exitCarry (aligned C 1 0).reverse 0 := by omega
      have hExact : paddedScan (aligned C 1 0) 0 0
          (1+exitCarry (aligned C 1 0).reverse 0) 8=1::(H++[16]) := by
        have hh := congrArg List.tail hScan
        simpa only [hForm,padded_scan_cons,List.tail_cons,hDiv,hMod] using hh
      exact False.elim (phase8_low_one_zero_inlet_one_impossible C H
        hMC.source_bounded hMC.image_bounded hCReverse hExact)
    · have hSB : Terminal16State (B++[10]) 9 :=
        terminal16_normal_step (B++[10]) 6 15
          (by simpa only [hW8,hX8,List.cons_append] using hSA)
          (by decide) (by decide)
      have hMB : AlignedPaddedState B (2::1::(H++[16])) 1 0 0 1 8 0 := by
        simpa only [hR8] using hM8
      obtain ⟨x9,C,r9,k9,hW9,hx9,hr9,hk9,hC9,hM9⟩ :=
        aligned_padded_normal_step B (1::(H++[16]))
          1 0 0 1 8 0 1 hMB (by simp) (by decide) (by decide)
      have hLower : 9≤x9+1 := by
        have hh := (terminal16_head_bounds (B++[10]) 9 hSB).1
        simpa only [hW9,List.cons_append,List.headD_cons] using hh
      omega

end B581Row107PhaseEightLastFour
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightLastFour.phase8_two_one_last_four
