import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightCarryBridge

/-! Six source cells forced by the complete phase8 target prefix.
No finite prefix inverse or filter is evaluated. The [10] terminal suffix
and all residual carry ports are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B581Row107PhaseEightCarryBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107PhaseEightFirstSix

theorem phase8_prefix_eight_first_six
    (V R : List Nat)
    (hRNonempty : R≠[])
    (hState : Terminal16State (V++[10]) 7)
    (hMap : AlignedPaddedState V
      (11::4::7::13::14::9::6::5::R) 0 0 0 8 8 1) :
    ∃ T, V=[11,10,7,8,8,1]++T ∧
      Terminal16State (T++[10]) 0 ∧
      AlignedPaddedState T (6::5::R) 0 0 0 2 8 0 := by
  obtain ⟨x1,V1,r1,k1,hW1,hx1,hr1,hk1,hC1,hM1⟩ :=
    aligned_padded_normal_step V (4::7::13::14::9::6::5::R)
      0 0 0 8 8 1 3 hMap (by simp) (by decide) (by decide)
  have hFirst : x1=11 ∧ r1=1 := by
    have hCases : (x1=11 ∧ r1=1) ∨ (x1=16 ∧ r1=0) := by omega
    rcases hCases with hGood | ⟨hSixteen,hZero⟩
    · exact hGood
    · have hS : Terminal16State (V1++[10]) 9 :=
        terminal16_normal_step (V1++[10]) 7 16
          (by simpa only [hW1,hSixteen,List.cons_append] using hState)
          (by decide) (by decide)
      have hM : AlignedPaddedState V1
          (4::7::13::14::9::6::5::R) 1 0 0 3 8 0 := by
        simpa only [hZero] using hM1
      obtain ⟨x,A,s,k,hW,hx,hs,hk,hC,hNext⟩ :=
        aligned_padded_normal_step V1 (7::13::14::9::6::5::R)
          1 0 0 3 8 0 1 hM (by simp) (by decide) (by decide)
      have hLower : 9≤x+1 := by
        have hh := (terminal16_head_bounds (V1++[10]) 9 hS).1
        simpa only [hW,List.cons_append,List.headD_cons] using hh
      omega
  obtain ⟨hX1,hR1⟩ := hFirst
  have hS1 : Terminal16State (V1++[10]) 4 :=
    terminal16_normal_step (V1++[10]) 7 11
      (by simpa only [hW1,hX1,List.cons_append] using hState)
      (by decide) (by decide)
  have hMap1 : AlignedPaddedState V1
      (4::7::13::14::9::6::5::R) 1 0 0 3 8 1 := by
    simpa only [hR1] using hM1
  obtain ⟨x2,V2,r2,k2,hW2,hx2,hr2,hk2,hC2,hM2⟩ :=
    aligned_padded_normal_step V1 (7::13::14::9::6::5::R)
      1 0 0 3 8 1 1 hMap1 (by simp) (by decide) (by decide)
  have hSecond : x2=10 ∧ r2=0 := by
    have hCases : (x2=10 ∧ r2=0) ∨ (x2=14 ∧ r2=1) := by omega
    rcases hCases with hGood | ⟨hFourteen,hOne⟩
    · exact hGood
    · have hBadState : Terminal16State (14::(V2++[10])) 4 := by
        simpa only [hW2,hFourteen,List.cons_append] using hS1
      have hPositive : exitCarry V2.reverse 0=1 := by
        simpa only [hOne] using hM2.source_reverse
      exact False.elim
        (phase8_excess_four_positive_zero_impossible V2
          hM2.source_bounded hBadState hPositive)
  obtain ⟨hX2,hR2⟩ := hSecond
  have hS2 : Terminal16State (V2++[10]) 6 :=
    terminal16_normal_step (V2++[10]) 4 10
      (by simpa only [hW2,hX2,List.cons_append] using hS1)
      (by decide) (by decide)
  have hMap2 : AlignedPaddedState V2
      (7::13::14::9::6::5::R) 1 0 0 1 8 0 := by
    simpa only [hR2] using hM2
  obtain ⟨x3,V3,r3,k3,hW3,hx3,hr3,hk3,hC3,hM3⟩ :=
    aligned_padded_normal_step V2 (13::14::9::6::5::R)
      1 0 0 1 8 0 6 hMap2 (by simp) (by decide) (by decide)
  have hLow3 : 6≤x3+1 := by
    have hh := (terminal16_head_bounds (V2++[10]) 6 hS2).1
    simpa only [hW3,List.cons_append,List.headD_cons] using hh
  have hX3 : x3=7 := by omega
  have hR3 : r3=0 := by omega
  have hS3 : Terminal16State (V3++[10]) 1 :=
    terminal16_normal_step (V3++[10]) 6 7
      (by simpa only [hW3,hX3,List.cons_append] using hS2)
      (by decide) (by decide)
  have hMap3 : AlignedPaddedState V3
      (13::14::9::6::5::R) 0 0 0 6 8 0 := by
    simpa only [hR3] using hM3
  obtain ⟨x4,V4,r4,k4,hW4,hx4,hr4,hk4,hC4,hM4⟩ :=
    aligned_padded_normal_step V3 (14::9::6::5::R)
      0 0 0 6 8 0 7 hMap3 (by simp) (by decide) (by decide)
  have hFourth : x4=8 ∧ r4=0 := by
    have hCases : (x4=3 ∧ r4=1) ∨ (x4=8 ∧ r4=0) := by omega
    rcases hCases with ⟨hThree,hOne⟩ | hGood
    · have hS : Terminal16State (V4++[10]) 2 :=
        terminal16_normal_step (V4++[10]) 1 3
          (by simpa only [hW4,hThree,List.cons_append] using hS3)
          (by decide) (by decide)
      have hM : AlignedPaddedState V4
          (14::9::6::5::R) 0 0 0 7 8 1 := by
        simpa only [hOne] using hM4
      obtain ⟨x,A,s,k,hW,hx,hs,hk,hC,hNext⟩ :=
        aligned_padded_normal_step V4 (9::6::5::R)
          0 0 0 7 8 1 7 hM (by simp) (by decide) (by decide)
      have hUpper : x≤12 := by
        have hh := (terminal16_head_bounds (V4++[10]) 2 hS).2
        simpa only [hW,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
      omega
    · exact hGood
  obtain ⟨hX4,hR4⟩ := hFourth
  have hS4 : Terminal16State (V4++[10]) 7 :=
    terminal16_normal_step (V4++[10]) 1 8
      (by simpa only [hW4,hX4,List.cons_append] using hS3)
      (by decide) (by decide)
  have hMap4 : AlignedPaddedState V4
      (14::9::6::5::R) 0 0 0 7 8 0 := by
    simpa only [hR4] using hM4
  obtain ⟨x5,V5,r5,k5,hW5,hx5,hr5,hk5,hC5,hM5⟩ :=
    aligned_padded_normal_step V4 (9::6::5::R)
      0 0 0 7 8 0 7 hMap4 (by simp) (by decide) (by decide)
  have hLow5 : 7≤x5+1 := by
    have hh := (terminal16_head_bounds (V4++[10]) 7 hS4).1
    simpa only [hW5,List.cons_append,List.headD_cons] using hh
  have hX5 : x5=8 := by omega
  have hR5 : r5=0 := by omega
  have hS5 : Terminal16State (V5++[10]) 1 :=
    terminal16_normal_step (V5++[10]) 7 8
      (by simpa only [hW5,hX5,List.cons_append] using hS4)
      (by decide) (by decide)
  have hMap5 : AlignedPaddedState V5
      (9::6::5::R) 0 0 0 7 8 0 := by
    simpa only [hR5] using hM5
  obtain ⟨x6,T,r6,k6,hW6,hx6,hr6,hk6,hC6,hM6⟩ :=
    aligned_padded_normal_step V5 (6::5::R)
      0 0 0 7 8 0 2 hMap5 (by simp) (by decide) (by decide)
  have hSixth : x6=1 ∧ r6=0 := by
    have hCases : (x6=1 ∧ r6=0) ∨ (x6=5 ∧ r6=1) := by omega
    rcases hCases with hGood | ⟨hFive,hOne⟩
    · exact hGood
    · have hS : Terminal16State (T++[10]) 4 :=
        terminal16_normal_step (T++[10]) 1 5
          (by simpa only [hW6,hFive,List.cons_append] using hS5)
          (by decide) (by decide)
      have hM : AlignedPaddedState T (6::5::R) 0 0 0 2 8 1 := by
        simpa only [hOne] using hM6
      obtain ⟨x,A,s,k,hW,hx,hs,hk,hC,hNext⟩ :=
        aligned_padded_normal_step T (5::R)
          0 0 0 2 8 1 4 hM (by simp) (by decide) (by decide)
      have hUpper : x≤14 := by
        have hh := (terminal16_head_bounds (T++[10]) 4 hS).2
        simpa only [hW,List.cons_append,List.headD_cons,Nat.reduceAdd] using hh
      have hTwelve : x=12 := by omega
      have hZero : s=0 := by omega
      have hAState : Terminal16State (A++[10]) 8 :=
        terminal16_normal_step (A++[10]) 4 12
          (by simpa only [hW,hTwelve,List.cons_append] using hS)
          (by decide) (by decide)
      have hAMap : AlignedPaddedState A (5::R) 1 0 0 4 8 0 := by
        simpa only [hZero] using hNext
      obtain ⟨z,B,t,j,hWB,hz,ht,hj,hCB,hMB⟩ :=
        aligned_padded_normal_step A (R)
          1 0 0 4 8 0 1 hAMap hRNonempty (by decide) (by decide)
      have hLower : 8≤z+1 := by
        have hh := (terminal16_head_bounds (A++[10]) 8 hAState).1
        simpa only [hWB,List.cons_append,List.headD_cons] using hh
      omega
  obtain ⟨hX6,hR6⟩ := hSixth
  have hS6 : Terminal16State (T++[10]) 0 :=
    terminal16_normal_step (T++[10]) 1 1
      (by simpa only [hW6,hX6,List.cons_append] using hS5)
      (by decide) (by decide)
  have hMap6 : AlignedPaddedState T (6::5::R) 0 0 0 2 8 0 := by
    simpa only [hR6] using hM6
  refine ⟨T,?_,hS6,hMap6⟩
  simp only [hW1,hX1,hW2,hX2,hW3,hX3,hW4,hX4,hW5,hX5,hW6,hX6,
    List.cons_append,List.nil_append]

theorem phase8_two_one_first_six
    (V H : List Nat)
    (hState : Terminal16State (V++[10]) 7)
    (hMap : AlignedPaddedState V
      (11::4::7::13::14::9::6::5::2::1::(H++[16])) 0 0 0 8 8 1) :
    ∃ T, V=[11,10,7,8,8,1]++T ∧
      Terminal16State (T++[10]) 0 ∧
      AlignedPaddedState T (6::5::2::1::(H++[16])) 0 0 0 2 8 0 := by
  exact phase8_prefix_eight_first_six V (2::1::(H++[16])) (by simp) hState hMap

end B581Row107PhaseEightFirstSix
end UniformCapLeftTailDynamics

#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightFirstSix.phase8_prefix_eight_first_six
#print axioms UniformCapLeftTailDynamics.B581Row107PhaseEightFirstSix.phase8_two_one_first_six
