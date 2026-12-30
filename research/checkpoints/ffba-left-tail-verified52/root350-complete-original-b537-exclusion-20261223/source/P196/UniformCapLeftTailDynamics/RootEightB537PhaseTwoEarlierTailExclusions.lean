import P196.UniformCapLeftTailDynamics.RootEightTerminalTenAppendedTenReverseZero
import P196.UniformCapLeftTailDynamics.RootEightB581Row107PhaseEightCarryBridge

/-! Exclude exact phase2 tails with the retained literal10 boundary.
Positive reverse0 is compared with reverse1 through the existing
monotonicity supplier. Reverse-zero deficit uses the distinct appended10
supplier. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open TerminalTenAppendedTenReverseZero B581Row107PhaseEightCarryBridge
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseTwoEarlierTailExclusions

theorem phase2_terminal_one_four_eight_impossible
    (U R : List Nat) (d : Nat) (hd : d=4 ∨ d=8) (hR : R≠[])
    (hU : bounded U)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned U 0 0))
    (hReverse : exitCarry U.reverse 0=1)
    (hTerminal : Terminal16State (U++[10]) 1)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned U 0 0) 1 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned U 0 0).reverse 0) 8=
        d::R) : False := by
  have hStart : AlignedPaddedState U (d::R) 0 0 0 1 8 1 :=
    { source_bounded := hU
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned U 0 0).reverse 0,
        by decide,by omega,hMap⟩ }
  rcases hd with rfl | rfl
  · obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step U R 0 0 0 1 8 1 3 hStart hR
        (by decide) (by decide)
    have hUpper : x≤11 := by
      have hb := (terminal16_head_bounds (U++[10]) 1 hTerminal).2
      simpa only [hShape,List.cons_append,List.headD_cons] using hb
    have hx11 : x=11 := by omega
    have hsOne : s=1 := by omega
    have hMarked : Terminal16State (11::(A++[10])) 1 := by
      simpa only [hShape,hx11,List.cons_append] using hTerminal
    have hA : bounded A := hAfter.source_bounded
    have hAr : exitCarry A.reverse 0=1 := by
      simpa only [hsOne] using hAfter.source_reverse
    have hMono := phase8_exit_mono A.reverse 0 1 (by decide)
    have hOneBit : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
      (fun q hq => hA q (List.mem_reverse.mp hq))
    have hOne : exitCarry A.reverse 1=1 := by omega
    have hPadBound : bounded (A++[10]) := by
      intro q hq
      rcases List.mem_append.mp hq with hq | hq
      · exact hA q hq
      · simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
        subst q
        decide
    have hPadReverse : exitCarry (A++[10]).reverse 1=1 := by
      rw [List.reverse_append,exit_append]
      change exitCarry A.reverse 1=1
      exact hOne
    exact terminal16_excess_reverse_impossible (A++[10]) 1
      hMarked hPadBound hPadReverse
  · obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step U R 0 0 0 1 8 1 7 hStart hR
        (by decide) (by decide)
    have hUpper : x≤11 := by
      have hb := (terminal16_head_bounds (U++[10]) 1 hTerminal).2
      simpa only [hShape,List.cons_append,List.headD_cons] using hb
    omega

theorem phase2_terminal_five_four_five_or_eight_ten_impossible
    (U R : List Nat) (d e : Nat)
    (hPair : (d=4 ∧ e=5) ∨ (d=8 ∧ e=10)) (hR : R≠[])
    (hU : bounded U)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned U 1 0))
    (hReverse : exitCarry U.reverse 0=1)
    (hTerminal : Terminal16State (U++[10]) 5)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned U 1 0) 1 0
      (exitCarry (N152CarrySeparation.NeutralRunInverse.aligned U 1 0).reverse 0) 8=
        d::e::R) : False := by
  have hStart : AlignedPaddedState U (d::e::R) 1 0 0 1 8 1 :=
    { source_bounded := hU
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned U 1 0).reverse 0,
        by decide,by omega,hMap⟩ }
  rcases hPair with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step U (5::R) 1 0 0 1 8 1 3 hStart
        (by intro he; cases he) (by decide) (by decide)
    have hCases : (x=11 ∧ s=0) ∨ (x=15 ∧ s=1) := by omega
    rcases hCases with ⟨hx11,hsZero⟩ | ⟨hx15,hsOne⟩
    · have hEleven : Terminal16State (11::(A++[10])) 5 := by
        simpa only [hShape,hx11,List.cons_append] using hTerminal
      have hATerminal : Terminal16State (A++[10]) 6 :=
        terminal16_normal_step (A++[10]) 5 11 hEleven (by decide) (by decide)
      have hAState : AlignedPaddedState A (5::R) 1 0 0 3 8 0 := by
        simpa only [hsZero] using hAfter
      obtain ⟨a,B,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
        aligned_padded_normal_step A R 1 0 0 3 8 0 2 hAState hR
          (by decide) (by decide)
      have hLower : 6≤a+1 := by
        have hb := (terminal16_head_bounds (A++[10]) 6 hATerminal).1
        simpa only [hShape2,List.cons_append,List.headD_cons] using hb
      have ha5 : a=5 := by omega
      have htZero : t=0 := by omega
      have hDeficit : Terminal16State (5::(B++[10])) 6 := by
        simpa only [hShape2,ha5,List.cons_append] using hATerminal
      have hBr : exitCarry B.reverse 0=0 := by
        simpa only [htZero] using hAfter2.source_reverse
      exact terminal16_deficit_appended_ten_reverse_zero_impossible
        B 6 (by decide) hDeficit hBr
    · have hMarked : Terminal16State (15::(A++[10])) 5 := by
        simpa only [hShape,hx15,List.cons_append] using hTerminal
      have hA : bounded A := hAfter.source_bounded
      have hAr : exitCarry A.reverse 0=1 := by
        simpa only [hsOne] using hAfter.source_reverse
      have hMono := phase8_exit_mono A.reverse 0 1 (by decide)
      have hOneBit : exitCarry A.reverse 1≤1 := exit_bound A.reverse 1 (by decide)
        (fun q hq => hA q (List.mem_reverse.mp hq))
      have hOne : exitCarry A.reverse 1=1 := by omega
      have hPadBound : bounded (A++[10]) := by
        intro q hq
        rcases List.mem_append.mp hq with hq | hq
        · exact hA q hq
        · simp only [List.mem_cons,List.not_mem_nil,or_false] at hq
          subst q
          decide
      have hPadReverse : exitCarry (A++[10]).reverse 1=1 := by
        rw [List.reverse_append,exit_append]
        change exitCarry A.reverse 1=1
        exact hOne
      exact terminal16_excess_reverse_impossible (A++[10]) 5
        hMarked hPadBound hPadReverse
  · obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
      aligned_padded_normal_step U (10::R) 1 0 0 1 8 1 7 hStart
        (by intro he; cases he) (by decide) (by decide)
    have hUpper : x≤15 := by
      have hb := (terminal16_head_bounds (U++[10]) 5 hTerminal).2
      simpa only [hShape,List.cons_append,List.headD_cons] using hb
    have hx13 : x=13 := by omega
    have hsZero : s=0 := by omega
    have hThirteen : Terminal16State (13::(A++[10])) 5 := by
      simpa only [hShape,hx13,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[10]) 8 :=
      terminal16_normal_step (A++[10]) 5 13 hThirteen (by decide) (by decide)
    have hAState : AlignedPaddedState A (10::R) 1 0 0 7 8 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨a,B,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A R 1 0 0 7 8 0 3 hAState hR
        (by decide) (by decide)
    have hLower : 8≤a+1 := by
      have hb := (terminal16_head_bounds (A++[10]) 8 hATerminal).1
      simpa only [hShape2,List.cons_append,List.headD_cons] using hb
    omega

#print axioms phase2_terminal_one_four_eight_impossible
#print axioms phase2_terminal_five_four_five_or_eight_ten_impossible
end B537PhaseTwoEarlierTailExclusions
end UniformCapLeftTailDynamics
