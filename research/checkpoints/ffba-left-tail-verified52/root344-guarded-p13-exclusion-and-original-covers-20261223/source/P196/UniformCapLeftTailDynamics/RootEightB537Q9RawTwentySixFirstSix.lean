import P196.UniformCapLeftTailDynamics.RootEightLowOneZeroSourceEqualHeadExclusion

/-! The remaining original raw26 phase10 cut has exactly two
correlated first-six alternatives. The13/5 and17/15 words retain
different source low inlets and natural terminal states.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates LowOneZeroSourceEqualHeadExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9RawTwentySixFirstSix

def FirstSixCases (X R : List Nat) : Prop :=
  ∃ A, bounded A ∧ exitCarry A.reverse 1=1 ∧
    ((X=13::5::A ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) ∧
        Terminal16State (A++[16,16]) 0 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 1
          (2+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=
          3::7::12::R) ∨
      (X=17::15::A ∧
        bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
        Terminal16State (A++[16,16]) 6 ∧
        paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 1 1
          (2+exitCarry
            (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=
          3::7::12::R))

theorem phase10_raw_twenty_six_first_six
    (X R : List Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State (X++[16,16]) 8)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1) 4=
      13::10::3::7::12::R) :
    FirstSixCases X R := by
  have hStart : AlignedPaddedState X (13::10::3::7::12::R) 1 1 1 6 4 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,T,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (10::3::7::12::R) 1 1 1 6 4 1 7
      hStart (by intro hz; cases hz) (by decide) (by decide)
  have hCases : (x=13 ∧ s=0) ∨ (x=17 ∧ s=1) := by omega
  rcases hCases with ⟨hx13,hsZero⟩ | ⟨hx17,hsOne⟩
  · have hThirteen : Terminal16State (13::(T++[16,16])) 8 := by
      simpa only [hShape,hx13,List.cons_append] using hTerminal
    have hTTerminal : Terminal16State (T++[16,16]) 5 :=
      terminal16_normal_step (T++[16,16]) 8 13 hThirteen (by decide) (by decide)
    have hTState : AlignedPaddedState T (10::3::7::12::R) 1 1 1 7 4 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨a,A,t,q,hShape2,_,ht,hq,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step T (3::7::12::R) 1 1 1 7 4 0 3
        hTState (by intro hz; cases hz) (by decide) (by decide)
    have hLower : 5≤a+1 := by
      have hBound := (terminal16_head_bounds (T++[16,16]) 5 hTTerminal).1
      simpa only [hShape2,List.cons_append,List.headD_cons] using hBound
    have ha5 : a=5 := by omega
    have htOne : t=1 := by omega
    have hFive : Terminal16State (5::(A++[16,16])) 5 := by
      simpa only [hShape2,ha5,List.cons_append] using hTTerminal
    have hATerminal : Terminal16State (A++[16,16]) 0 :=
      terminal16_normal_step (A++[16,16]) 5 5 hFive (by decide) (by decide)
    have hAr : exitCarry A.reverse 1=1 := by
      simpa only [htOne] using hAfter2.source_reverse
    let G := N152CarrySeparation.NeutralRunInverse.aligned A 0 1
    have hG : bounded G := hAfter2.image_bounded
    have hWord : X=13::5::A := by rw [hShape,hx13,hShape2,ha5]
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 1 1=7::12::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
    have hScan :
        13::10::paddedScan G 1 1 (2+exitCarry G.reverse 1) 4=
          13::10::3::7::12::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact ⟨A,hAfter2.source_bounded,hAr,
      Or.inl ⟨hWord,hG,hATerminal,(List.cons.inj (List.cons.inj hScan).2).2⟩⟩
  · have hSeventeen : Terminal16State (17::(T++[16,16])) 8 := by
      simpa only [hShape,hx17,List.cons_append] using hTerminal
    have hTTerminal : Terminal16State (T++[16,16]) 9 :=
      terminal16_normal_step (T++[16,16]) 8 17 hSeventeen (by decide) (by decide)
    have hTState : AlignedPaddedState T (10::3::7::12::R) 1 1 1 7 4 1 := by
      simpa only [hsOne] using hAfter
    obtain ⟨a,A,t,q,hShape2,_,ht,hq,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step T (3::7::12::R) 1 1 1 7 4 1 3
        hTState (by intro hz; cases hz) (by decide) (by decide)
    have hSecondCases : (a=11 ∧ t=0) ∨ (a=15 ∧ t=1) := by omega
    let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 1
    have hG : bounded G := hAfter2.image_bounded
    have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
    rcases hSecondCases with ⟨ha11,htZero⟩ | ⟨ha15,htOne⟩
    · have hAr : exitCarry A.reverse 1=0 := by
        simpa only [htZero] using hAfter2.source_reverse
      have hWord : X=17::11::A := by rw [hShape,hx17,hShape2,ha11]
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned X 1 1=16::3::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hScan :
          13::10::paddedScan G 0 1 (3+exitCarry G.reverse 1) 4=
            13::10::3::7::12::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      exact False.elim (low_one_zero_source_equal_head_impossible
        A (7::12::R) 1 1 3 4 (by decide) (by decide) (by decide)
        hAfter2.source_bounded hG hAr
        (List.cons.inj (List.cons.inj hScan).2).2)
    · have hAr : exitCarry A.reverse 1=1 := by
        simpa only [htOne] using hAfter2.source_reverse
      have hFifteen : Terminal16State (15::(A++[16,16])) 9 := by
        simpa only [hShape2,ha15,List.cons_append] using hTTerminal
      have hATerminal : Terminal16State (A++[16,16]) 6 :=
        terminal16_normal_step (A++[16,16]) 9 15 hFifteen (by decide) (by decide)
      have hWord : X=17::15::A := by rw [hShape,hx17,hShape2,ha15]
      have hAlign :
          N152CarrySeparation.NeutralRunInverse.aligned X 1 1=16::12::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hAr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hScan :
          13::10::paddedScan G 1 1 (2+exitCarry G.reverse 1) 4=
            13::10::3::7::12::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      exact ⟨A,hAfter2.source_bounded,hAr,
        Or.inr ⟨hWord,hG,hATerminal,(List.cons.inj (List.cons.inj hScan).2).2⟩⟩

#print axioms phase10_raw_twenty_six_first_six
end B537Q9RawTwentySixFirstSix
end UniformCapLeftTailDynamics
