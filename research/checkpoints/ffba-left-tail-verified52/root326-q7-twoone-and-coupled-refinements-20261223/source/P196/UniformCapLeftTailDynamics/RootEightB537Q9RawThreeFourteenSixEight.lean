import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

/-! Continue the actual raw3 sixth8 branch through targets17,12,11.
The excess14 marker is retained until the accepted two-cell low step.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenExcessZero
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9RawThreeFourteenSixEight

def FourteenSixEightResidual (X R : List Nat) : Prop :=
  ∃ V, X=14::6::8::V ∧ bounded V ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) ∧
    exitCarry V.reverse 1=0 ∧ Terminal16State (V++[16,16]) 1 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 1 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 1) 4=R

theorem complete_fourteen_six_eight_rigidity
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State (X++[16,16]) 4)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 1
      (8+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1) 4=
      17::12::11::R) :
    FourteenSixEightResidual X R := by
  have hStart : AlignedPaddedState X (17::12::11::R) 0 1 1 9 4 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,8+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 1,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (12::11::R) 0 1 1 9 4 1 8
      hStart (by intro hz; cases hz) (by decide) (by decide)
  have hx14 : x≤14 := by
    have hBound := (terminal16_head_bounds (X++[16,16]) 4 hTerminal).2
    simpa only [hShape,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
  have hxEq : x=14 := by omega
  have hs0 : s=0 := by omega
  have hAState : AlignedPaddedState A (12::11::R) 1 1 1 8 4 0 := by
    simpa only [hs0] using hAfter
  obtain ⟨a,U,s2,k2,hShape2,_,hs2,hk2,hCell2,hAfter2⟩ :=
    aligned_padded_normal_step A (11::R) 1 1 1 8 4 0 4
      hAState (by intro hz; cases hz) (by decide) (by decide)
  have ha8 : a≤8 := by omega
  have hMarked : Terminal16State (14::a::(U++[16,16])) 4 := by
    simpa only [hShape,hxEq,hShape2,List.cons_append] using hTerminal
  have hLowState : Terminal16State (U++[16,16]) (a+1) :=
    terminal16_excess_low_including_zero_step (U++[16,16]) 4 a ha8 hMarked
  have hCases : (a=1 ∧ s2=1) ∨ (a=6 ∧ s2=0) := by omega
  rcases hCases with ⟨ha1,hs2One⟩ | ⟨ha6,hs2Zero⟩
  · have hUTerminal : Terminal16State (U++[16,16]) 2 := by
      simpa only [ha1,Nat.reduceAdd] using hLowState
    have hUState : AlignedPaddedState U (11::R) 0 1 1 4 4 1 := by
      simpa only [hs2One] using hAfter2
    obtain ⟨c,V,s3,k3,hShape3,_,hs3,_,hCell3,_⟩ :=
      aligned_padded_normal_step U R 0 1 1 4 4 1 7
        hUState hR (by decide) (by decide)
    have hc12 : c≤12 := by
      have hBound := (terminal16_head_bounds (U++[16,16]) 2 hUTerminal).2
      simpa only [hShape3,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
    omega
  · have hUTerminal : Terminal16State (U++[16,16]) 7 := by
      simpa only [ha6,Nat.reduceAdd] using hLowState
    have hUState : AlignedPaddedState U (11::R) 0 1 1 4 4 0 := by
      simpa only [hs2Zero] using hAfter2
    obtain ⟨c,V,s3,k3,hShape3,_,hs3,hk3,hCell3,hAfter3⟩ :=
      aligned_padded_normal_step U R 0 1 1 4 4 0 7
        hUState hR (by decide) (by decide)
    have hLower : 7≤c+1 := by
      have hBound := (terminal16_head_bounds (U++[16,16]) 7 hUTerminal).1
      simpa only [hShape3,List.cons_append,List.headD_cons] using hBound
    have hc8 : c=8 := by omega
    have hs3Zero : s3=0 := by omega
    have hEight : Terminal16State (8::(V++[16,16])) 7 := by
      simpa only [hShape3,hc8,List.cons_append] using hUTerminal
    have hVTerminal : Terminal16State (V++[16,16]) 1 :=
      terminal16_normal_step (V++[16,16]) 7 8 hEight (by decide) (by decide)
    have hVReverse : exitCarry V.reverse 1=0 := by
      simpa only [hs3Zero] using hAfter3.source_reverse
    have hWord : X=14::6::8::V := by
      rw [hShape,hxEq,hShape2,ha6,hShape3,hc8]
    let G := N152CarrySeparation.NeutralRunInverse.aligned V 0 1
    have hG : bounded G := hAfter3.image_bounded
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 0 1=8::13::16::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hVReverse,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
    have hScan :
        17::12::11::paddedScan G 1 1 (6+exitCarry G.reverse 1) 4=17::12::11::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    have hCut := (List.cons.inj (List.cons.inj (List.cons.inj hScan).2).2).2
    exact ⟨V,hWord,hAfter3.source_bounded,hG,hVReverse,hVTerminal,hCut⟩

#print axioms complete_fourteen_six_eight_rigidity
end B537Q9RawThreeFourteenSixEight
end UniformCapLeftTailDynamics
