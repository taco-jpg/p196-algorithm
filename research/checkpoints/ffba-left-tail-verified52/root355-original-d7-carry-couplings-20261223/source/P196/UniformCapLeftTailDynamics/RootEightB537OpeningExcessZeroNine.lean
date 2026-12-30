import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! Correlate a literal terminal excess10/state0 opening source
with target9,10/12. The exact source prefix is3,11 or3,12,
and the full remaining low1/source-zero map is retained.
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
namespace B537OpeningExcessZeroNine

def ExcessZeroNineSmallCases (X R : List Nat) (c : Nat) : Prop :=
  ∃ T, bounded T ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) ∧
    exitCarry T.reverse 1=0 ∧
    ((c=10 ∧ X=3::11::T ∧ Terminal16State (T++[10,13]) 7 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 0
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0) 2=R) ∨
     (c=12 ∧ X=3::12::T ∧ Terminal16State (T++[10,13]) 8 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 1) 0 0
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 1).reverse 0) 2=R))

theorem opening_excess_zero_nine_small
    (X R : List Nat) (c : Nat) (hc : c=10 ∨ c=12) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hMarked : Terminal16State (10::(X++[10,13])) 0)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0
      (1+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0) 2=
        9::c::R) : ExcessZeroNineSmallCases X R c := by
  have hStart : AlignedPaddedState X (9::c::R) 1 1 0 1 2 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,U,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (c::R) 1 1 0 1 2 0 8 hStart
      (by intro he; cases he) (by decide) (by decide)
  have hCases : (x=3 ∧ s=1) ∨ (x=8 ∧ s=0) := by omega
  rcases hCases with ⟨hxThree,hsOne⟩ | ⟨hxEight,hsZero⟩
  · have hLiteral : Terminal16State (10::3::(U++[10,13])) 0 := by
      simpa only [hShape,hxThree,List.cons_append] using hMarked
    have hUTerminal : Terminal16State (U++[10,13]) 4 :=
      terminal16_excess_low_step (U++[10,13]) 0 3 (by decide) (by decide) hLiteral
    have hUState : AlignedPaddedState U (c::R) 0 1 0 8 2 1 := by
      simpa only [hsOne] using hAfter
    rcases hc with rfl | rfl
    · obtain ⟨y,T,v,k2,hShape2,_,hv,hk2,hCell2,hAfter2⟩ :=
        aligned_padded_normal_step U R 0 1 0 8 2 1 2 hUState hR
          (by decide) (by decide)
      have hUpper : y≤14 := by
        have hh := (terminal16_head_bounds (U++[10,13]) 4 hUTerminal).2
        simpa only [hShape2,List.cons_append,List.headD_cons] using hh
      have hY : y=11 := by omega
      have hvZero : v=0 := by omega
      have hLiteral2 : Terminal16State (11::(T++[10,13])) 4 := by
        simpa only [hShape2,hY,List.cons_append] using hUTerminal
      have hTTerminal : Terminal16State (T++[10,13]) 7 :=
        terminal16_normal_step (T++[10,13]) 4 11 hLiteral2 (by decide) (by decide)
      have hTState : AlignedPaddedState T R 1 1 0 2 2 0 := by
        simpa only [hvZero] using hAfter2
      have hTr : exitCarry T.reverse 1=0 := hTState.source_reverse
      have hWord : X=3::11::T := by rw [hShape,hxThree,hShape2,hY]
      let G := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
      have hG : bounded G := hTState.image_bounded
      have hAlign : N152CarrySeparation.NeutralRunInverse.aligned X 1 1=8::2::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hTr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
      have hFull : 9::10::paddedScan G 0 0 (2+exitCarry G.reverse 0) 2=9::10::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      exact ⟨T,hTState.source_bounded,hG,hTr,Or.inl
        ⟨rfl,hWord,hTTerminal,(List.cons.inj (List.cons.inj hFull).2).2⟩⟩
    · obtain ⟨y,T,v,k2,hShape2,_,hv,hk2,hCell2,hAfter2⟩ :=
        aligned_padded_normal_step U R 0 1 0 8 2 1 4 hUState hR
          (by decide) (by decide)
      have hUpper : y≤14 := by
        have hh := (terminal16_head_bounds (U++[10,13]) 4 hUTerminal).2
        simpa only [hShape2,List.cons_append,List.headD_cons] using hh
      have hY : y=12 := by omega
      have hvZero : v=0 := by omega
      have hLiteral2 : Terminal16State (12::(T++[10,13])) 4 := by
        simpa only [hShape2,hY,List.cons_append] using hUTerminal
      have hTTerminal : Terminal16State (T++[10,13]) 8 :=
        terminal16_normal_step (T++[10,13]) 4 12 hLiteral2 (by decide) (by decide)
      have hTState : AlignedPaddedState T R 1 1 0 4 2 0 := by
        simpa only [hvZero] using hAfter2
      have hTr : exitCarry T.reverse 1=0 := hTState.source_reverse
      have hWord : X=3::12::T := by rw [hShape,hxThree,hShape2,hY]
      let G := N152CarrySeparation.NeutralRunInverse.aligned T 1 1
      have hG : bounded G := hTState.image_bounded
      have hAlign : N152CarrySeparation.NeutralRunInverse.aligned X 1 1=8::4::G := by
        simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
          hTr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
      have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
        (fun a ha => hG a (List.mem_reverse.mp ha))
      have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
      have hFull : 9::12::paddedScan G 0 0 (4+exitCarry G.reverse 0) 2=9::12::R := by
        rcases hPort with hPort | hPort
        all_goals
          simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
            hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
      exact ⟨T,hTState.source_bounded,hG,hTr,Or.inr
        ⟨rfl,hWord,hTTerminal,(List.cons.inj (List.cons.inj hFull).2).2⟩⟩
  · have hLiteral : Terminal16State (10::8::(U++[10,13])) 0 := by
      simpa only [hShape,hxEight,List.cons_append] using hMarked
    have hUTerminal : Terminal16State (U++[10,13]) 9 :=
      terminal16_excess_low_step (U++[10,13]) 0 8 (by decide) (by decide) hLiteral
    have hUState : AlignedPaddedState U (c::R) 0 1 0 8 2 0 := by
      simpa only [hsZero] using hAfter
    rcases hc with rfl | rfl
    · obtain ⟨y,T,v,k2,hShape2,_,hv,hk2,hCell2,hAfter2⟩ :=
        aligned_padded_normal_step U R 0 1 0 8 2 0 2 hUState hR
          (by decide) (by decide)
      have hLower : 9≤y+1 := by
        have hh := (terminal16_head_bounds (U++[10,13]) 9 hUTerminal).1
        simpa only [hShape2,List.cons_append,List.headD_cons] using hh
      omega
    · obtain ⟨y,T,v,k2,hShape2,_,hv,hk2,hCell2,hAfter2⟩ :=
        aligned_padded_normal_step U R 0 1 0 8 2 0 4 hUState hR
          (by decide) (by decide)
      have hLower : 9≤y+1 := by
        have hh := (terminal16_head_bounds (U++[10,13]) 9 hUTerminal).1
        simpa only [hShape2,List.cons_append,List.headD_cons] using hh
      omega

#print axioms opening_excess_zero_nine_small
end B537OpeningExcessZeroNine
end UniformCapLeftTailDynamics
