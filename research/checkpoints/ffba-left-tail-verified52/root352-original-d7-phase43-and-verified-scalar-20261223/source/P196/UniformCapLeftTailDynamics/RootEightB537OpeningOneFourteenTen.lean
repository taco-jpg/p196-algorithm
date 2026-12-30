import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! Exact normal14,10 cut of the remaining terminal1 opening source.
The deficit6/state7 alternative is excluded using the existing
literal[10,13] reverse-port transport. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OpeningOneFourteenTen

theorem opening_one_zero_fourteen_ten
    (X Z : List Nat) (hZ : Z≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTerminal : Terminal16State (X++[10,13]) 1)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 0
      (6+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=
        14::10::Z) :
    ∃ U, X=3::11::U ∧ bounded U ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned U 1 1) ∧
      exitCarry U.reverse 1=1 ∧ Terminal16State (U++[10,13]) 9 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned U 1 1) 0 0
        (3+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned U 1 1).reverse 0) 2=Z := by
  have hStart : AlignedPaddedState X (14::10::Z) 0 1 0 7 2 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,T,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (10::Z) 0 1 0 7 2 0 7 hStart
      (by intro he; cases he) (by decide) (by decide)
  have hCases : (x=3 ∧ s=1) ∨ (x=8 ∧ s=0) := by omega
  rcases hCases with ⟨hxThree,hsOne⟩ | ⟨hxEight,hsZero⟩
  · have hThree : Terminal16State (3::(T++[10,13])) 1 := by
      simpa only [hShape,hxThree,List.cons_append] using hTerminal
    have hTTerminal : Terminal16State (T++[10,13]) 2 :=
      terminal16_normal_step (T++[10,13]) 1 3 hThree (by decide) (by decide)
    have hTState : AlignedPaddedState T (10::Z) 0 1 0 7 2 1 := by
      simpa only [hsOne] using hAfter
    obtain ⟨t,U,v,k2,hShape2,_,hv,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step T Z 0 1 0 7 2 1 3 hTState hZ
        (by decide) (by decide)
    have hUpper : t≤12 := by
      have hh := (terminal16_head_bounds (T++[10,13]) 2 hTTerminal).2
      simpa only [hShape2,List.cons_append,List.headD_cons] using hh
    have htEleven : t=11 := by omega
    have hvOne : v=1 := by omega
    have hEleven : Terminal16State (11::(U++[10,13])) 2 := by
      simpa only [hShape2,htEleven,List.cons_append] using hTTerminal
    have hUTerminal : Terminal16State (U++[10,13]) 9 :=
      terminal16_normal_step (U++[10,13]) 2 11 hEleven (by decide) (by decide)
    have hUState : AlignedPaddedState U Z 1 1 0 3 2 1 := by
      simpa only [hvOne] using hAfter2
    have hUr : exitCarry U.reverse 1=1 := hUState.source_reverse
    have hWord : X=3::11::U := by rw [hShape,hxThree,hShape2,htEleven]
    let G := N152CarrySeparation.NeutralRunInverse.aligned U 1 1
    have hG : bounded G := hUState.image_bounded
    have hAlign : N152CarrySeparation.NeutralRunInverse.aligned X 0 1=7::3::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hUr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull : 14::10::paddedScan G 0 0 (3+exitCarry G.reverse 0) 2=14::10::Z := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact ⟨U,hWord,hUState.source_bounded,hG,hUr,hUTerminal,
      (List.cons.inj (List.cons.inj hFull).2).2⟩
  · have hEight : Terminal16State (8::(T++[10,13])) 1 := by
      simpa only [hShape,hxEight,List.cons_append] using hTerminal
    have hTTerminal : Terminal16State (T++[10,13]) 7 :=
      terminal16_normal_step (T++[10,13]) 1 8 hEight (by decide) (by decide)
    have hTState : AlignedPaddedState T (10::Z) 0 1 0 7 2 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨t,U,v,k2,hShape2,_,hv,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step T Z 0 1 0 7 2 0 3 hTState hZ
        (by decide) (by decide)
    have hLower : 7≤t+1 := by
      have hh := (terminal16_head_bounds (T++[10,13]) 7 hTTerminal).1
      simpa only [hShape2,List.cons_append,List.headD_cons] using hh
    have htSix : t=6 := by omega
    have hvZero : v=0 := by omega
    have hDeficit : Terminal16State (6::(U++[10,13])) 7 := by
      simpa only [hShape2,htSix,List.cons_append] using hTTerminal
    have hUr : exitCarry U.reverse 1=0 := by
      simpa only [hvZero] using hAfter2.source_reverse
    have hPadReverse : exitCarry (U++[10,13]).reverse 1=0 :=
      (terminal_ten_thirteen_reverse_one U).trans hUr
    exact False.elim (terminal16_deficit_reverse_zero_impossible
      (U++[10,13]) 7 (by decide) hDeficit hPadReverse)

#print axioms opening_one_zero_fourteen_ten
end B537OpeningOneFourteenTen
end UniformCapLeftTailDynamics
