import P196.UniformCapLeftTailDynamics.RootEightZeroStatePositiveReverseScan

/-! Eliminate the terminal7 closing head9 case when its actual target
tail has reverse0=1. Reuse the historical complete zero-state map
obstruction with reflected target inlet0. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates ZeroStatePositiveReverseScan
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537ClosingSevenNinePositiveTail

theorem closing_seven_zero_nine_positive_tail_impossible
    (X A : List Nat)
    (hX : bounded X) (hA : bounded A)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=0)
    (hTarget : exitCarry A.reverse 0=1)
    (hTerminal : Terminal16State (X++[10,13]) 7)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 0
      (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0) 2=
        9::A) : False := by
  have hAne : A≠[] := by
    intro hNil
    simp only [hNil,List.reverse_nil,exitCarry] at hTarget
  have hStart : AlignedPaddedState X (9::A) 1 1 0 2 2 0 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,T,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X A 1 1 0 2 2 0 7 hStart hAne
      (by decide) (by decide)
  have hLower : 7≤x+1 := by
    have hh := (terminal16_head_bounds (X++[10,13]) 7 hTerminal).1
    simpa only [hShape,List.cons_append,List.headD_cons] using hh
  have hxSeven : x=7 := by omega
  have hsOne : s=1 := by omega
  have hSeven : Terminal16State (7::(T++[10,13])) 7 := by
    simpa only [hShape,hxSeven,List.cons_append] using hTerminal
  have hTTerminal : Terminal16State (T++[10,13]) 0 :=
    terminal16_normal_step (T++[10,13]) 7 7 hSeven (by decide) (by decide)
  have hTState : AlignedPaddedState T A 0 1 0 7 2 1 := by
    simpa only [hsOne] using hAfter
  have hTr : exitCarry T.reverse 1=1 := hTState.source_reverse
  have hTne : T≠[] := by
    intro hNil
    have hLiteral : Terminal16State [10,13] 0 := by
      simpa only [hNil,List.nil_append] using hTTerminal
    have hBound : bounded ([13] : List Nat) := by
      intro a ha
      rcases List.mem_cons.mp ha with ha | ha
      · subst a
        decide
      · cases ha
    exact terminal16_excess_reverse_impossible [13] 0 hLiteral hBound (by decide)
  have hWord : X=7::T := by rw [hShape,hxSeven]
  let G := N152CarrySeparation.NeutralRunInverse.aligned T 0 1
  have hG : bounded G := hTState.image_bounded
  have hAlign : N152CarrySeparation.NeutralRunInverse.aligned X 1 1=16::G := by
    simp only [hWord,aligned_cons,hTr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
  have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
  have hFull : 9::paddedScan G 1 0 (6+exitCarry G.reverse 0) 2=9::A := by
    rcases hPort with hPort | hPort
    all_goals
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
  have hTail : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 1 0
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 0) 2=A++[] := by
    simpa only [List.append_nil] using (List.cons.inj hFull).2
  exact terminal_zero_positive_reverse_padded_impossible T A [10,13] []
    0 0 6 2 hTState.source_bounded hA hG hTne hAne
      (by decide) (by decide) (by decide) hTTerminal hTr hTarget hTail

#print axioms closing_seven_zero_nine_positive_tail_impossible
end B537ClosingSevenNinePositiveTail
end UniformCapLeftTailDynamics
