import P196.UniformCapLeftTailDynamics.RootEightPhaseSixteenTwentyPaddedTerminalStates

/-! The SAME complete phase4 map over Q5 prefix[3,7,13,9]
forces Q3 prefix[10,12,8,5]. The source terminal state has no
extra appended suffix. Its complete remaining map is retained.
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
namespace B537PhaseFourThreeSevenThirteenNine

def PhaseFourFourResidual (X R : List Nat) : Prop :=
  ∃ A, X=10::12::8::5::A ∧ bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) ∧
    exitCarry A.reverse 1=0 ∧ Terminal16State A 3 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 0 1) 1 1
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 1).reverse 1) 4=R

theorem phase4_three_seven_thirteen_nine_four
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State X 4)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 1) 0 1
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1) 4=
      3::7::13::9::R) :
    PhaseFourFourResidual X R := by
  have hStart : AlignedPaddedState X (3::7::13::9::R) 1 1 1 1 4 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 1 1).reverse 1,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (7::13::9::R) 1 1 1 1 4 1 2
      hStart (by intro he; cases he) (by decide) (by decide)
  have hx14 : x≤14 := by
    have hBound := (terminal16_head_bounds X 4 hTerminal).2
    simpa only [hShape,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
  have hx10 : x=10 := by omega
  have hsOne : s=1 := by omega
  have hTen : Terminal16State (10::A) 4 := by
    simpa only [hShape,hx10] using hTerminal
  have hATerminal : Terminal16State A 6 :=
    terminal16_normal_step A 4 10 hTen (by decide) (by decide)
  have hAState : AlignedPaddedState A (7::13::9::R) 1 1 1 2 4 1 := by
    simpa only [hsOne] using hAfter
  obtain ⟨a,D,t,q,hShape2,_,ht,hq,hCell2,hAfter2⟩ :=
    aligned_padded_normal_step A (13::9::R) 1 1 1 2 4 1 5
      hAState (by intro he; cases he) (by decide) (by decide)
  have hCases2 : (a=12 ∧ t=0) ∨ (a=16 ∧ t=1) := by omega
  rcases hCases2 with ⟨ha12,htZero⟩ | ⟨ha16,htOne⟩
  · have hTwelve : Terminal16State (12::D) 6 := by
      simpa only [hShape2,ha12] using hATerminal
    have hDTerminal : Terminal16State D 6 :=
      terminal16_normal_step D 6 12 hTwelve (by decide) (by decide)
    have hDState : AlignedPaddedState D (13::9::R) 1 1 1 5 4 0 := by
      simpa only [htZero] using hAfter2
    obtain ⟨c,E,u,k3,hShape3,_,hu,hk3,hCell3,hAfter3⟩ :=
      aligned_padded_normal_step D (9::R) 1 1 1 5 4 0 8
        hDState (by intro he; cases he) (by decide) (by decide)
    have hLower3 : 6≤c+1 := by
      have hBound := (terminal16_head_bounds D 6 hDTerminal).1
      simpa only [hShape3,List.cons_append,List.headD_cons] using hBound
    have hc8 : c=8 := by omega
    have huZero : u=0 := by omega
    have hEight : Terminal16State (8::E) 6 := by
      simpa only [hShape3,hc8] using hDTerminal
    have hETerminal : Terminal16State E 2 :=
      terminal16_normal_step E 6 8 hEight (by decide) (by decide)
    have hEState : AlignedPaddedState E (9::R) 0 1 1 8 4 0 := by
      simpa only [huZero] using hAfter3
    obtain ⟨e,H,v,k4,hShape4,_,hv,hk4,hCell4,hAfter4⟩ :=
      aligned_padded_normal_step E R 0 1 1 8 4 0 1 hEState hR
        (by decide) (by decide)
    have hLower4 : 2≤e+1 := by
      have hBound := (terminal16_head_bounds E 2 hETerminal).1
      simpa only [hShape4,List.cons_append,List.headD_cons] using hBound
    have he5 : e=5 := by omega
    have hvZero : v=0 := by omega
    have hFive : Terminal16State (5::H) 2 := by
      simpa only [hShape4,he5] using hETerminal
    have hHTerminal : Terminal16State H 3 :=
      terminal16_normal_step H 2 5 hFive (by decide) (by decide)
    have hHr : exitCarry H.reverse 1=0 := by
      simpa only [hvZero] using hAfter4.source_reverse
    let G := N152CarrySeparation.NeutralRunInverse.aligned H 0 1
    have hG : bounded G := hAfter4.image_bounded
    have hWord : X=10::12::8::5::H := by
      rw [hShape,hx10,hShape2,ha12,hShape3,hc8,hShape4,he5]
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 1 1=2::5::17::10::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hHr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 1≤1 := exit_bound G.reverse 1 (by decide)
      (fun y hy => hG y (List.mem_reverse.mp hy))
    have hPort : exitCarry G.reverse 1=0 ∨ exitCarry G.reverse 1=1 := by omega
    have hFull :
        3::7::13::9::paddedScan G 1 1 (exitCarry G.reverse 1) 4=
          3::7::13::9::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,
          exitCarry,hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    have hCut1 := (List.cons.inj hFull).2
    have hCut2 := (List.cons.inj hCut1).2
    have hCut3 := (List.cons.inj hCut2).2
    have hCut4 := (List.cons.inj hCut3).2
    exact ⟨H,hWord,hAfter4.source_bounded,hG,hHr,hHTerminal,hCut4⟩
  · have hExcess : Terminal16State (16::D) 6 := by
      simpa only [hShape2,ha16] using hATerminal
    have hDr : exitCarry D.reverse 1=1 := by
      simpa only [htOne] using hAfter2.source_reverse
    exact False.elim (terminal16_excess_reverse_impossible
      D 6 hExcess hAfter2.source_bounded hDr)

#print axioms phase4_three_seven_thirteen_nine_four
end B537PhaseFourThreeSevenThirteenNine
end UniformCapLeftTailDynamics
