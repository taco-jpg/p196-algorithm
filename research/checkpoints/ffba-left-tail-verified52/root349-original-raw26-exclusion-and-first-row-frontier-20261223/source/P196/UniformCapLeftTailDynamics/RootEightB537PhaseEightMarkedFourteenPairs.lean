import P196.UniformCapLeftTailDynamics.RootEightLowOneZeroSourcePositiveImageStep
import P196.UniformCapLeftTailDynamics.RootEightTerminalSixteenExcessZero

/-! Exact phase8 source pairs at original Q9 residual[2,6] or[6,12].
The possible source16 after state6 remains a literal excess marker;
no natural state10 is assigned to that branch.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates TerminalSixteenExcessZero
open LowOneZeroSourcePositiveImageStep
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseEightMarkedFourteenPairs

def TwoSixSourceResidual (X R : List Nat) : Prop :=
  ∃ T, bounded T ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) ∧
    ((X=5::11::T ∧ exitCarry T.reverse 0=1 ∧
      Terminal16State (T++[10]) 5 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) 0 0
        (3+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 0).reverse 0) 8=R) ∨
     (X=5::16::T ∧ exitCarry T.reverse 0=0 ∧
      Terminal16State (16::(T++[10])) 6 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) 1 0
        (2+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 0).reverse 0) 8=R))

def SixTwelveSourceResidual (X R : List Nat) : Prop :=
  ∃ T, bounded T ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) ∧
    ((X=7::12::T ∧ exitCarry T.reverse 0=1 ∧
      Terminal16State (T++[10]) 4 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) 0 0
        (5+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 0).reverse 0) 8=R) ∨
     (X=7::17::T ∧ exitCarry T.reverse 0=0 ∧
      Terminal16State (T++[10]) 9 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned T 1 0) 1 0
        (4+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 1 0).reverse 0) 8=R))

theorem phase8_marked_fourteen_two_six
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 0))
    (hReverse : exitCarry X.reverse 0=0)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0).reverse 0=1)
    (hTerminal : Terminal16State (14::(X++[10])) 4)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0) 0 0 0 8=2::6::R) :
    TwoSixSourceResidual X R := by
  obtain ⟨x,A,s,hShape,hx,hs,hA,hAImage,hAr,hCell,hCut⟩ :=
    low_one_zero_source_positive_image_step X (6::R) 0 8 2
      (by decide) (by decide) (by decide) hX hImage hReverse hImageReverse hMap
  have hx5 : x=5 := by omega
  have hsOne : s=1 := by omega
  have hAReverse : exitCarry A.reverse 0=1 := by simpa only [hsOne] using hAr
  have hMarked : Terminal16State (14::5::(A++[10])) 4 := by
    simpa only [hShape,hx5,List.cons_append] using hTerminal
  have hATerminal : Terminal16State (A++[10]) 6 :=
    terminal16_excess_low_including_zero_step (A++[10]) 4 5 (by decide) hMarked
  have hAState : AlignedPaddedState A (6::R) 0 0 0 3 8 1 :=
    { source_bounded := hA
      image_bounded := hAImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hAReverse
      source_reverse_bit := by decide
      scan := ⟨1,2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0,
        by decide,by omega,hCut⟩ }
  obtain ⟨a,T,t,k,hShape2,_,ht,hk,hCell2,hAfter⟩ :=
    aligned_padded_normal_step A R 0 0 0 3 8 1 3
      hAState hR (by decide) (by decide)
  have hCases : (a=11 ∧ t=1) ∨ (a=16 ∧ t=0) := by omega
  rcases hCases with ⟨ha11,htOne⟩ | ⟨ha16,htZero⟩
  · have hTr : exitCarry T.reverse 0=1 := by simpa only [htOne] using hAfter.source_reverse
    have hEleven : Terminal16State (11::(T++[10])) 6 := by
      simpa only [hShape2,ha11,List.cons_append] using hATerminal
    have hTTerminal : Terminal16State (T++[10]) 5 :=
      terminal16_normal_step (T++[10]) 6 11 hEleven (by decide) (by decide)
    let G := N152CarrySeparation.NeutralRunInverse.aligned T 1 0
    have hG : bounded G := hAfter.image_bounded
    have hWord : X=5::11::T := by rw [hShape,hx5,hShape2,ha11]
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 1 0=12::3::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hTr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull :
        2::6::paddedScan G 0 0 (3+exitCarry G.reverse 0) 8=2::6::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact ⟨T,hAfter.source_bounded,hG,Or.inl
      ⟨hWord,hTr,hTTerminal,(List.cons.inj (List.cons.inj hFull).2).2⟩⟩
  · have hTr : exitCarry T.reverse 0=0 := by simpa only [htZero] using hAfter.source_reverse
    have hTMarked : Terminal16State (16::(T++[10])) 6 := by
      simpa only [hShape2,ha16,List.cons_append] using hATerminal
    let G := N152CarrySeparation.NeutralRunInverse.aligned T 1 0
    have hG : bounded G := hAfter.image_bounded
    have hWord : X=5::16::T := by rw [hShape,hx5,hShape2,ha16]
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 1 0=12::12::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hTr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull :
        2::6::paddedScan G 1 0 (2+exitCarry G.reverse 0) 8=2::6::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact ⟨T,hAfter.source_bounded,hG,Or.inr
      ⟨hWord,hTr,hTMarked,(List.cons.inj (List.cons.inj hFull).2).2⟩⟩

theorem phase8_marked_fourteen_six_twelve
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 1 0))
    (hReverse : exitCarry X.reverse 0=0)
    (hImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0).reverse 0=1)
    (hTerminal : Terminal16State (14::(X++[10])) 4)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 1 0) 0 0 0 8=6::12::R) :
    SixTwelveSourceResidual X R := by
  obtain ⟨x,A,s,hShape,hx,hs,hA,hAImage,hAr,hCell,hCut⟩ :=
    low_one_zero_source_positive_image_step X (12::R) 0 8 6
      (by decide) (by decide) (by decide) hX hImage hReverse hImageReverse hMap
  have hx7 : x=7 := by omega
  have hsOne : s=1 := by omega
  have hAReverse : exitCarry A.reverse 0=1 := by simpa only [hsOne] using hAr
  have hMarked : Terminal16State (14::7::(A++[10])) 4 := by
    simpa only [hShape,hx7,List.cons_append] using hTerminal
  have hATerminal : Terminal16State (A++[10]) 8 :=
    terminal16_excess_low_including_zero_step (A++[10]) 4 7 (by decide) hMarked
  have hAState : AlignedPaddedState A (12::R) 0 0 0 7 8 1 :=
    { source_bounded := hA
      image_bounded := hAImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hAReverse
      source_reverse_bit := by decide
      scan := ⟨1,6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 0 0).reverse 0,
        by decide,by omega,hCut⟩ }
  obtain ⟨a,T,t,k,hShape2,_,ht,hk,hCell2,hAfter⟩ :=
    aligned_padded_normal_step A R 0 0 0 7 8 1 5
      hAState hR (by decide) (by decide)
  have hCases : (a=12 ∧ t=1) ∨ (a=17 ∧ t=0) := by omega
  rcases hCases with ⟨ha12,htOne⟩ | ⟨ha17,htZero⟩
  · have hTr : exitCarry T.reverse 0=1 := by simpa only [htOne] using hAfter.source_reverse
    have hTwelve : Terminal16State (12::(T++[10])) 8 := by
      simpa only [hShape2,ha12,List.cons_append] using hATerminal
    have hTTerminal : Terminal16State (T++[10]) 4 :=
      terminal16_normal_step (T++[10]) 8 12 hTwelve (by decide) (by decide)
    let G := N152CarrySeparation.NeutralRunInverse.aligned T 1 0
    have hG : bounded G := hAfter.image_bounded
    have hWord : X=7::12::T := by rw [hShape,hx7,hShape2,ha12]
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 1 0=16::5::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hTr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull :
        6::12::paddedScan G 0 0 (5+exitCarry G.reverse 0) 8=6::12::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact ⟨T,hAfter.source_bounded,hG,Or.inl
      ⟨hWord,hTr,hTTerminal,(List.cons.inj (List.cons.inj hFull).2).2⟩⟩
  · have hTr : exitCarry T.reverse 0=0 := by simpa only [htZero] using hAfter.source_reverse
    have hSeventeen : Terminal16State (17::(T++[10])) 8 := by
      simpa only [hShape2,ha17,List.cons_append] using hATerminal
    have hTTerminal : Terminal16State (T++[10]) 9 :=
      terminal16_normal_step (T++[10]) 8 17 hSeventeen (by decide) (by decide)
    let G := N152CarrySeparation.NeutralRunInverse.aligned T 1 0
    have hG : bounded G := hAfter.image_bounded
    have hWord : X=7::17::T := by rw [hShape,hx7,hShape2,ha17]
    have hAlign :
        N152CarrySeparation.NeutralRunInverse.aligned X 1 0=16::14::G := by
      simp only [hWord,aligned_cons,List.reverse_cons,exit_append,exitCarry,
        hTr,G,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod]
    have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
      (fun a ha => hG a (List.mem_reverse.mp ha))
    have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
    have hFull :
        6::12::paddedScan G 1 0 (4+exitCarry G.reverse 0) 8=6::12::R := by
      rcases hPort with hPort | hPort
      all_goals
        simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
          hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
    exact ⟨T,hAfter.source_bounded,hG,Or.inr
      ⟨hWord,hTr,hTTerminal,(List.cons.inj (List.cons.inj hFull).2).2⟩⟩

#print axioms phase8_marked_fourteen_two_six
#print axioms phase8_marked_fourteen_six_twelve
end B537PhaseEightMarkedFourteenPairs
end UniformCapLeftTailDynamics
