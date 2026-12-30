import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedTenBoundary

/-! In raw26's third Q7 case the next original Q9 pair14,7 is
impossible. Pair9,13 forces Q7's next source pair11,14 or16,9,
preserving the literal excess14/state4 in the first branch.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates AlignedPaddedTenBoundary
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseEightThirdCasePairs

def ThirdTailPairResidual (X R : List Nat) : Prop :=
  ∃ L, bounded L ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned L 1 0) ∧
    exitCarry L.reverse 0=0 ∧
    exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned L 1 0).reverse 0=1 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 1 0) 0 0 0 8=R ∧
    ((X=11::14::L ∧ Terminal16State (14::(L++[10])) 4) ∨
      (X=16::9::L ∧ Terminal16State (L++[10]) 0))

theorem phase8_terminal_seven_nine_thirteen
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hReverse : exitCarry X.reverse 0=1)
    (hTerminal : Terminal16State (X++[10]) 7)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 1 0
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0) 8=
      9::13::R) : ThirdTailPairResidual X R := by
  have hStart : AlignedPaddedState X (9::13::R) 0 0 0 6 8 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (13::R) 0 0 0 6 8 1 3
      hStart (by intro he; cases he) (by decide) (by decide)
  have hCases : (x=11 ∧ s=1) ∨ (x=16 ∧ s=0) := by omega
  rcases hCases with ⟨hx11,hsOne⟩ | ⟨hx16,hsZero⟩
  · have hEleven : Terminal16State (11::(A++[10])) 7 := by
      simpa only [hShape,hx11,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[10]) 4 :=
      terminal16_normal_step (A++[10]) 7 11 hEleven (by decide) (by decide)
    have hAState : AlignedPaddedState A (13::R) 1 0 0 3 8 1 := by
      simpa only [hsOne] using hAfter
    obtain ⟨a,L,t,hShape2,ha,ht,hL,hLr,hSource2,hCell2,
        hLImage,hImageReverse,hCut⟩ :=
      aligned_padded_ten_step A R 1 0 0 3 8 1 hAState hR
    have ha14 : a=14 := by omega
    have htZero : t=0 := by omega
    have hLReverse : exitCarry L.reverse 0=0 := by
      simpa only [htZero] using hLr
    have hImageL : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned L 1 0) := by
      simpa only [ha14,Nat.reduceAdd,Nat.reduceDiv] using hLImage
    have hImagePort : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned L 1 0).reverse 0=1 := by
      simpa only [ha14,Nat.reduceAdd,Nat.reduceDiv] using hImageReverse
    have hMapL : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned L 1 0) 0 0 0 8=R := by
      simpa only [ha14,Nat.reduceAdd,Nat.reduceDiv] using hCut
    have hMarked : Terminal16State (14::(L++[10])) 4 := by
      simpa only [hShape2,ha14,List.cons_append] using hATerminal
    have hWord : X=11::14::L := by rw [hShape,hx11,hShape2,ha14]
    exact ⟨L,hL,hImageL,hLReverse,hImagePort,hMapL,Or.inl ⟨hWord,hMarked⟩⟩
  · have hSixteen : Terminal16State (16::(A++[10])) 7 := by
      simpa only [hShape,hx16,List.cons_append] using hTerminal
    have hATerminal : Terminal16State (A++[10]) 9 :=
      terminal16_normal_step (A++[10]) 7 16 hSixteen (by decide) (by decide)
    have hAState : AlignedPaddedState A (13::R) 1 0 0 3 8 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨a,L,t,hShape2,ha,ht,hL,hLr,hSource2,hCell2,
        hLImage,hImageReverse,hCut⟩ :=
      aligned_padded_ten_step A R 1 0 0 3 8 0 hAState hR
    have hLower : 9≤a+1 := by
      have hBound := (terminal16_head_bounds (A++[10]) 9 hATerminal).1
      simpa only [hShape2,List.cons_append,List.headD_cons] using hBound
    have ha9 : a=9 := by omega
    have htZero : t=0 := by omega
    have hLReverse : exitCarry L.reverse 0=0 := by
      simpa only [htZero] using hLr
    have hImageL : bounded
        (N152CarrySeparation.NeutralRunInverse.aligned L 1 0) := by
      simpa only [ha9,Nat.reduceAdd,Nat.reduceDiv] using hLImage
    have hImagePort : exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned L 1 0).reverse 0=1 := by
      simpa only [ha9,Nat.reduceAdd,Nat.reduceDiv] using hImageReverse
    have hMapL : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned L 1 0) 0 0 0 8=R := by
      simpa only [ha9,Nat.reduceAdd,Nat.reduceDiv] using hCut
    have hNine : Terminal16State (9::(L++[10])) 9 := by
      simpa only [hShape2,ha9,List.cons_append] using hATerminal
    have hLTerminal : Terminal16State (L++[10]) 0 :=
      terminal16_normal_step (L++[10]) 9 9 hNine (by decide) (by decide)
    have hWord : X=16::9::L := by rw [hShape,hx16,hShape2,ha9]
    exact ⟨L,hL,hImageL,hLReverse,hImagePort,hMapL,Or.inr ⟨hWord,hLTerminal⟩⟩

theorem phase8_terminal_seven_fourteen_seven_impossible
    (X R : List Nat)
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 0))
    (hReverse : exitCarry X.reverse 0=1)
    (hTerminal : Terminal16State (X++[10]) 7)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 0) 1 0
      (5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0) 8=
      14::7::R) : False := by
  have hStart : AlignedPaddedState X (14::7::R) 0 0 0 6 8 1 :=
    { source_bounded := hX
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,5+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 0).reverse 0,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (7::R) 0 0 0 6 8 1 8
      hStart (by intro he; cases he) (by decide) (by decide)
  have hUpper : x≤17 := by
    have hBound := (terminal16_head_bounds (X++[10]) 7 hTerminal).2
    simpa only [hShape,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
  have hx14 : x=14 := by omega
  have hsZero : s=0 := by omega
  have hAr : exitCarry A.reverse 0=0 := by
    simpa only [hsZero] using hAfter.source_reverse
  let G := N152CarrySeparation.NeutralRunInverse.aligned A 1 0
  have hG : bounded G := hAfter.image_bounded
  have hAlign :
      N152CarrySeparation.NeutralRunInverse.aligned X 0 0=8::G := by
    simp only [hShape,hx14,aligned_cons,hAr,G,Nat.reduceAdd,
      Nat.reduceDiv,Nat.reduceMod]
  have hBit : exitCarry G.reverse 0≤1 := exit_bound G.reverse 0 (by decide)
    (fun a ha => hG a (List.mem_reverse.mp ha))
  have hPort : exitCarry G.reverse 0=0 ∨ exitCarry G.reverse 0=1 := by omega
  have hFull :
      14::paddedScan G 0 0 (8+exitCarry G.reverse 0) 8=14::7::R := by
    rcases hPort with hPort | hPort
    all_goals
      simpa only [hAlign,padded_scan_cons,List.reverse_cons,exit_append,exitCarry,
        hPort,Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] using hMap
  have hCut := (List.cons.inj hFull).2
  cases hGShape : G with
  | nil =>
    have hHead := congrArg (fun xs : List Nat => xs.headD 0) hCut
    simp [hGShape,paddedScan,digits,exitCarry] at hHead
  | cons a D =>
    have hHead : a%10+(8+exitCarry (a::D).reverse 0)=7 := by
      have hEq := congrArg (fun xs : List Nat => xs.headD 0) hCut
      simpa only [hGShape,padded_scan_cons,Nat.add_zero,List.headD_cons] using hEq
    omega

#print axioms phase8_terminal_seven_nine_thirteen
#print axioms phase8_terminal_seven_fourteen_seven_impossible
end B537PhaseEightThirdCasePairs
end UniformCapLeftTailDynamics
