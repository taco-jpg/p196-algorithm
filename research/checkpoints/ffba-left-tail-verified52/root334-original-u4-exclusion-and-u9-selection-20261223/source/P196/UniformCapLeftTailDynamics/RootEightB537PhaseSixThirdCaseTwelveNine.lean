import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedTenBoundary
import P196.UniformCapLeftTailDynamics.RootEightLowZeroPositiveOuterTenExclusion

/-! The surviving third-case phase6 residual cannot emit16 next.
At targets[11,14] it forces source[12,9] and returns the exact
low/high1/1, terminal1, two-positive-image/zero-source cut.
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
namespace B537PhaseSixThirdCaseTwelveNine

def TwelveNineResidual (X R : List Nat) : Prop :=
  ∃ A, X=12::9::A ∧ bounded A ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) ∧
    exitCarry A.reverse 1=0 ∧
    exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0=1 ∧
    Terminal16State (A++[10,13]) 1 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 0 0 2=R

theorem phase6_third_case_eleven_fourteen
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hTerminal : Terminal16State (X++[10,13]) 4)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 0
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=
      11::14::R) : TwelveNineResidual X R := by
  have hStart : AlignedPaddedState X (11::14::R) 0 1 0 7 2 1 :=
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
  obtain ⟨x,D,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step X (14::R) 0 1 0 7 2 1 4
      hStart (by intro he; cases he) (by decide) (by decide)
  have hUpper : x≤14 := by
    have hBound := (terminal16_head_bounds (X++[10,13]) 4 hTerminal).2
    simpa only [hShape,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
  have hx12 : x=12 := by omega
  have hsZero : s=0 := by omega
  have hTwelve : Terminal16State (12::(D++[10,13])) 4 := by
    simpa only [hShape,hx12,List.cons_append] using hTerminal
  have hDTerminal : Terminal16State (D++[10,13]) 8 :=
    terminal16_normal_step (D++[10,13]) 4 12 hTwelve (by decide) (by decide)
  have hDState : AlignedPaddedState D (14::R) 1 1 0 4 2 0 := by
    simpa only [hsZero] using hAfter
  obtain ⟨d,A,t,hShape2,hd,ht,hA,hAr,hSource2,hCell2,
      hAImage,hImageReverse,hCut⟩ :=
    aligned_padded_ten_step D R 1 1 0 4 2 0 hDState hR
  have hLower : 8≤d+1 := by
    have hBound := (terminal16_head_bounds (D++[10,13]) 8 hDTerminal).1
    simpa only [hShape2,List.cons_append,List.headD_cons] using hBound
  have hd9 : d=9 := by omega
  have htZero : t=0 := by omega
  have hAReverse : exitCarry A.reverse 1=0 := by
    simpa only [htZero] using hAr
  have hImageA : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) := by
    simpa only [hd9,Nat.reduceAdd,Nat.reduceDiv] using hAImage
  have hImagePort : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0=1 := by
    simpa only [hd9,Nat.reduceAdd,Nat.reduceDiv] using hImageReverse
  have hMapA : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 0 0 2=R := by
    simpa only [hd9,Nat.reduceAdd,Nat.reduceDiv] using hCut
  have hNine : Terminal16State (9::(A++[10,13])) 8 := by
    simpa only [hShape2,hd9,List.cons_append] using hDTerminal
  have hATerminal : Terminal16State (A++[10,13]) 1 :=
    terminal16_normal_step (A++[10,13]) 8 9 hNine (by decide) (by decide)
  have hWord : X=12::9::A := by rw [hShape,hx12,hShape2,hd9]
  exact ⟨A,hWord,hA,hImageA,hAReverse,hImagePort,hATerminal,hMapA⟩

theorem phase6_third_case_sixteen_impossible
    (X R : List Nat) (hR : R≠[])
    (hX : bounded X)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned X 0 1))
    (hReverse : exitCarry X.reverse 1=1)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned X 0 1) 1 0
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned X 0 1).reverse 0) 2=
      16::R) : False := by
  exact LowZeroPositiveOuterTenExclusion.low_zero_positive_source_outer_one_ten_impossible
    X R 1 0 6 2 (by decide) (by decide) hR hX hImage hReverse hMap

#print axioms phase6_third_case_eleven_fourteen
#print axioms phase6_third_case_sixteen_impossible
end B537PhaseSixThirdCaseTwelveNine
end UniformCapLeftTailDynamics
