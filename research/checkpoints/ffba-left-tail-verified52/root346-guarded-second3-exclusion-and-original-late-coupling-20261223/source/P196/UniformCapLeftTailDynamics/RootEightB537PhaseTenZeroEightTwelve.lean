import P196.UniformCapLeftTailDynamics.RootEightAlignedPaddedTenBoundary

/-! Exact phase10 terminal8/zero-source specialization of the
existing +10 boundary. The state8 lower bound removes source4;
source9 and the complete next zero-pad map remain.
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
namespace B537PhaseTenZeroEightTwelve

theorem phase10_zero_eight_twelve
    (K A : List Nat)
    (hK : bounded K)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned K 1 1))
    (hReverse : exitCarry K.reverse 1=0)
    (hTerminal : Terminal16State (K++[16,16]) 8)
    (hMap : paddedScan (N152CarrySeparation.NeutralRunInverse.aligned K 1 1) 0 1
      (2+exitCarry (N152CarrySeparation.NeutralRunInverse.aligned K 1 1).reverse 1) 4=
        12::(A++[10])) :
    ∃ U, K=9::U ∧ bounded U ∧
      bounded (N152CarrySeparation.NeutralRunInverse.aligned U 1 1) ∧
      exitCarry U.reverse 1=0 ∧ Terminal16State (U++[16,16]) 1 ∧
      exitCarry (N152CarrySeparation.NeutralRunInverse.aligned U 1 1).reverse 1=1 ∧
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned U 1 1) 0 1 0 4=
        A++[10] := by
  have hStart : AlignedPaddedState K (12::(A++[10])) 1 1 1 2 4 0 :=
    { source_bounded := hK
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨0,2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned K 1 1).reverse 1,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,U,s,hShape,hx,hs,hU,hUr,hSource,hCell,hUImage,hImagePort,hCut⟩ :=
    aligned_padded_ten_step K (A++[10]) 1 1 1 2 4 0 hStart (by simp)
  have hLower : 8≤x+1 := by
    have hh := (terminal16_head_bounds (K++[16,16]) 8 hTerminal).1
    simpa only [hShape,List.cons_append,List.headD_cons] using hh
  have hValues : x=9 ∧ s=0 := by omega
  have hLow : (x+1)/10=1 := by omega
  have hWord : K=9::U := by rw [hShape,hValues.1]
  have hLiteral : Terminal16State (9::(U++[16,16])) 8 := by
    simpa only [hWord,List.cons_append] using hTerminal
  have hUTerminal : Terminal16State (U++[16,16]) 1 :=
    terminal16_normal_step (U++[16,16]) 8 9 hLiteral (by decide) (by decide)
  exact ⟨U,hWord,hU,by simpa only [hLow] using hUImage,
    hUr.trans hValues.2,hUTerminal,by simpa only [hLow] using hImagePort,
    by simpa only [hLow] using hCut⟩

#print axioms phase10_zero_eight_twelve
end B537PhaseTenZeroEightTwelve
end UniformCapLeftTailDynamics
