import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTwoTwoElevenFifteenExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseSixThreeNineThirteen

/-! Couple the same phase2 and phase4 words to the complete phase6
residual. No transfer through the literal deficit2/state3 is assumed.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates B537PhaseTwoTenTwelveEightFive
open B537PhaseTwoTwoElevenFifteenExclusion B537PhaseSixThreeNineThirteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseFourSixSevenFourEight

theorem phase4_six_seven_four_eight_forces_four
    (W T R : List Nat) (c : Nat) (hc : c=4 ∨ c=8) (hR : R≠[])
    (hTwo : PhaseTwoFourCases W (T++[16]))
    (hT : bounded T)
    (hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 1))
    (hReverse : exitCarry T.reverse 1=0)
    (hTerminal : Terminal16State T 3)
    (hMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 1 1
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 1) 4=
      6::7::c::R) : c=4 := by
  have hStart : AlignedPaddedState T (6::7::c::R) 0 1 1 1 4 0 :=
    { source_bounded := hT
      image_bounded := hImage
      low_bit := by decide
      high_bit := by decide
      reflected_bit := by decide
      source_reverse := hReverse
      source_reverse_bit := by decide
      scan := ⟨1,exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 1,
        by decide,by omega,hMap⟩ }
  obtain ⟨x,A,s,k,hShape,_,hs,hk,hCell,hAfter⟩ :=
    aligned_padded_normal_step T (7::c::R) 0 1 1 1 4 0 5
      hStart (by intro he; cases he) (by decide) (by decide)
  have hCases : (x=2 ∧ s=1) ∨ (x=7 ∧ s=0) := by omega
  rcases hCases with ⟨hx2,hsOne⟩ | ⟨hx7,hsZero⟩
  · have hAState : AlignedPaddedState A (7::c::R) 0 1 1 5 4 1 := by
      simpa only [hsOne] using hAfter
    obtain ⟨a,D,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A (c::R) 0 1 1 5 4 1 2
        hAState (by intro he; cases he) (by decide) (by decide)
    have ha : a=11 ∨ a=15 := by omega
    have hWord : T=2::a::D := by rw [hShape,hx2,hShape2]
    exact False.elim
      (phase2_four_cases_two_eleven_fifteen_impossible W T D a ha hTwo hWord)
  · have hSeven : Terminal16State (7::A) 3 := by
      simpa only [hShape,hx7] using hTerminal
    have hATerminal : Terminal16State A 4 :=
      terminal16_normal_step A 3 7 hSeven (by decide) (by decide)
    have hAState : AlignedPaddedState A (7::c::R) 0 1 1 5 4 0 := by
      simpa only [hsZero] using hAfter
    obtain ⟨a,D,t,k2,hShape2,_,ht,hk2,hCell2,hAfter2⟩ :=
      aligned_padded_normal_step A (c::R) 0 1 1 5 4 0 2
        hAState (by intro he; cases he) (by decide) (by decide)
    have hLower : 4≤a+1 := by
      have hBound := (terminal16_head_bounds A 4 hATerminal).1
      simpa only [hShape2,List.cons_append,List.headD_cons] using hBound
    have ha5 : a=5 := by omega
    have htOne : t=1 := by omega
    have hFive : Terminal16State (5::D) 4 := by
      simpa only [hShape2,ha5] using hATerminal
    have hDTerminal : Terminal16State D 1 :=
      terminal16_normal_step D 4 5 hFive (by decide) (by decide)
    have hDState : AlignedPaddedState D (c::R) 0 1 1 2 4 1 := by
      simpa only [htOne] using hAfter2
    rcases hc with hc4 | hc8
    · exact hc4
    · have hDState8 : AlignedPaddedState D (8::R) 0 1 1 2 4 1 := by
        simpa only [hc8] using hDState
      obtain ⟨e,L,v,k3,hShape3,_,hv,hk3,hCell3,hAfter3⟩ :=
        aligned_padded_normal_step D R 0 1 1 2 4 1 6
          hDState8 hR (by decide) (by decide)
      have hUpper : e≤11 := by
        have hBound := (terminal16_head_bounds D 1 hDTerminal).2
        simpa only [hShape3,List.cons_append,List.headD_cons,Nat.reduceAdd] using hBound
      omega

theorem phase2_phase4_phase6_three_nine_thirteen_eight_impossible
    (W T A R : List Nat)
    (hTwo : PhaseTwoFourCases W (T++[16]))
    (hT : bounded T)
    (hTImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned T 0 1))
    (hTr : exitCarry T.reverse 1=0)
    (hTTerminal : Terminal16State T 3)
    (hMap4 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 1 1
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 1) 4=
      A++[10])
    (hA : bounded A)
    (hAImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned A 1 1))
    (hAr : exitCarry A.reverse 1=0)
    (hAImageReverse : exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 0=1)
    (hATerminal : Terminal16State (A++[10,13]) 1)
    (hMap6 : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 0 0 2=
      3::9::13::8::R) : False := by
  obtain ⟨L,hL,hLImage,hCases⟩ := phase6_three_nine_thirteen
    A (8::R) (by intro he; cases he) hA hAImage hAr hAImageReverse hATerminal hMap6
  rcases hCases with ⟨hWord,hLr,hLTerminal,hCut⟩ |
    ⟨hWord,hLr,hLTerminal,hCut⟩
  · exact terminal_two_zero_source_equal_eight_impossible
      L R hL hLImage hLr hLTerminal hCut
  · have hTarget : A++[10]=6::7::8::(L++[10]) := by
      simpa only [List.cons_append] using
        congrArg (fun xs : List Nat => xs++[10]) hWord
    have hRest : L++[10]≠[] := by
      intro hz
      have hLength := congrArg List.length hz
      simp only [List.length_append,List.length_cons,List.length_nil] at hLength
      omega
    have hBad := phase4_six_seven_four_eight_forces_four
      W T (L++[10]) 8 (Or.inr rfl) hRest hTwo hT hTImage hTr hTTerminal
      (hMap4.trans hTarget)
    omega

#print axioms phase4_six_seven_four_eight_forces_four
#print axioms phase2_phase4_phase6_three_nine_thirteen_eight_impossible
end B537PhaseFourSixSevenFourEight
end UniformCapLeftTailDynamics
