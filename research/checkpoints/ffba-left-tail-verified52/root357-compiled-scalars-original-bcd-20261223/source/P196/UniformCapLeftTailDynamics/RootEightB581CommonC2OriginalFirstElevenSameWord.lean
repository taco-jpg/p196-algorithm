import P196.UniformCapLeftTailDynamics.RootEightB581CommonC2FirstElevenSameWord
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourSixC2FifteenFiveSixExclusion

/-! Separate the two original c2 eleventh coefficients on the SAME whole
parent. The d6 arm retains the complete ten-v10 record. The d2 arm retains
the complete fifteen-w5 record and its SAME K=6::5::T, V=6::W cut.
Every original common record and the prior C2PhaseFourSixResidual are
returned unchanged. No Q9 four-thirteen or H0 guard is introduced.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates ClosingOpeningSameWordPredecessor
open B581CommonCoupledSameWord B581CommonPhaseTwoZeroSameWord
open B581CommonPhaseTwoSourceTwoSameWord B581PhaseFourTenStem
open B581CommonC2FirstElevenSameWord
open B581PhaseFourSixC2FifteenFiveCut B581PhaseFourSixC2FifteenFiveSixExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581CommonC2OriginalFirstElevenSameWord

def C2OriginalPhaseFourSixResidual
    (Q : Nat → List Nat) (R : List Nat) (d : Nat) : Prop :=
  (d=6 ∧ ∃ K V,
    Q 5=7::12::7::5::3::10::9::10::K ∧
    Q 3=12::12::10::6::4::10::8::10::V ∧
    Terminal16State (K++[10,13]) 1 ∧
    AlignedPaddedState K (5::5::d::(R++[4])) 1 1 0 2 2 1 ∧
    paddedScan (aligned K 1 1) 0 0
      (2+exitCarry (aligned K 1 1).reverse 0) 2=5::5::d::(R++[4]) ∧
    Terminal16State V 8 ∧ PhaseFourTenStemMap V K 1 1) ∨
  (d=2 ∧ ∃ K V,
    Q 5=7::12::7::5::3::15::9::5::K ∧
    Q 3=12::12::10::6::4::12::11::10::V ∧
    Terminal16State (K++[10,13]) 1 ∧
    AlignedPaddedState K (5::5::d::(R++[4])) 0 1 0 2 2 0 ∧
    paddedScan (aligned K 0 1) 1 0
      (1+exitCarry (aligned K 0 1).reverse 0) 2=5::5::d::(R++[4]) ∧
    Terminal16State V 7 ∧
    AlignedPaddedState V (K++[10]) 1 1 1 1 4 0 ∧
    paddedScan (aligned V 1 1) 0 1
      (1+exitCarry (aligned V 1 1).reverse 1) 4=K++[10] ∧
    C2FifteenFivePrefixData V K R d)

theorem closing_q7_c2_original_first_eleven_cases
    (Q : Nat → List Nat) (B : List Nat) (n d : Nat)
    (hd : d=2 ∨ d=6)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ7Eleven : (Q 7).take 11=[8,11,10,7,8,8,1,2,5,5,d]) :
    ClosingOpeningWholeState Q B n ∧
      B581CommonCoupledResidual Q 2 ∧
      B581CommonPhaseTwoZeroResidual Q 2 ∧
      B581CommonPhaseTwoSourceTwoResidual Q 2 ∧
      C2PhaseFourSixResidual Q ((Q 7).drop 11) d ∧
      C2OriginalPhaseFourSixResidual Q ((Q 7).drop 11) d := by
  obtain ⟨hOldWhole,hCommon,hZero,hSourceTwo,hCases⟩ :=
    closing_q7_c2_first_eleven_cases Q B n d hd hWhole hQ7Eleven
  have hOriginalCases := hCases
  refine ⟨hWhole,hCommon,hZero,hSourceTwo,hOriginalCases,?_⟩
  rcases hCases with
      ⟨hSix,K,V,hQ5,hQ3,hKState,hKData,hKMap,hVState,hVMap⟩ |
      ⟨K,V,hQ5,hQ3,hKState,hKData,hKMap,hVState,hVData,hVMap⟩
  · exact Or.inl ⟨hSix,K,V,hQ5,hQ3,hKState,hKData,hKMap,hVState,hVMap⟩
  · rcases hd with hTwo | hSix
    · have hCut : C2FifteenFivePrefixData V K ((Q 7).drop 11) d :=
        phase4_phase6_c2_fifteen_five_complete_cut
          V K ((Q 7).drop 11) d hVState hVData hVMap hKState hKData hKMap
      exact Or.inr ⟨hTwo,K,V,hQ5,hQ3,hKState,hKData,hKMap,
        hVState,hVData,hVMap,hCut⟩
    · exact False.elim (phase4_phase6_c2_fifteen_five_six_impossible
        V K ((Q 7).drop 11) hVState hVData hVMap hKState
        (by simpa only [hSix] using hKData)
        (by simpa only [hSix] using hKMap))

#print axioms closing_q7_c2_original_first_eleven_cases
end B581CommonC2OriginalFirstElevenSameWord
end UniformCapLeftTailDynamics
