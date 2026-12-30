import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixThirdCorrelatedPairs
import P196.UniformCapLeftTailDynamics.RootEightB537ThirdResidualEightNineHeadFive
import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroOriginalTransport

/-! Exclude the phase5 residual8,9 branch in the original B537 scope.
The original ReturningLeftCap, phase29 entrance and B-prefix premises
supply the exact Q11 source/image endpoints through the existing adapter.
No prefix-only endpoint assertion is made.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseSixteenPrefix PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates CarryAnnotatedPrefixInverse
open PhaseElevenThirteenSameWordPredecessor
open PhaseElevenThirteenCarryAnnotatedPredecessor
open PhaseTwelveFourteenSameWordTerminalState
open PhaseElevenThirteenEndpointCompatibility
open PhaseThirteenFifteenEndpointCompatibility
open ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537Q11PositiveResidualSources B537OriginalEndpointRestriction
open B537Q11ZeroResidualSources B537Q11ZeroResidualTransport B537Q11ZeroTerminalTails
open B537Q11ZeroHeadScalar B537Q11ZeroOriginalTransport
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537RawTwentySixThirdCorrelatedPairs B537ThirdResidualEightNineHeadFive
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalRawTwentySixThirdTwoPairs

theorem closing_b537_raw_twenty_six_third_two_phase5_words
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7]) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧
      B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) ∧
      ThirdNineResidual Q ∧
      MarkedTwelveNineResidual ((Q 9).drop 8) ((Q 11).drop 10++[10]) ∧
      ThirdTenthPairData Q ∧
      ((Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7] ∨
        (Q 5).take 11=[3,7,13,9,8,10,7,12,9,8,6]) := by
  have hOriginal := closing_b537_original_zero_three_map_transport
    Q h B n R29 hWhole h29 hB9
  have hEndpoints := hOriginal.2.2.2
  have hCurrent := closing_q11_raw_twenty_six_third_correlated_pairs
    Q B n hWhole hPrefix hThird
  have hPairData := hCurrent.2.2.2.2.2
  have hTwo :
      (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7] ∨
      (Q 5).take 11=[3,7,13,9,8,10,7,12,9,8,6] := by
    obtain ⟨F,S,M,hQ5Word,hSWord,hQ9Word,hPairs⟩ := hPairData
    obtain ⟨L,T,J,hL,hLImage,hT,hTImage,hJ,hTne,hBranches⟩ := hPairs
    rcases hBranches with
      ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
        hJImage,hJr,hJTerminal,hMapJ⟩ |
      ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
        hJImage,hJr,hJTerminal,hMapJ⟩ |
      ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
        hJImage,hJr,hJTerminal,hMapJ⟩
    · apply Or.inl
      rw [hQ5Word,hFWord]
      rfl
    · apply Or.inr
      rw [hQ5Word,hFWord]
      rfl
    · have hFive := third_residual_eight_nine_target_head_five
        L T J ((Q 11).drop 10++[10]) hTne
        hL hLImage hLr hLTerminal hMapL
        hT hTImage hTr hTTerminal hMapT
        hJ hJImage hJr hJTerminal hMapJ
      have hLower : 6≤((Q 11).drop 10).headD 0 := by
        have hCases := hEndpoints.heads.2.2.2.2
        rcases hCases with h6 | h7a | h7b | h8a | h8b <;> omega
      have hNonempty := hEndpoints.heads.1
      cases hDrop : (Q 11).drop 10 with
      | nil => exact False.elim (hNonempty hDrop)
      | cons a A =>
        simp only [hDrop,List.cons_append,List.headD_cons] at hFive hLower
        omega
  exact ⟨hWhole,hOriginal.2.1,hOriginal.2.2.1,hEndpoints,
    hCurrent.2.1,hCurrent.2.2.1,hCurrent.2.2.2.1,hCurrent.2.2.2.2.1,
    hCurrent.2.2.2.2.2,hTwo⟩

#print axioms closing_b537_raw_twenty_six_third_two_phase5_words
end B537OriginalRawTwentySixThirdTwoPairs
end UniformCapLeftTailDynamics
