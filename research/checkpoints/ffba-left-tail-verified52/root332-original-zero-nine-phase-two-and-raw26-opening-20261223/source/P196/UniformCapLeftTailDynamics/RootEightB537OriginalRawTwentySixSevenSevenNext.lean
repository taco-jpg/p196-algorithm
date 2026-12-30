import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixThirdCorrelatedPairs
import P196.UniformCapLeftTailDynamics.RootEightB537ThirdSevenSevenFirstCut
import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroOriginalTransport
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNonfourPrefix

/-! Refine the retained original-scope raw26 phase5 ending7,7.
The whole parent, all earlier maps and exact original endpoint data remain.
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
open B537Q11ZeroHeadScalar B537Q11ZeroResidualSources B537Q11ZeroOriginalTransport
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537RawTwentySixThirdCorrelatedPairs B537ThirdSevenSevenFirstCut
open PhaseSevenNonfourPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalRawTwentySixSevenSevenNext

def SevenSevenNextWords (Q : Nat → List Nat) : Prop :=
  ((Q 5).take 12=[3,7,13,9,8,10,7,12,9,7,7,4] ∨
    (Q 5).take 12=[3,7,13,9,8,10,7,12,9,7,7,8]) ∧
  (Q 7).take 12=[8,13,12,16,8,9,7,11,14,5,11,13] ∧
  (Q 9).take 11=[15,13,10,12,17,15,9,13,2,6,11] ∧
  ((Q 11).drop 10).headD 0=6+exitCarry ((Q 9).drop 11).reverse 1

theorem closing_b537_raw_twenty_six_seven_seven_next
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hSeven : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7]) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧
      B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) ∧
      ThirdNineResidual Q ∧
      MarkedTwelveNineResidual ((Q 9).drop 8) ((Q 11).drop 10++[10]) ∧
      ThirdTenthPairData Q ∧ SevenSevenNextWords Q := by
  have hOriginal := closing_b537_original_zero_three_map_transport
    Q h B n R29 hWhole h29 hB9
  have hEndpoints := hOriginal.2.2.2
  have hCurrent := closing_q11_raw_twenty_six_third_correlated_pairs
    Q B n hWhole hPrefix hThird
  have hNine : (Q 7).take 9=[8,13,12,16,8,9,7,11,14] := by
    obtain ⟨F,S,M,hQ5Word,hQ7Prefix,hRest⟩ := hCurrent.2.2.2.1
    exact hQ7Prefix
  have hNew : SevenSevenNextWords Q := by
    obtain ⟨F,S,M,hQ5Word,hSWord,hQ9Word,hPairs⟩ := hCurrent.2.2.2.2.2
    obtain ⟨L,T,J,hL,hLImage,hT,hTImage,hJ,hTne,hBranches⟩ := hPairs
    rcases hBranches with
      ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
        hJImage,hJr,hJTerminal,hMapJ⟩ |
      ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
        hJImage,hJr,hJTerminal,hMapJ⟩ |
      ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
        hJImage,hJr,hJTerminal,hMapJ⟩
    · have hBounds : 6≤((Q 11).drop 10).headD 0 ∧
          ((Q 11).drop 10).headD 0≤8 := by
        have hCases := hEndpoints.heads.2.2.2.2
        rcases hCases with h6 | h7a | h7b | h8a | h8b <;> omega
      have hAppendHead :
          ((Q 11).drop 10++[10]).headD 0=((Q 11).drop 10).headD 0 := by
        cases hDrop : (Q 11).drop 10 with
        | nil => exact False.elim (hEndpoints.heads.1 hDrop)
        | cons x X => rfl
      obtain ⟨A,D,K,hTShape,hJShape,hDr,hHead,hLCases⟩ :=
        third_seven_seven_first_cut L T J ((Q 11).drop 10++[10])
          hL hLImage hLr hLTerminal hMapL
          hT hTImage hTr hTTerminal hMapT
          hJ hJImage hJr hJTerminal hMapJ
          (by simpa only [hAppendHead] using hBounds.1)
          (by simpa only [hAppendHead] using hBounds.2)
      have hFive :
          (Q 5).take 12=[3,7,13,9,8,10,7,12,9,7,7,4] ∨
          (Q 5).take 12=[3,7,13,9,8,10,7,12,9,7,7,8] := by
        rcases hLCases with ⟨hLShape,hAr⟩ | ⟨hLShape,hAr⟩
        · apply Or.inl
          rw [hQ5Word,hFWord,hLShape]
          rfl
        · apply Or.inr
          rw [hQ5Word,hFWord,hLShape]
          rfl
      have hQ7Word : Q 7=8::13::12::16::8::9::7::11::14::(Q 7).drop 9 := by
        simpa only [hNine,List.cons_append,List.nil_append] using
          (List.take_append_drop 9 (Q 7)).symm
      have hTail : (Q 7).tail=13::12::16::8::9::7::11::14::(Q 7).drop 9 := by
        rw [hQ7Word]
        rfl
      have hVWord : (Q 7).tail++[4]=13::12::16::8::9::7::11::14::5::11::13::D := by
        rw [hTail]
        simp only [List.cons_append]
        rw [←hSWord,hSShape,hTShape]
      have hQ7Head : 8::(Q 7).tail=Q 7 := by rw [hQ7Word]; rfl
      have hSevenRaw := phase7_prefix_nonfour
        (Q 7).tail ((Q 7).tail++[4]) [13,12,16,8,9,7,11,14,5,11] D 13
        rfl hVWord (by decide)
      have hSevenNext : (Q 7).take 12=[8,13,12,16,8,9,7,11,14,5,11,13] := by
        simpa only [hQ7Head,List.length_cons,List.length_nil,Nat.reduceAdd,
          List.cons_append,List.nil_append] using hSevenRaw
      have hNineNext : (Q 9).take 11=[15,13,10,12,17,15,9,13,2,6,11] := by
        rw [hQ9Word,hMWord,hJShape]
        rfl
      have hDropJ : (Q 9).drop 11=K := by rw [hQ9Word,hMWord,hJShape]; rfl
      exact ⟨hFive,hSevenNext,hNineNext,
        by simpa only [hAppendHead,hDropJ] using hHead⟩
    · have hOther : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,8,6] := by
        rw [hQ5Word,hFWord]
        rfl
      have hBad : (7 : Nat)=8 := by
        simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
          congrArg (fun xs : List Nat => (xs.drop 9).headD 0) (hSeven.symm.trans hOther)
      omega
    · have hOther : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,8,9] := by
        rw [hQ5Word,hFWord]
        rfl
      have hBad : (7 : Nat)=8 := by
        simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
          congrArg (fun xs : List Nat => (xs.drop 9).headD 0) (hSeven.symm.trans hOther)
      omega
  exact ⟨hWhole,hOriginal.2.1,hOriginal.2.2.1,hEndpoints,
    hCurrent.2.1,hCurrent.2.2.1,hCurrent.2.2.2.1,hCurrent.2.2.2.2.1,
    hCurrent.2.2.2.2.2,hNew⟩

#print axioms closing_b537_raw_twenty_six_seven_seven_next
end B537OriginalRawTwentySixSevenSevenNext
end UniformCapLeftTailDynamics
