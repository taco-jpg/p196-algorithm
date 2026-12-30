import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixThirdCorrelatedPairs
import P196.UniformCapLeftTailDynamics.RootEightB537ThirdEightSixThirteenExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537Q11ZeroOriginalTransport

/-! Original-scope actual attachment of the8,6 first cuts and source13
exclusion. The next Q5 coefficient is12 or17, with the same natural
terminal10 suffix and every earlier coupled map preserved.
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
open B537RawTwentySixThirdCorrelatedPairs B537ThirdEightSixFirstCut
open B537ThirdEightSixThirteenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalRawTwentySixEightSixNext

theorem closing_b537_raw_twenty_six_eight_six_thirteen_impossible
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hThirteen : (Q 5).take 12=[3,7,13,9,8,10,7,12,9,8,6,13]) : False := by
  have hOriginal := closing_b537_original_zero_three_map_transport
    Q h B n R29 hWhole h29 hB9
  have hEndpoints := hOriginal.2.2.2
  have hCurrent := closing_q11_raw_twenty_six_third_correlated_pairs
    Q B n hWhole hPrefix hThird
  have hFromPrefix : Q 5=3::7::13::9::8::10::7::12::9::8::6::13::(Q 5).drop 12 := by
    simpa only [hThirteen,List.cons_append,List.nil_append] using
      (List.take_append_drop 12 (Q 5)).symm
  have hEleven : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,8,6] := by
    rw [hFromPrefix]
    rfl
  have hNext : ((Q 5).drop 11).headD 0=13 := by rw [hFromPrefix]; rfl
  obtain ⟨F,S,M,hQ5Word,hSWord,hQ9Word,hPairs⟩ := hCurrent.2.2.2.2.2
  obtain ⟨L,T,J,hL,hLImage,hT,hTImage,hJ,hTne,hBranches⟩ := hPairs
  rcases hBranches with
    ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
      hJImage,hJr,hJTerminal,hMapJ⟩ |
    ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
      hJImage,hJr,hJTerminal,hMapJ⟩ |
    ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
      hJImage,hJr,hJTerminal,hMapJ⟩
  · have hOther : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7] := by
      rw [hQ5Word,hFWord]
      rfl
    have hBad : (8 : Nat)=7 := by
      simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
        congrArg (fun xs : List Nat => (xs.drop 9).headD 0) (hEleven.symm.trans hOther)
    omega
  · have hDrop : (Q 5).drop 11=L := by rw [hQ5Word,hFWord]; rfl
    have hLHead : L.headD 0=13 := by simpa only [hDrop] using hNext
    exact third_eight_six_thirteen_zero_maps_impossible
      L T J ((Q 11).drop 10) ((Q 13).drop 10) (B.drop 9) ((Q 17).drop 9)
      hEndpoints.heads hEndpoints.tail_maps hLHead
      hL hLImage hLr hLTerminal hMapL
      hT hTImage hTr hTTerminal hMapT
      hJ hJImage hJr hJTerminal hMapJ
  · have hOther : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,8,9] := by
      rw [hQ5Word,hFWord]
      rfl
    have hBad : (6 : Nat)=9 := by
      simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
        congrArg (fun xs : List Nat => (xs.drop 10).headD 0) (hEleven.symm.trans hOther)
    omega

theorem closing_b537_raw_twenty_six_eight_six_next
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7])
    (hEightSix : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,8,6]) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧
      B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) ∧
      ThirdNineResidual Q ∧
      MarkedTwelveNineResidual ((Q 9).drop 8) ((Q 11).drop 10++[10]) ∧
      ThirdTenthPairData Q ∧
      Terminal16State ((Q 5).drop 11++[10,13]) 10 ∧
      ((Q 5).take 12=[3,7,13,9,8,10,7,12,9,8,6,12] ∨
        (Q 5).take 12=[3,7,13,9,8,10,7,12,9,8,6,17]) := by
  have hOriginal := closing_b537_original_zero_three_map_transport
    Q h B n R29 hWhole h29 hB9
  have hEndpoints := hOriginal.2.2.2
  have hCurrent := closing_q11_raw_twenty_six_third_correlated_pairs
    Q B n hWhole hPrefix hThird
  have hNew : Terminal16State ((Q 5).drop 11++[10,13]) 10 ∧
      ((Q 5).take 12=[3,7,13,9,8,10,7,12,9,8,6,12] ∨
        (Q 5).take 12=[3,7,13,9,8,10,7,12,9,8,6,17]) := by
    obtain ⟨F,S,M,hQ5Word,hSWord,hQ9Word,hPairs⟩ := hCurrent.2.2.2.2.2
    obtain ⟨L,T,J,hL,hLImage,hT,hTImage,hJ,hTne,hBranches⟩ := hPairs
    rcases hBranches with
      ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
        hJImage,hJr,hJTerminal,hMapJ⟩ |
      ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
        hJImage,hJr,hJTerminal,hMapJ⟩ |
      ⟨hFWord,hSShape,hMWord,hLr,hLTerminal,hMapL,hTr,hTTerminal,hMapT,
        hJImage,hJr,hJTerminal,hMapJ⟩
    · have hOther : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,7,7] := by
        rw [hQ5Word,hFWord]
        rfl
      have hBad : (8 : Nat)=7 := by
        simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
          congrArg (fun xs : List Nat => (xs.drop 9).headD 0) (hEightSix.symm.trans hOther)
      omega
    · have hDrop : (Q 5).drop 11=L := by rw [hQ5Word,hFWord]; rfl
      have hBounds : 6≤((Q 11).drop 10).headD 0 ∧
          ((Q 11).drop 10).headD 0≤8 := by
        have hCases := hEndpoints.heads.2.2.2.2
        rcases hCases with h6 | h7a | h7b | h8a | h8b <;> omega
      have hAppendHead :
          ((Q 11).drop 10++[10]).headD 0=((Q 11).drop 10).headD 0 := by
        cases hDrop11 : (Q 11).drop 10 with
        | nil => exact False.elim (hEndpoints.heads.1 hDrop11)
        | cons z W => rfl
      have hFirst := third_eight_six_first_cut L T J ((Q 11).drop 10++[10])
        hL hLImage hLr hLTerminal hMapL
        hT hTImage hTr hTTerminal hMapT
        hJ hJImage hJr hJTerminal hMapJ
        (by simpa only [hAppendHead] using hBounds.1)
        (by simpa only [hAppendHead] using hBounds.2)
      refine ⟨by simpa only [hDrop] using hFirst.1,?_⟩
      obtain ⟨A,D,K,hFirstCases⟩ := hFirst.2
      rcases hFirstCases with ⟨hTShape,hJShape,hDr,hHead,hLCases⟩ |
        ⟨hTShape,hJShape,hDr,hKr,hHead,hLCases⟩
      · rcases hLCases with ⟨hLShape,hAr⟩ | ⟨hLShape,hAr⟩
        · apply Or.inl
          rw [hQ5Word,hFWord,hLShape]
          rfl
        · apply Or.inr
          rw [hQ5Word,hFWord,hLShape]
          rfl
      · rcases hLCases with ⟨hLShape,hAr⟩ | ⟨hLShape,hAr⟩
        · have hThirteen : (Q 5).take 12=[3,7,13,9,8,10,7,12,9,8,6,13] := by
            rw [hQ5Word,hFWord,hLShape]
            rfl
          exact False.elim (closing_b537_raw_twenty_six_eight_six_thirteen_impossible
            Q h B n R29 hWhole h29 hB9 hPrefix hThird hThirteen)
        · apply Or.inr
          rw [hQ5Word,hFWord,hLShape]
          rfl
    · have hOther : (Q 5).take 11=[3,7,13,9,8,10,7,12,9,8,9] := by
        rw [hQ5Word,hFWord]
        rfl
      have hBad : (6 : Nat)=9 := by
        simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
          congrArg (fun xs : List Nat => (xs.drop 10).headD 0) (hEightSix.symm.trans hOther)
      omega
  exact ⟨hWhole,hOriginal.2.1,hOriginal.2.2.1,hEndpoints,
    hCurrent.2.1,hCurrent.2.2.1,hCurrent.2.2.2.1,hCurrent.2.2.2.2.1,
    hCurrent.2.2.2.2.2,hNew.1,hNew.2⟩

#print axioms closing_b537_raw_twenty_six_eight_six_thirteen_impossible
#print axioms closing_b537_raw_twenty_six_eight_six_next
end B537OriginalRawTwentySixEightSixNext
end UniformCapLeftTailDynamics
