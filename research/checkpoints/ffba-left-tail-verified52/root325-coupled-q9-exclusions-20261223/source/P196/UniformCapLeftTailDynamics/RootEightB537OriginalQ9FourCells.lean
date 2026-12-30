import P196.UniformCapLeftTailDynamics.RootEightB537Q9FourCellSameWord
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalHeadSevenExclusion

/-! Attach the stronger actual Q9 predecessor to both original B537 rows.
The entire original Q/B/n packet, separate cuts, maps and ports remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open PhaseElevenThirteenEndpointCompatibility
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537OriginalEndpointRestriction B537Q11ZeroOriginalTransport
open PhaseEighteenPenultimate B537OriginalHeadSevenExclusion
open B537Q9FourCellRigidity B537Q9FourCellSameWord
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537OriginalQ9FourCells

theorem closing_b537_original_q9_four_cells
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧
      B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧
      PhaseSixteenEighteenTrace Q B ∧
      PhaseEighteenTwentyTrace Q
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 17) 1 1) ∧
      PhaseEighteenPenultimateData (Q 17) (Q 19) ∧
      (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow →
        ¬(((Q 11).drop 10).headD 0=7 ∧
          exitCarry ((Q 11).drop 10).tail.reverse 1=1)) ∧
      ((Q 17).drop 9).headD 0≠7 ∧
      ((PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow ∧
          Q9FourCellResidual (Q 9) ((Q 11).drop 4) 2) ∨
        (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroSecondRow ∧
          Q9FourCellResidual (Q 9) ((Q 11).drop 4) 6)) := by
  have hOld := closing_b537_original_zero_no_seven Q h B n R29 hWhole h29 hB9
  have hData := hOld.2.2.2.1
  have hNew :
      (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow ∧
        Q9FourCellResidual (Q 9) ((Q 11).drop 4) 2) ∨
      (PhaseElevenSourceEndpoint Q 10=b537Q11ZeroSecondRow ∧
        Q9FourCellResidual (Q 9) ((Q 11).drop 4) 6) := by
    rcases hData.original_row_terminal with ⟨hFirst,_⟩ | ⟨hSecond,_⟩
    · have hTake10 : (Q 11).take 10=b537Q11ZeroFirstRow.1 :=
        congrArg Prod.fst hFirst
      have hPrefix : (Q 11).take 4=[9,11,10,4] := by
        have hFour := congrArg (fun xs : List Nat => xs.take 4) hTake10
        simpa [List.take_take,b537Q11ZeroFirstRow] using hFour
      exact Or.inl ⟨hFirst,(closing_q11_nine_eleven_ten_four_cell
        Q B n 2 (Or.inl rfl) hWhole hPrefix).2⟩
    · have hTake10 : (Q 11).take 10=b537Q11ZeroSecondRow.1 :=
        congrArg Prod.fst hSecond
      have hPrefix : (Q 11).take 4=[9,11,10,8] := by
        have hFour := congrArg (fun xs : List Nat => xs.take 4) hTake10
        simpa [List.take_take,b537Q11ZeroSecondRow] using hFour
      exact Or.inr ⟨hSecond,(closing_q11_nine_eleven_ten_four_cell
        Q B n 6 (Or.inr rfl) hWhole hPrefix).2⟩
  exact ⟨hOld.1,hOld.2.1,hOld.2.2.1,hData,
    hOld.2.2.2.2.1,hOld.2.2.2.2.2.1,hOld.2.2.2.2.2.2.1,
    hOld.2.2.2.2.2.2.2.1,hOld.2.2.2.2.2.2.2.2,hNew⟩

#print axioms closing_b537_original_q9_four_cells
end B537OriginalQ9FourCells
end UniformCapLeftTailDynamics
