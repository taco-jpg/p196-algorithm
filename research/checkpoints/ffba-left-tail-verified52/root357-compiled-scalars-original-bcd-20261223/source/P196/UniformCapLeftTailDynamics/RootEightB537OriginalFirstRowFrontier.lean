import P196.UniformCapLeftTailDynamics.RootEightB537OriginalRawTwentySixExclusion

/-! Retain the complete original B537 data after the raw26 exclusion.
Only the first zero endpoint remains, with literal source state7 and
physical next head6 or7. No new Q11/Q7/Q5 prefix guard is introduced.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open CarryAnnotatedPrefixInverse ClosingOpeningSameWordPredecessor
open PhaseTwentySixTwentyEightHighThreePrefixRows
open PhaseSixteenTwentyFourB537ForwardSources
open PhaseFifteenB537OriginalHighThreeEntrance
open B537OriginalEndpointRestriction B537Q11ZeroOriginalTransport
open B537Q11ZeroTerminalTails B537Q11ZeroResidualSources
open B537OriginalPhaseEighteenTail B537LateZeroCorrelation
open B537OriginalSixHeadLateClosing B537OriginalFirstLateForced
open B537SevenFirstLateExclusion B537ZeroEightSmallLateExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
open PhaseFourteenThirtySmallOnePrefixInverse PhaseSixteenTwentyPaddedTerminalStates
open B537OriginalRawTwentySixHeadSix B537SecondZeroSixNextTwelve
open B537CFourNinePhaseNineteen B537CFourNinePositivePorts B537LateFourSixFourTen
open PhaseElevenThirteenEndpointCompatibility B537OriginalRawTwentySixExclusion
namespace B537OriginalFirstRowFrontier

structure B537OriginalFirstRowData
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (R29 : List Nat) : Prop where
  whole : ClosingOpeningWholeState Q B n
  entrance : B537OriginalPhase24Result Q B R29
  coverage : B537OriginalEndpointCoverage Q B
  zero : B537ZeroOriginalResidualData Q B
  endpoint : PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow
  source_prefix : (Q 11).take 10=[9,11,10,4,3,10,17,12,11,14]
  source_terminal_seven : Terminal16State ((Q 11).drop 10++[10,13]) 7
  phase18 : B537OriginalPhase18TailData Q
  late : B537LateZeroData (Q 19) (Q 21) (Q 23) (Q 25)
  closing : B537FirstLateClosingData Q R29
  q19_reverse_zero : exitCarry ((Q 19).drop 9).reverse 0=0
  phase17_head_small : ((Q 17).drop 9).headD 0≤7
  source_head_cases :
    ((Q 11).drop 10).headD 0=6 ∨ ((Q 11).drop 10).headD 0=7

theorem closing_b537_original_first_row_frontier
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix) :
    B537OriginalFirstRowData Q B n R29 := by
  obtain ⟨hWholeKeep,hEntrance,hCoverage,hZero⟩ :=
    closing_b537_original_zero_three_map_transport Q h B n R29 hWhole h29 hB9
  have hFixed : PhaseElevenSourceEndpoint Q 10=b537Q11ZeroFirstRow ∧
      Terminal16State ((Q 11).drop 10++[10,13]) 7 := by
    rcases hZero.original_row_terminal with hFirst|hSecond
    · exact hFirst
    · have hRawPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9] :=
        congrArg (fun row : EndpointRow => row.1) hSecond.1
      exact False.elim (closing_b537_original_raw_twenty_six_impossible
        Q h B n R29 hWhole h29 hB9 hRawPrefix)
  have hPrefix : (Q 11).take 10=[9,11,10,4,3,10,17,12,11,14] :=
    congrArg (fun row : EndpointRow => row.1) hFixed.1
  obtain ⟨_,_,hLate,hPort,hClosing⟩ :=
    closing_b537_original_first_late_forced Q h B n R29 hWhole h29 hB9
  have h18 := b537_original_phase18_tail_of_entrance Q B R29 hEntrance
  have hSmall := closing_b537_original_phase17_tail_head_le_seven
    Q h B n R29 hWhole h29 hB9
  have hHeads : ((Q 11).drop 10).headD 0=6 ∨
      ((Q 11).drop 10).headD 0=7 := by
    rcases hZero.heads.2.2.2.2 with h6|h7a|h7b|h8a|h8b
    · exact Or.inl h6.1
    · exact Or.inr h7a.1
    · exact Or.inr h7b.1
    · exact False.elim (b537_zero_head_eight_small_phase17_impossible
        ((Q 11).drop 10) ((Q 13).drop 10) (B.drop 9) ((Q 17).drop 9)
        hZero.heads hZero.tail_maps hZero.tail_terminal h8a.1 hSmall)
    · exact False.elim (b537_zero_head_eight_small_phase17_impossible
        ((Q 11).drop 10) ((Q 13).drop 10) (B.drop 9) ((Q 17).drop 9)
        hZero.heads hZero.tail_maps hZero.tail_terminal h8b.1 hSmall)
  exact { whole := hWholeKeep
          entrance := hEntrance
          coverage := hCoverage
          zero := hZero
          endpoint := hFixed.1
          source_prefix := hPrefix
          source_terminal_seven := hFixed.2
          phase18 := h18
          late := hLate
          closing := hClosing
          q19_reverse_zero := hPort
          phase17_head_small := hSmall
          source_head_cases := hHeads }

#print axioms closing_b537_original_first_row_frontier
end B537OriginalFirstRowFrontier
end UniformCapLeftTailDynamics
