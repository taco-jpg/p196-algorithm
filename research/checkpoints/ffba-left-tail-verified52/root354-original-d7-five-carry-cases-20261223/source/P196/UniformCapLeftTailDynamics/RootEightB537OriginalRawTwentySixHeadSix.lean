import P196.UniformCapLeftTailDynamics.RootEightB537SevenFirstLateExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537OriginalFirstLateForced
import P196.UniformCapLeftTailDynamics.RootEightB537ZeroEightSmallLateExclusion

/-! The original raw26 row forces its next source coefficient6.
All original parent guards are retained. The existing first-late result,
head7 raw composition and head8 exclusion are reused unchanged.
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
namespace B537OriginalRawTwentySixHeadSix

structure B537OriginalHeadSixData (Q : Nat → List Nat) (R29 : List Nat) : Prop where
  phase18 : B537OriginalPhase18TailData Q
  late : B537LateZeroData (Q 19) (Q 21) (Q 23) (Q 25)
  closing : B537FirstLateClosingData Q R29
  q19_reverse_zero : exitCarry ((Q 19).drop 9).reverse 0=0
  phase17_head_small : ((Q 17).drop 9).headD 0≤7
  source_terminal_four : Terminal16State ((Q 11).drop 10++[10,13]) 4
  source_head_six : ((Q 11).drop 10).headD 0=6

theorem closing_b537_original_raw_twenty_six_head_six
    (Q : Nat → List Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (B : List Nat) (n : Nat) (R29 : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (h29 : Q 29=highThreeTargetPrefix++R29)
    (hB9 : B.take 9=b537Prefix)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9]) :
    ClosingOpeningWholeState Q B n ∧
      B537OriginalPhase24Result Q B R29 ∧
      B537OriginalEndpointCoverage Q B ∧
      B537ZeroOriginalResidualData Q B ∧
      B537OriginalHeadSixData Q R29 := by
  obtain ⟨hWholeKeep,hEntrance,hCoverage,hZero⟩ :=
    closing_b537_original_zero_three_map_transport Q h B n R29 hWhole h29 hB9
  obtain ⟨_,_,hLate,hPort,hClosing⟩ :=
    closing_b537_original_first_late_forced Q h B n R29 hWhole h29 hB9
  have h18 := b537_original_phase18_tail_of_entrance Q B R29 hEntrance
  have hSmall := closing_b537_original_phase17_tail_head_le_seven
    Q h B n R29 hWhole h29 hB9
  have hTerminal : Terminal16State ((Q 11).drop 10++[10,13]) 4 := by
    rcases hZero.original_row_terminal with hFirst|hSecond
    · have hFirstPrefix : (Q 11).take 10=b537Q11ZeroFirstPrefix :=
        congrArg (fun row : EndpointRow => row.1) hFirst.1
      have hBad : b537Q11ZeroFirstPrefix=[9,11,10,8,13,10,3,7,12,9] :=
        hFirstPrefix.symm.trans hPrefix
      exact False.elim ((by decide :
        b537Q11ZeroFirstPrefix≠[9,11,10,8,13,10,3,7,12,9]) hBad)
    · exact hSecond.2
  have hHeadCases : ((Q 11).drop 10).headD 0=6 ∨
      ((Q 11).drop 10).headD 0=7 ∨ ((Q 11).drop 10).headD 0=8 := by
    have hCases := hZero.heads.2.2.2.2
    rcases hCases with h6|h7a|h7b|h8a|h8b
    · exact Or.inl h6.1
    · exact Or.inr (Or.inl h7a.1)
    · exact Or.inr (Or.inl h7b.1)
    · exact Or.inr (Or.inr h8a.1)
    · exact Or.inr (Or.inr h8b.1)
  have hSix : ((Q 11).drop 10).headD 0=6 := by
    rcases hHeadCases with hSix|hSeven|hEight
    · exact hSix
    · exact False.elim (b537_zero_seven_first_late_impossible Q B R29
        hZero h18 hLate hClosing hPort hTerminal hSmall hSeven)
    · exact False.elim (b537_zero_head_eight_small_phase17_impossible
        ((Q 11).drop 10) ((Q 13).drop 10) (B.drop 9) ((Q 17).drop 9)
        hZero.heads hZero.tail_maps hZero.tail_terminal hEight hSmall)
  exact ⟨hWholeKeep,hEntrance,hCoverage,hZero,
    { phase18 := h18
      late := hLate
      closing := hClosing
      q19_reverse_zero := hPort
      phase17_head_small := hSmall
      source_terminal_four := hTerminal
      source_head_six := hSix }⟩

#print axioms closing_b537_original_raw_twenty_six_head_six
end B537OriginalRawTwentySixHeadSix
end UniformCapLeftTailDynamics
