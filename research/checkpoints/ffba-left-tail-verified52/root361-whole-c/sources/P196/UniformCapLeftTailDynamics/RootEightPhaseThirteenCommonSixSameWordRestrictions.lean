import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenCommonSixTerminalCut
import P196.UniformCapLeftTailDynamics.RootEightPhaseThirteenFifteenEndpointCompatibility

/-! The shared Q13 deficit restrictions on the SAME original whole Q/B/n.
The original parameter n is independent of every fixed prefix cut.
All conclusions retain the complete terminal suffix [4,10].
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseElevenThirteenSameWordPredecessor
open PhaseTwelveFourteenSameWordTerminalState
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace PhaseThirteenCommonSixSameWordRestrictions

structure Q13CommonSixTerminalData (Q : Nat → List Nat) : Prop where
  common_six :
    (Q 13).take 6=q13CommonSix →
      Terminal16State ((Q 13).drop 6++[4,10]) 10
  forbidden_eight :
    ¬Q13CommonSixForbiddenEight ((Q 13).take 8)
  row107 :
    (Q 13).take 10=q13B581Row107 →
      Terminal16State ((Q 13).drop 10++[4,10]) 3

theorem closing_q13_common_six_terminal_restrictions
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) :
    ClosingOpeningWholeState Q B n ∧ Q13CommonSixTerminalData Q := by
  have hEleven : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hParent : PhaseTwelveFourteenSameWordState Q B := hEleven.1.1
  have hTerminal : Terminal16State (Q 13++[4,10]) 2 := by
    rcases hParent with ⟨_,_,_,_,_,_,_,_,hTerminal,_⟩
    exact hTerminal
  have hSix :
      (Q 13).take 6=q13CommonSix →
        Terminal16State ((Q 13).drop 6++[4,10]) 10 := by
    intro hPrefix
    apply terminal16_q13_common_six_cut
    rw [←hPrefix,←List.append_assoc,List.take_append_drop]
    exact hTerminal
  have hEight : ¬Q13CommonSixForbiddenEight ((Q 13).take 8) := by
    intro hBad
    have hState :
        Terminal16State ((Q 13).take 8++((Q 13).drop 8++[4,10])) 2 := by
      simpa only [←List.append_assoc,List.take_append_drop] using hTerminal
    exact terminal16_q13_forbidden_eight ((Q 13).take 8)
      ((Q 13).drop 8++[4,10]) hBad hState
  have hTen :
      (Q 13).take 10=q13B581Row107 →
        Terminal16State ((Q 13).drop 10++[4,10]) 3 := by
    intro hPrefix
    apply terminal16_q13_row107_cut
    rw [←hPrefix,←List.append_assoc,List.take_append_drop]
    exact hTerminal
  exact ⟨hWhole,{ common_six:=hSix,forbidden_eight:=hEight,row107:=hTen }⟩

#print axioms closing_q13_common_six_terminal_restrictions
end PhaseThirteenCommonSixSameWordRestrictions
end UniformCapLeftTailDynamics
