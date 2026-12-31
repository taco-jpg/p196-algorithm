import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDHeadNineFollowingScanPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DHeadNinePhaseTwentyNineNine

/-! The SAME original head9 history retains phase29 heads6/8 and refines
the head9 arm to its complete nine-four word, ports, states and scans.
No new original caller hypothesis is introduced.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenDHeadNineFollowingScanPhysical
open B581DHeadNinePhaseTwentyNineNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDHeadNinePhaseTwentyNineNinePhysical

structure U9SevenDHeadNinePhaseTwentyNineNineCutData
    (Q : Nat → List Nat) : Prop where
  earlier : U9SevenDHeadNineFollowingScanCutData Q
  phase29_nine : ((Q 29).drop 9).headD 0=9 →
    PhaseTwentyNineNineData
      ((Q 29).drop 9)
      ((Q 31).drop 6).tail.tail
      ((Q 33).drop 6).tail.tail
      ((Q 35).drop 6).tail.tail
  remaining_cases :
    ((Q 29).drop 9).headD 0=6 ∨
      ((Q 29).drop 9).headD 0=8 ∨
      PhaseTwentyNineNineData
        ((Q 29).drop 9)
        ((Q 31).drop 6).tail.tail
        ((Q 33).drop 6).tail.tail
        ((Q 35).drop 6).tail.tail

structure U9SevenDHeadNinePhaseTwentyNineNineOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDHeadNineFollowingScanOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 37).drop 6).headD 0=9 →
      U9SevenDHeadNinePhaseTwentyNineNineCutData Q

theorem closing_b581_row107_u9_seven_d_head_nine_phase_twenty_nine_nine_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDHeadNinePhaseTwentyNineNineOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_head_nine_following_scan_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,{ earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hEleven hPZero hZOne hNine
  have hCut := hKeep.2.2.late X hThree hEleven hPZero hZOne hNine
  have hNineCut : ((Q 29).drop 9).headD 0=9 →
      PhaseTwentyNineNineData
        ((Q 29).drop 9)
        ((Q 31).drop 6).tail.tail
        ((Q 33).drop 6).tail.tail
        ((Q 35).drop 6).tail.tail := by
    intro hSourceNine
    exact phase29_nine_requires_second_four
      ((Q 29).drop 9)
      ((Q 31).drop 6).tail.tail
      ((Q 33).drop 6).tail.tail
      ((Q 35).drop 6).tail.tail
      hCut.earlier.phase30_cut hCut.following_cut hSourceNine
  refine { earlier := hCut, phase29_nine := hNineCut, remaining_cases := ?_ }
  rcases hCut.phase29_head_cases with hSix | hEight | hSourceNine
  · exact Or.inl hSix
  · exact Or.inr (Or.inl hEight)
  · exact Or.inr (Or.inr (hNineCut hSourceNine))

end B581Row107U9SevenDHeadNinePhaseTwentyNineNinePhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDHeadNinePhaseTwentyNineNinePhysical.closing_b581_row107_u9_seven_d_head_nine_phase_twenty_nine_nine_physical
