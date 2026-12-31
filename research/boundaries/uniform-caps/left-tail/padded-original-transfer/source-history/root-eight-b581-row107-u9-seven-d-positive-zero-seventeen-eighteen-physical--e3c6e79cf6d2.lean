import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDPositiveZeroSixLatePhysical
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeThirdTwelveFourthNineZeroExclusion

/-! The entire retained original positive/zero late arm has actual phase49
reverse carry1 and phase53 third coefficient17 or18. The SAME complete
Leading/Sixty histories and full46/48 carrier are retained. No phase35
second13, beta, or phase41 following-zero condition is added.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFortyThreeSevenEightLeadingSources PhaseFortyThreeTwoSixty
open PhaseFortyThreeSevenSevenSixtyRefined PhaseFortyThreeThreeSixtySources
open B581DPositiveZeroFortyFiveSix B581DSixLateCoupling
open B581Row107U9SevenDPositiveZeroSixLatePhysical
open PhaseFortyThreeThirdTwelveFourthNineZeroExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDPositiveZeroSeventeenEighteenPhysical

structure U9SevenDPositiveZeroSeventeenEighteenCutData
    (Q : Nat → List Nat) : Prop where
  coupled : PositiveZeroFortyFiveSixData
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0)
  late : SixLateData ((Q 45).drop 4) ((Q 47).drop 3) ((Q 49).drop 3)
  leading : SevenEightLeadingTrace Q
  sixty : ThreeSixtySourceTrace Q
  trace56 : FiftySixSixtyTrace Q
  rows56 : FiftySixSixtyHeadRows Q
  word49 : Q 49=[7,8,12]++(Q 49).drop 3
  reverse49_one : exitCarry ((Q 49).drop 3).reverse 0=1
  phase53_cases : (Q 53).tail.tail.headD 0=17 ∨ (Q 53).tail.tail.headD 0=18

structure U9SevenDPositiveZeroSeventeenEighteenOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDPositiveZeroSixLateOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 43).drop 4).headD 0=11 →
      exitCarry ((Q 37).drop 6).tail.reverse 0=1 →
      exitCarry ((Q 39).drop 5).tail.reverse 1=0 →
      U9SevenDPositiveZeroSeventeenEighteenCutData Q

theorem closing_b581_row107_u9_seven_d_positive_zero_seventeen_eighteen_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDPositiveZeroSeventeenEighteenOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_positive_zero_six_late_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,{ earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hSourceEleven hz hu
  have hSame := hKeep.2.2.late
    X hThree hFourthEleven hPZero hZOne hSourceEleven hz hu
  have hD := hKeep.2.2.original_d.late X hThree hFourthEleven hPZero hZOne
  have hRem := hKeep.2.2.original_d.earlier.earlier.remaining X hThree
  have hLeading : SevenEightLeadingTrace Q := hRem.1.1.1.2.1
  have hRefined : SevenSevenSixtyRefined Q := hRem.1.1.1.1.1.1.2
  have hSixty : ThreeSixtySourceTrace Q := hRefined.2.2
  have hLater : FiftySixSixtyTrace Q := hRem.1.1.1.1.1.1.1.2.2.1
  have hHeads : FiftySixSixtyHeadRows Q := hRem.1.1.1.1.1.1.1.2.2.2.1
  have hPositive := third_twelve_fourth_ge_nine_reverse_one
    Q ((Q 49).drop 3) hLeading hSixty hLater hHeads hD.word49 hSame.2.phase49_bounds.1
  have hCases := phase53_third_seventeen_or_eighteen_of_fourth_ge_nine
    Q ((Q 49).drop 3) hLeading hSixty hLater hHeads hD.word49 hSame.2.phase49_bounds.1
  exact {
    coupled := hSame.1
    late := hSame.2
    leading := hLeading
    sixty := hSixty
    trace56 := hLater
    rows56 := hHeads
    word49 := hD.word49
    reverse49_one := hPositive
    phase53_cases := hCases }

end B581Row107U9SevenDPositiveZeroSeventeenEighteenPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDPositiveZeroSeventeenEighteenPhysical.closing_b581_row107_u9_seven_d_positive_zero_seventeen_eighteen_physical
