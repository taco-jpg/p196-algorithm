import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDThirteenOneSixteenPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DThirteenOneSixteenSixtyExclusion

/-! The original beta1 branch has actual phase41 following reverse port0.
The positive alternative contradicts the SAME complete phase50/52/54/56
history and accepted phase56--60 head row. The original caller and all
earlier records remain unchanged.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFortyThreeTwoSixty PhaseFortyThreeSevenSevenSixtyRefined
open PhaseFortyThreeThreeSixtySources
open B581Row107U9SevenDThirteenOneSixteenPhysical
open B581DThirteenOneSixteenSixtyExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDThirteenOnePhaseFortyOneZeroPhysical

structure U9SevenDThirteenOnePhaseFortyOneZeroOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDThirteenOneSixteenOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 43).drop 4).headD 0=11 →
      exitCarry ((Q 37).drop 6).tail.reverse 0=1 →
      exitCarry ((Q 39).drop 5).tail.reverse 1=0 →
      ((Q 35).drop 6).tail.headD 0=13 →
      exitCarry ((Q 35).drop 6).tail.tail.reverse 1=1 →
      exitCarry ((Q 41).drop 5).tail.reverse 1=0

theorem closing_b581_row107_u9_seven_d_thirteen_one_phase41_zero_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDThirteenOnePhaseFortyOneZeroOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_thirteen_one_sixteen_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,{ earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hSourceEleven hz hu hThirteen hBetaOne
  have hSame := hKeep.2.2.earlier.late
    X hThree hFourthEleven hPZero hZOne hSourceEleven hz hu
  have hdBit : exitCarry ((Q 41).drop 5).tail.reverse 1≤1 :=
    hSame.1.following41_bit
  by_cases hZero : exitCarry ((Q 41).drop 5).tail.reverse 1=0
  · exact hZero
  · have hOne : exitCarry ((Q 41).drop 5).tail.reverse 1=1 := by omega
    have hSixteen := hKeep.2.2.late
      X hThree hFourthEleven hPZero hZOne hSourceEleven hz hu hThirteen hBetaOne hOne
    have hRem := hKeep.2.2.earlier.original_d.earlier.earlier.remaining X hThree
    have hRefined : SevenSevenSixtyRefined Q := hRem.1.1.1.1.1.1.2
    have hSixty : ThreeSixtySourceTrace Q := hRefined.2.2
    have hLater : FiftySixSixtyTrace Q := hRem.1.1.1.1.1.1.1.2.2.1
    have hHeads : FiftySixSixtyHeadRows Q := hRem.1.1.1.1.1.1.1.2.2.2.1
    exact False.elim
      (third_twelve_fourth_nine_zero_sixty_impossible Q
        ((Q 45).drop 4) ((Q 47).drop 3) ((Q 49).drop 3)
        hSixteen.2 hSixty hLater hHeads)

end B581Row107U9SevenDThirteenOnePhaseFortyOneZeroPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDThirteenOnePhaseFortyOneZeroPhysical.closing_b581_row107_u9_seven_d_thirteen_one_phase41_zero_physical
