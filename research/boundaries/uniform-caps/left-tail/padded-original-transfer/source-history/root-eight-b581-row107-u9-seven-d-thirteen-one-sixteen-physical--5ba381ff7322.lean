import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDPositiveZeroSixLatePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DThirteenOneFiftyThreeSixteen

/-! Attach the beta1 / positive phase41 port consequence to the SAME
original carrier. All original caller and late guards are retained. The
extra P35-second13 / beta1 / phase41-positive clauses only select this
conditional branch; the full prior original record remains.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFortyThreeSevenEightLeadingSources
open B581Row107U9SevenDPositiveZeroSixLatePhysical
open B581DPositiveZeroFortyFiveSix B581DThirteenOneFortyFiveCut
open B581DThirteenOneFortyNineCut B581DThirteenOneFiftyThreeSixteen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDThirteenOneSixteenPhysical

structure U9SevenDThirteenOneSixteenOriginalData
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
      ((Q 35).drop 6).tail.headD 0=13 →
      exitCarry ((Q 35).drop 6).tail.tail.reverse 1=1 →
      exitCarry ((Q 41).drop 5).tail.reverse 1=1 →
      ThirteenOneFortyNineData
        ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
        ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
        ((Q 47).drop 3) ((Q 49).drop 3) (((Q 40).drop 4).headD 0) ∧
      NineZeroLeadingSixteenData Q ((Q 45).drop 4) ((Q 47).drop 3) ((Q 49).drop 3)

theorem closing_b581_row107_u9_seven_d_thirteen_one_sixteen_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDThirteenOneSixteenOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_positive_zero_six_late_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,{ earlier := hKeep.2.2, late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hSourceEleven hz hu hThirteen hBetaOne hOne
  have hSame := hKeep.2.2.late
    X hThree hFourthEleven hPZero hZOne hSourceEleven hz hu
  have hThirteenData := phase35_thirteen_phase45_six
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0) hSame.1.earlier hThirteen
  have hFortyOne := phase35_thirteen_one_phase41
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0) hThirteenData hBetaOne
  have hFortyFive := phase35_thirteen_one_positive_phase45
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0) hFortyOne hOne
  have hFortyNine := phase35_thirteen_one_positive_phase49
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    ((Q 47).drop 3) ((Q 49).drop 3) (((Q 40).drop 4).headD 0)
    hFortyFive hSame.2
  have hRem := hKeep.2.2.original_d.earlier.earlier.remaining X hThree
  have hLeading : SevenEightLeadingTrace Q := hRem.1.1.1.2.1
  have hD := hKeep.2.2.original_d.late X hThree hFourthEleven hPZero hZOne
  have hSixteen := third_twelve_fourth_nine_zero_phase53_sixteen
    Q ((Q 45).drop 4) ((Q 47).drop 3) ((Q 49).drop 3)
    hFortyNine.late hLeading hD.word49
  exact ⟨hFortyNine,hSixteen⟩

end B581Row107U9SevenDThirteenOneSixteenPhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDThirteenOneSixteenPhysical.closing_b581_row107_u9_seven_d_thirteen_one_sixteen_physical
