import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenDHeadTenPositiveZeroPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFourthElevenZeroOnePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DPositiveZeroFortyFiveSix
import P196.UniformCapLeftTailDynamics.RootEightB581DSixLateCoupling

/-! Attach the shared positive/zero head6 consequence to the SAME original
phase46/48 maps. The original caller and every existing branch guard remain
literal. Both complete original records and both new complete carriers remain.
SOURCE_ONLY_NOT_COMPILED. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenDHeadTenPositiveZeroPhysical
open B581Row107U9SevenFourthElevenZeroOnePhysical
open B581DPositiveZeroFortyFiveSix B581DSixLateCoupling
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenDPositiveZeroSixLatePhysical

structure U9SevenDPositiveZeroSixLateOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenDHeadTenPositiveZeroOriginalData Q B
  original_d : U9SevenFourthElevenZeroOneOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 43).drop 4).headD 0=11 →
      exitCarry ((Q 37).drop 6).tail.reverse 0=1 →
      exitCarry ((Q 39).drop 5).tail.reverse 1=0 →
      PositiveZeroFortyFiveSixData
        ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
        ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
        (((Q 40).drop 4).headD 0) ∧
      SixLateData ((Q 45).drop 4) ((Q 47).drop 3) ((Q 49).drop 3)

theorem closing_b581_row107_u9_seven_d_positive_zero_six_late_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenDPositiveZeroSixLateOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_d_head_ten_positive_zero_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hOriginal := closing_b581_row107_u9_seven_fourth_eleven_zero_one_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,
    { earlier := hKeep.2.2
      original_d := hOriginal.2.2
      late := ?_ }⟩
  intro X hThree hFourthEleven hPZero hZOne hSourceEleven hz hu
  have hEarly :=
    (hKeep.2.2.late X hThree hFourthEleven hPZero hZOne hSourceEleven).positive_zero hz hu
  have hSix := positive_zero_phase45_six
    ((Q 31).drop 6) ((Q 33).drop 6) ((Q 35).drop 6) ((Q 37).drop 6)
    ((Q 39).drop 5) ((Q 41).drop 5) ((Q 43).drop 4) ((Q 45).drop 4)
    (((Q 40).drop 4).headD 0) hEarly
  have hD := hOriginal.2.2.late X hThree hFourthEleven hPZero hZOne
  have h48B : bounded (aligned ((Q 47).drop 3) 0 1) := by
    rw [←hD.image48]
    exact hD.image48_bounded
  have h48 : paddedScan (aligned ((Q 47).drop 3) 0 1) 1 0
      (8+exitCarry (aligned ((Q 47).drop 3) 0 1).reverse 0) 2=
        (Q 49).drop 3++[4] := by
    rw [←hD.image48]
    exact hD.phase48_map
  have hLate := phase46_phase48_six_complete
    ((Q 45).drop 4) ((Q 47).drop 3) ((Q 49).drop 3)
    hD.source45_bounded hD.source47_bounded hD.target49_bounded
    hD.image46_bounded h48B hSix.phase45_head hD.phase46_map h48
  exact ⟨hSix,hLate⟩

end B581Row107U9SevenDPositiveZeroSixLatePhysical
end UniformCapLeftTailDynamics
#print axioms UniformCapLeftTailDynamics.B581Row107U9SevenDPositiveZeroSixLatePhysical.closing_b581_row107_u9_seven_d_positive_zero_six_late_physical
