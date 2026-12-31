import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFourthElevenZeroOnePhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DElevenSourceTenTailPort

/-! Retain the entire original D record and add the same-word source10
following-port restriction. The original outer inputs and nested D7/D
guards remain literal. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse
open B581Row107U9SevenFourthElevenZeroOnePhysical
open B581DElevenSourceTenTailPort
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenFourthElevenSourceTenPhysical

structure U9SevenFourthElevenSourceTenOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenFourthElevenZeroOneOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      U9SevenFourthElevenZeroOneCutData Q ∧
        (((Q 43).drop 4).headD 0=10 →
          exitCarry ((Q 43).drop 4).tail.reverse 0=0)

theorem closing_b581_row107_u9_seven_fourth_eleven_source_ten_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenFourthElevenSourceTenOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_fourth_eleven_zero_one_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  refine ⟨hKeep.1,hKeep.2.1,
    { earlier := hKeep.2.2
      late := ?_ }⟩
  intro X hThree hEleven hPZero hZOne
  have hCut := hKeep.2.2.late X hThree hEleven hPZero hZOne
  refine ⟨hCut,?_⟩
  intro hTen
  have hImage : bounded (aligned ((Q 43).drop 4) 1 0) := by
    simpa only [hCut.image44] using hCut.image44_bounded
  have hMap : paddedScan (aligned ((Q 43).drop 4) 1 0) 0 0
      (3+exitCarry (aligned ((Q 43).drop 4) 1 0).reverse 0) 8=
        (Q 45).drop 4++[16] := by
    simpa only [hCut.image44] using hCut.phase44_map
  exact phase44_phase46_state_eight_head_ten_tail_reverse_zero
    ((Q 43).drop 4) ((Q 45).drop 4) ((Q 47).drop 3)
    hCut.source_bounded hCut.source45_bounded hCut.source47_bounded
    hImage hCut.image46_bounded hCut.source_state hTen
    hCut.source47_reverse hMap hCut.phase46_map

#print axioms closing_b581_row107_u9_seven_fourth_eleven_source_ten_physical
end B581Row107U9SevenFourthElevenSourceTenPhysical
end UniformCapLeftTailDynamics
