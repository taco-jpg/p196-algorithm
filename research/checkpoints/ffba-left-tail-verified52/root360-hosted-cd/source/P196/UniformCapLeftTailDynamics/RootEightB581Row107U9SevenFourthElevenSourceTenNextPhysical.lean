import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenFourthElevenSourceTenPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581DElevenSourceTenNextHeads

/-! Retain the complete original D record and specialize its source10 arm
to the two correlated phase47/49 heads. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFourteenThirtySmallOnePrefixInverse
open B581Row107U9SevenFourthElevenZeroOnePhysical
open B581Row107U9SevenFourthElevenSourceTenPhysical
open B581DElevenSourceTenNextHeads
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenFourthElevenSourceTenNextPhysical

structure U9SevenFourthElevenSourceTenNextOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenFourthElevenSourceTenOriginalData Q B
  late : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      U9SevenFourthElevenZeroOneCutData Q ∧
        (((Q 43).drop 4).headD 0=10 →
          DElevenSourceTenNextData ((Q 43).drop 4) ((Q 45).drop 4)
            ((Q 47).drop 3) ((Q 49).drop 3))
  heads : ∀ X : List Nat,
    Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ((Q 43).drop 3).headD 0=11 →
      exitCarry ((Q 45).drop 4).reverse 1=0 →
      exitCarry ((Q 47).drop 3).reverse 1=1 →
      ((Q 43).drop 4).headD 0=10 →
      ((Q 45).drop 4).headD 0=4 ∧
        ((((Q 47).drop 3).headD 0=15 ∧ ((Q 49).drop 3).headD 0=11) ∨
         (((Q 47).drop 3).headD 0=16 ∧ ((Q 49).drop 3).headD 0=12))

theorem closing_b581_row107_u9_seven_fourth_eleven_source_ten_next_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenFourthElevenSourceTenNextOriginalData Q B := by
  have hKeep := closing_b581_row107_u9_seven_fourth_eleven_source_ten_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hBoth : ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
        ((Q 43).drop 3).headD 0=11 →
        exitCarry ((Q 45).drop 4).reverse 1=0 →
        exitCarry ((Q 47).drop 3).reverse 1=1 →
        U9SevenFourthElevenZeroOneCutData Q ∧
          (((Q 43).drop 4).headD 0=10 →
            DElevenSourceTenNextData ((Q 43).drop 4) ((Q 45).drop 4)
              ((Q 47).drop 3) ((Q 49).drop 3)) := by
    intro X hThree hEleven hPZero hZOne
    have hOld := hKeep.2.2.late X hThree hEleven hPZero hZOne
    have hCut := hOld.1
    refine ⟨hCut,?_⟩
    intro hTen
    have hImage44 : bounded (aligned ((Q 43).drop 4) 1 0) := by
      simpa only [hCut.image44] using hCut.image44_bounded
    have hImage48 : bounded (aligned ((Q 47).drop 3) 0 1) := by
      simpa only [hCut.image48] using hCut.image48_bounded
    have hMap44 : paddedScan (aligned ((Q 43).drop 4) 1 0) 0 0
        (3+exitCarry (aligned ((Q 43).drop 4) 1 0).reverse 0) 8=
          (Q 45).drop 4++[16] := by
      simpa only [hCut.image44] using hCut.phase44_map
    have hMap48 : paddedScan (aligned ((Q 47).drop 3) 0 1) 1 0
        (8+exitCarry (aligned ((Q 47).drop 3) 0 1).reverse 0) 2=
          (Q 49).drop 3++[4] := by
      simpa only [hCut.image48] using hCut.phase48_map
    exact phase44_phase46_phase48_source_ten_next_heads
      ((Q 43).drop 4) ((Q 45).drop 4) ((Q 47).drop 3) ((Q 49).drop 3)
      hCut.source_bounded hCut.source45_bounded hCut.source47_bounded
      hCut.target49_bounded hImage44 hCut.image46_bounded hImage48
      hCut.source_state hCut.source45_state hCut.source47_state hCut.target49_state
      hTen hCut.source47_reverse hMap44 hCut.phase46_map hMap48
  refine ⟨hKeep.1,hKeep.2.1,
    { earlier := hKeep.2.2
      late := hBoth
      heads := ?_ }⟩
  intro X hThree hEleven hPZero hZOne hTen
  have hNew := (hBoth X hThree hEleven hPZero hZOne).2 hTen
  have hFour : ((Q 45).drop 4).headD 0=4 := by
    have hh := congrArg (fun W : List Nat => W.headD 0) hNew.middle_four
    simpa only [List.headD_cons] using hh
  refine ⟨hFour,?_⟩
  rcases hNew.actual_heads with hFirst|hSecond
  · exact Or.inl ⟨
      by simpa only [List.headD_cons] using
        congrArg (fun W : List Nat => W.headD 0) hFirst.1,
      by simpa only [List.headD_cons] using
        congrArg (fun W : List Nat => W.headD 0) hFirst.2⟩
  · exact Or.inr ⟨
      by simpa only [List.headD_cons] using
        congrArg (fun W : List Nat => W.headD 0) hSecond.1,
      by simpa only [List.headD_cons] using
        congrArg (fun W : List Nat => W.headD 0) hSecond.2⟩

#print axioms closing_b581_row107_u9_seven_fourth_eleven_source_ten_next_physical
end B581Row107U9SevenFourthElevenSourceTenNextPhysical
end UniformCapLeftTailDynamics
