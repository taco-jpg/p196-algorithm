import P196.UniformCapLeftTailDynamics.RootEightB581PhaseTwoTwelveTwelveTenSix
import P196.UniformCapLeftTailDynamics.RootEightB581PhaseFourSevenTwelveSevenFiveCut
import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! Phase2 and phase4 share the SAME actual Q1/Q3/Q5 and whole Q/B/n.
The two remaining source branches retain separate inlets and ports.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseSixteenTwentyPaddedTerminalStates
open PhaseOneThreeSameWordPredecessor PhaseThreeFiveSameWordPredecessor
open ClosingOpeningSameWordPredecessor
open B581PhaseTwoTwelveTwelveTenCut B581PhaseTwoTwelveTwelveTenSix
open B581PhaseFourSevenTwelveSevenFiveCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseTwoTwelveTwelveTenSixSameWord

def PhaseTwoTwelveTwelveTenSixData (X D : List Nat) : Prop :=
  (∃ A, X=13::16::7::0::A ∧ exitCarry A 0=0 ∧
    Terminal16State (A++[10]) 0 ∧
    AlignedPaddedState A (D++[16]) 0 0 0 0 8 0 ∧
    paddedScan (aligned A 0 0) 0 0
      (exitCarry (aligned A 0 0).reverse 0) 8=D++[16]) ∨
  (∃ A, X=13::16::7::4::A ∧ exitCarry A 0=0 ∧
    Terminal16State (A++[10]) 4 ∧
    AlignedPaddedState A (D++[16]) 0 0 0 0 8 1 ∧
    exitCarry (aligned A 0 0).reverse 0=1 ∧
    paddedScan (aligned A 0 0) 1 0 0 8=D++[16])

theorem closing_q3_twelve_twelve_ten_six_phase2_cut
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (D : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ3 : Q 3=12::12::10::6::D) :
    ClosingOpeningWholeState Q B n ∧
      PhaseTwoTwelveTwelveTenSixData (Q 1) D := by
  have hOne : OneThreeSameWordData Q := hWhole.1.1.2.2
  have hQ3Head : (Q 3).headD 0=12 := by
    simp only [hQ3,List.headD_cons]
  have hQ1Head : (Q 1).headD 0=13 := by
    rcases hOne.root_rows with ⟨_,_,hTen,_⟩ | ⟨_,hThirteen,_,_⟩
    · omega
    · exact hThirteen
  have hImage : bounded (aligned (Q 1) 1 0) := by
    simpa only [hOne.alignment] using hOne.two_bounded
  have hImageReverse : exitCarry (aligned (Q 1) 1 0).reverse 0=0 := by
    simpa only [hOne.alignment] using hOne.image_reverse
  have hExact : paddedScan (aligned (Q 1) 1 0) 0 0 4 8=
      12::12::10::6::(D++[16]) := by
    simpa only [hQ3,List.cons_append] using hOne.same_one_three_map
  obtain ⟨C,hCWord,hCState,hCMap,hCExact⟩ :=
    phase2_twelve_twelve_ten_complete_cut (Q 1) (6::(D++[16])) (by simp)
      hOne.one_bounded hImage hQ1Head hWhole.2.one_short_terminal
      hOne.one_reverse hImageReverse hExact
  have hCForward : exitCarry C 0=0 := by
    simpa only [hCWord,exitCarry,Nat.reduceAdd,Nat.reduceDiv]
      using hOne.one_forward
  have hCases := phase2_six_zero_four_complete_cut C D hCState hCMap hCExact
  refine ⟨hWhole,?_⟩
  unfold PhaseTwoTwelveTwelveTenSixData
  rcases hCases with ⟨A,hZero,hAState,hAMap,hAExact⟩ |
    ⟨A,hFour,hAState,hAMap,hAImageReverse,hAExact⟩
  · have hAForward : exitCarry A 0=0 := by
      simpa only [hZero,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hCForward
    exact Or.inl ⟨A,by simpa only [hZero] using hCWord,
      hAForward,hAState,hAMap,hAExact⟩
  · have hAForward : exitCarry A 0=0 := by
      simpa only [hFour,exitCarry,Nat.reduceAdd,Nat.reduceDiv] using hCForward
    exact Or.inr ⟨A,by simpa only [hFour] using hCWord,
      hAForward,hAState,hAMap,hAImageReverse,hAExact⟩

theorem closing_q5_seven_twelve_seven_five_phase2_cut
    (Q : Nat → List Nat) (B : List Nat) (n : Nat) (X : List Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hQ5 : Q 5=7::12::7::5::X) :
    ClosingOpeningWholeState Q B n ∧
      ∃ D, Q 3=12::12::10::6::D ∧ Terminal16State D 0 ∧
        AlignedPaddedState D (X++[10]) 0 1 1 4 4 0 ∧
        paddedScan (aligned D 0 1) 1 1
          (3+exitCarry (aligned D 0 1).reverse 1) 4=X++[10] ∧
        PhaseTwoTwelveTwelveTenSixData (Q 1) D := by
  have hThree : ThreeFiveSameWordData Q := hWhole.1.1.1.2.2
  obtain ⟨D,hQ3,hDState,hDMap,hDExact⟩ :=
    three_five_seven_twelve_seven_five_complete_cut Q X hThree hQ5
  have hEarlier :=
    closing_q3_twelve_twelve_ten_six_phase2_cut Q B n D hWhole hQ3
  exact ⟨hWhole,D,hQ3,hDState,hDMap,hDExact,hEarlier.2⟩

#print axioms closing_q3_twelve_twelve_ten_six_phase2_cut
#print axioms closing_q5_seven_twelve_seven_five_phase2_cut
end B581PhaseTwoTwelveTwelveTenSixSameWord
end UniformCapLeftTailDynamics
