import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixPhaseSevenSameWord
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseSixThirteenTwelveSixteen
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseFourThreeSevenThirteenNine

/-! Keep the original raw26 whole parent and all downstream records,
then attach the SAME Q5[3,7,13,9] and Q3[10,12,8,5] restrictions.
The complete residual maps have distinct source/image ports.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThreeFiveSameWordPredecessor
open PhaseFiveSevenSameWordPredecessor PhaseSevenNineSameWordPredecessor
open B537Q9FourCellRigidity B537Q9RawTwentySixSixSameWord
open B537RawTwentySixSeventeenFifteenSameWord B537RawTwentySixPhaseSevenSameWord
open B537PhaseSixThirteenTwelveSixteen B537PhaseFourThreeSevenThirteenNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixPhaseThreeFiveSameWord

theorem closing_q7_thirteen_twelve_sixteen_phase5
    (Q : Nat → List Nat) (B : List Nat) (n z : Nat)
    (hz : z=3 ∨ z=8)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 7).take 5=[8,13,12,16,z]) :
    ClosingOpeningWholeState Q B n ∧
      PhaseSixFourResidual (Q 5) ((Q 7).drop 4++[4]) := by
  have hThree : PhaseThreeFiveWholeState Q B n := hWhole.1.1.1
  have hData := hThree.2.2
  have hSeven := hThree.1.1
  obtain ⟨U7,V7,a7,A7,hVWord7,hU7,hUne7,h7,hUr7,hUf7,h8,h8f7,
    hA7,hAne7,h6,ha7,hPrefix6,hResidual6,h6f,h6r,hQ6Bound,hRemaining7⟩ :=
      hSeven.2
  obtain ⟨U,V,a,A,b,C,hV,hQ7,hQ6,hQ5,hQ8,hFiveBound,hC,hCne,
    hAlign5,h5f,h5r,hRows,hCf,hAlignC,hMap,hRemaining5⟩ := hThree.1.2
  have hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1) := by
    simpa only [hAlign5] using hQ6Bound
  have hQ7Word : Q 7=8::13::12::16::z::(Q 7).drop 5 := by
    simpa only [hPrefix,List.cons_append,List.nil_append] using
      (List.take_append_drop 5 (Q 7)).symm
  have hQ7Padded : Q 7++[4]=8::13::12::16::z::((Q 7).drop 5++[4]) := by
    simpa only [List.cons_append] using
      congrArg (fun L : List Nat => L++[4]) hQ7Word
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1).reverse 0) 2=
      8::13::12::16::z::((Q 7).drop 5++[4]) := hMap.trans hQ7Padded
  have hRaw := phase6_thirteen_twelve_sixteen_four
    (Q 5) ((Q 7).drop 5++[4]) z hz hFiveBound hImage h5r
    hData.terminal_five hCut
  have hDrop4 : (Q 7).drop 4=z::(Q 7).drop 5 := by
    have hFixed := congrArg (fun L : List Nat => L.drop 4) hQ7Word
    simpa only [List.drop_succ_cons,List.drop_zero] using hFixed
  have hTarget : (Q 7).drop 4++[4]=z::((Q 7).drop 5++[4]) := by
    simpa only [List.cons_append] using
      congrArg (fun L : List Nat => L++[4]) hDrop4
  obtain ⟨T,hWord,hT,hTImage,hTr,hTImageReverse,hTTerminal,hTMap⟩ := hRaw
  exact ⟨hWhole,T,hWord,hT,hTImage,hTr,hTImageReverse,hTTerminal,
    hTMap.trans hTarget.symm⟩

theorem closing_q5_three_seven_thirteen_nine_phase3
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 5).take 4=[3,7,13,9]) :
    ClosingOpeningWholeState Q B n ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) := by
  have hThree : PhaseThreeFiveWholeState Q B n := hWhole.1.1.1
  have hData := hThree.2.2
  have hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1) := by
    simpa only [hData.alignment] using hData.four_bounded
  have hQ5Word : Q 5=3::7::13::9::(Q 5).drop 4 := by
    simpa only [hPrefix,List.cons_append,List.nil_append] using
      (List.take_append_drop 4 (Q 5)).symm
  have hQ5Padded : Q 5++[10]=3::7::13::9::((Q 5).drop 4++[10]) := by
    simpa only [List.cons_append] using
      congrArg (fun L : List Nat => L++[10]) hQ5Word
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1) 0 1
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 3) 1 1).reverse 1) 4=
      3::7::13::9::((Q 5).drop 4++[10]) :=
    hData.same_three_five_map.trans hQ5Padded
  have hRest : (Q 5).drop 4++[10]≠[] := by
    intro hz
    have hLength := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  have hRaw := phase4_three_seven_thirteen_nine_four
    (Q 3) ((Q 5).drop 4++[10]) hRest hData.three_bounded hImage
    hData.three_reverse hData.terminal_three hCut
  exact ⟨hWhole,hRaw⟩

theorem closing_q11_raw_twenty_six_phase3_phase5
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,8,13,10,3,7,12]) :
    ClosingOpeningWholeState Q B n ∧
      Q9FourCellResidual (Q 9) ((Q 11).drop 4) 6 ∧
      SixResidual (Q 9) ((Q 11).drop 9) ∧
      SeventeenFifteenResidual (Q 9) ((Q 11).drop 9) ∧
      RawTwentySixPhaseSevenResidual Q ∧
      PhaseSixFourResidual (Q 5) ((Q 7).drop 4++[4]) ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) := by
  have hOld := closing_q11_raw_twenty_six_phase7_cases Q B n hWhole hPrefix
  have hSaved := hOld.2.2.2.2
  obtain ⟨U,V,hV,hQ7,hVCases,hQ7Cases⟩ := hSaved
  have hPrefix5 : ∃ z, (z=3 ∨ z=8) ∧
      (Q 7).take 5=[8,13,12,16,z] := by
    rcases hQ7Cases with hThree | hEightThree | hEightSeven
    · refine ⟨3,Or.inl rfl,?_⟩
      have hTake := congrArg (fun L : List Nat => L.take 5) hThree
      simpa [List.take_take] using hTake
    · refine ⟨8,Or.inr rfl,?_⟩
      have hTake := congrArg (fun L : List Nat => L.take 5) hEightThree
      simpa [List.take_take] using hTake
    · refine ⟨8,Or.inr rfl,?_⟩
      have hTake := congrArg (fun L : List Nat => L.take 5) hEightSeven
      simpa [List.take_take] using hTake
  obtain ⟨z,hz,hFivePrefix⟩ := hPrefix5
  have hFive := (closing_q7_thirteen_twelve_sixteen_phase5
    Q B n z hz hWhole hFivePrefix).2
  have hFiveSaved := hFive
  obtain ⟨A,hWord,_,_,_,_,_,_⟩ := hFiveSaved
  have hQ5Prefix : (Q 5).take 4=[3,7,13,9] := by
    rw [hWord]
    rfl
  have hThree := (closing_q5_three_seven_thirteen_nine_phase3
    Q B n hWhole hQ5Prefix).2
  exact ⟨hWhole,hOld.2.1,hOld.2.2.1,hOld.2.2.2.1,hOld.2.2.2.2,hFive,hThree⟩

#print axioms closing_q7_thirteen_twelve_sixteen_phase5
#print axioms closing_q5_three_seven_thirteen_nine_phase3
#print axioms closing_q11_raw_twenty_six_phase3_phase5
end B537RawTwentySixPhaseThreeFiveSameWord
end UniformCapLeftTailDynamics
