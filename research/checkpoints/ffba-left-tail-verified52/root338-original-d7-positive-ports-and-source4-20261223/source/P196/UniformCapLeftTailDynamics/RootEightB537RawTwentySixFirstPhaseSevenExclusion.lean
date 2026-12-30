import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixPhaseOneSameWord
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseFourSixSevenFourEight
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseEightFirstCaseEighth

/-! Exclude the first of the three original raw26 Q7 cases using
the SAME whole parent, complete phase2/4/6/8/10 maps and literal tails.
The other two Q7 cases remain open.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open B537Q9FourCellRigidity B537Q9RawTwentySixSixSameWord
open B537RawTwentySixSeventeenFifteenSameWord B537RawTwentySixPhaseSevenSameWord
open B537PhaseSixThirteenTwelveSixteen B537PhaseFourThreeSevenThirteenNine
open B537PhaseTwoTenTwelveEightFive B537RawTwentySixPhaseOneSameWord
open B537Q9RawTwentySixSeven B537Q9RawTwentySixSevenPairs
open B537PhaseFourSixSevenFourEight B537PhaseEightFirstCaseEighth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixFirstPhaseSevenExclusion

theorem closing_q11_raw_twenty_six_first_phase7_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,8,13,10,3,7,12])
    (hFirst : (Q 7).take 7=[8,13,12,16,3,9,13]) : False := by
  have hOld := closing_q11_raw_twenty_six_phase1_phase3_phase5
    Q B n hWhole hPrefix
  have hSeventeen := hOld.2.2.2.1
  obtain ⟨K,hQ9Word,hK,hKImage,hKr,hKTerminal,hMap10⟩ := hSeventeen
  have hKCases := phase10_raw_twenty_six_seven
    K ((Q 11).drop 9++[10]) hK hKImage hKr hKTerminal hMap10
  have hPairs := phase10_raw_twenty_six_seven_pairs
    K ((Q 11).drop 9++[10]) hKCases
  have hDrop9 : (Q 9).drop 6=K := by rw [hQ9Word]; rfl
  have hPhase7 := hOld.2.2.2.2.1
  obtain ⟨U,V,hV,hQ7,hVResidual,hQ7Cases⟩ := hPhase7
  have hVResidualK : B537PhaseEightSeventeenFifteen.SeventeenFifteenVResidual
      V (K++[16]) := by
    simpa only [hDrop9] using hVResidual
  have hFirstU : (8::U).take 7=[8,13,12,16,3,9,13] := by
    simpa only [hQ7] using hFirst
  have hEightU := phase7_first_raw_twenty_six_case_eighth
    U V K ((Q 11).drop 9++[10]) hV hVResidualK hPairs hFirstU
  have hEight : (Q 7).take 8=[8,13,12,16,3,9,13,8] := by
    simpa only [hQ7] using hEightU
  have hQ7Word : Q 7=8::13::12::16::3::9::13::8::(Q 7).drop 8 := by
    simpa only [hEight,List.cons_append,List.nil_append] using
      (List.take_append_drop 8 (Q 7)).symm
  have hDrop7 : (Q 7).drop 4=3::9::13::8::(Q 7).drop 8 := by
    rw [hQ7Word]
    rfl
  have hPhase6 := hOld.2.2.2.2.2.1
  obtain ⟨A,hQ5Word,hA,hAImage,hAr,hAImageReverse,hATerminal,hMap6⟩ := hPhase6
  have hDrop5 : (Q 5).drop 4=A := by rw [hQ5Word]; rfl
  have hMap6A : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 0 0 2=
      3::9::13::8::((Q 7).drop 8++[4]) := by
    simpa only [hDrop7,List.cons_append] using hMap6
  have hPhase4 := hOld.2.2.2.2.2.2.1
  obtain ⟨T,hQ3Word,hT,hTImage,hTr,hTTerminal,hMap4⟩ := hPhase4
  have hDrop3 : (Q 3).drop 4=T := by rw [hQ3Word]; rfl
  have hTwo : PhaseTwoFourCases (Q 1) (T++[16]) := by
    simpa only [hDrop3] using hOld.2.2.2.2.2.2.2
  have hMap4T : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned T 0 1) 1 1
      (exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 1).reverse 1) 4=A++[10] := by
    simpa only [hDrop5] using hMap4
  exact phase2_phase4_phase6_three_nine_thirteen_eight_impossible
    (Q 1) T A ((Q 7).drop 8++[4]) hTwo hT hTImage hTr hTTerminal hMap4T
    hA hAImage hAr hAImageReverse hATerminal hMap6A

theorem closing_q11_raw_twenty_six_phase7_two_cases
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,8,13,10,3,7,12]) :
    ClosingOpeningWholeState Q B n ∧
      Q9FourCellResidual (Q 9) ((Q 11).drop 4) 6 ∧
      SixResidual (Q 9) ((Q 11).drop 9) ∧
      SeventeenFifteenResidual (Q 9) ((Q 11).drop 9) ∧
      RawTwentySixPhaseSevenResidual Q ∧
      PhaseSixFourResidual (Q 5) ((Q 7).drop 4++[4]) ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) ∧
      ((Q 7).take 7=[8,13,12,16,8,9,3] ∨
        (Q 7).take 7=[8,13,12,16,8,9,7]) := by
  have hOld := closing_q11_raw_twenty_six_phase1_phase3_phase5
    Q B n hWhole hPrefix
  have hPhase7 := hOld.2.2.2.2.1
  obtain ⟨U,V,hV,hQ7,hVResidual,hCases⟩ := hPhase7
  have hTwoCases : (Q 7).take 7=[8,13,12,16,8,9,3] ∨
      (Q 7).take 7=[8,13,12,16,8,9,7] := by
    rcases hCases with hFirst | hSecond | hThird
    · exact False.elim
        (closing_q11_raw_twenty_six_first_phase7_impossible Q B n hWhole hPrefix hFirst)
    · exact Or.inl hSecond
    · exact Or.inr hThird
  exact ⟨hWhole,hOld.2.1,hOld.2.2.1,hOld.2.2.2.1,hOld.2.2.2.2.1,
    hOld.2.2.2.2.2.1,hOld.2.2.2.2.2.2.1,hOld.2.2.2.2.2.2.2,hTwoCases⟩

#print axioms closing_q11_raw_twenty_six_first_phase7_impossible
#print axioms closing_q11_raw_twenty_six_phase7_two_cases
end B537RawTwentySixFirstPhaseSevenExclusion
end UniformCapLeftTailDynamics
