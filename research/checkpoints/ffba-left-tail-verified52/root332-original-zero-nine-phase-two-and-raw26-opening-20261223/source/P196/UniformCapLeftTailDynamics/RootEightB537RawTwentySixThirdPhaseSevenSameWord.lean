import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixFirstPhaseSevenExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseSixEightNineThreeSeven
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseEightThirdCasePairs
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseFourSixEightTenThreeExclusion

/-! Attach the new complete phase6 cases and the third Q7 restriction
to the SAME original raw26 parent. Its surviving Q5 prefix is
[3,7,13,9,8,10,7], with its complete remaining phase6 map retained.
The second Q7 case and complete raw26 exclusion remain open.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open B537RawTwentySixSeventeenFifteenSameWord B537RawTwentySixPhaseSevenSameWord
open B537PhaseSixThirteenTwelveSixteen B537PhaseFourThreeSevenThirteenNine
open B537PhaseTwoTenTwelveEightFive B537RawTwentySixPhaseOneSameWord
open B537Q9RawTwentySixSeven B537Q9RawTwentySixSevenPairs
open B537PhaseEightFirstCaseEighth B537PhaseEightThirdCasePairs
open B537PhaseSixEightNine B537PhaseSixEightNineThreeSeven
open B537PhaseFourSixEightTenThreeExclusion
open PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixThirdPhaseSevenSameWord

theorem closing_q7_raw_twenty_six_phase6_three_cells
    (Q : Nat → List Nat) (B : List Nat) (n z : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,8,13,10,3,7,12])
    (hz : z=3 ∨ z=7)
    (hQ7Prefix : (Q 7).take 7=[8,13,12,16,8,9,z]) :
    ClosingOpeningWholeState Q B n ∧
      EightNineThreeSevenResidual ((Q 5).drop 4) ((Q 7).drop 7++[4]) z := by
  have hOld := closing_q11_raw_twenty_six_phase1_phase3_phase5
    Q B n hWhole hPrefix
  have hPhase6 := hOld.2.2.2.2.2.1
  obtain ⟨A,hQ5Word,hA,hAImage,hAr,hAImageReverse,hATerminal,hMap6⟩ := hPhase6
  have hDrop5 : (Q 5).drop 4=A := by rw [hQ5Word]; rfl
  have hQ7Word : Q 7=8::13::12::16::8::9::z::(Q 7).drop 7 := by
    simpa only [hQ7Prefix,List.cons_append,List.nil_append] using
      (List.take_append_drop 7 (Q 7)).symm
  have hDrop7 : (Q 7).drop 4=8::9::z::(Q 7).drop 7 := by rw [hQ7Word]; rfl
  have hCut : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 0 0 2=
      8::9::z::((Q 7).drop 7++[4]) := by
    simpa only [hDrop7,List.cons_append] using hMap6
  have hRaw := phase6_eight_nine_three_seven_cut
    A ((Q 7).drop 7++[4]) z hz hA hAImage hAr hAImageReverse hATerminal hCut
  have hRest : (Q 7).drop 7++[4]≠[] := by
    intro he
    have hLength := congrArg List.length he
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  have hCases := phase6_eight_nine_three_seven_source_cases
    A ((Q 7).drop 7++[4]) z hz hRest hRaw
  exact ⟨hWhole,by simpa only [hDrop5] using hCases⟩

theorem closing_q11_raw_twenty_six_third_phase7_eighth
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,8,13,10,3,7,12])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7]) :
    ClosingOpeningWholeState Q B n ∧
      ((Q 7).take 8=[8,13,12,16,8,9,7,11] ∨
        (Q 7).take 8=[8,13,12,16,8,9,7,16]) := by
  have hOld := closing_q11_raw_twenty_six_phase1_phase3_phase5
    Q B n hWhole hPrefix
  have hSeventeen := hOld.2.2.2.1
  obtain ⟨K,hQ9Word,hK,hKImage,hKr,hKTerminal,hMap10⟩ := hSeventeen
  have hPairs := phase10_raw_twenty_six_seven_pairs
    K ((Q 11).drop 9++[10])
    (phase10_raw_twenty_six_seven
      K ((Q 11).drop 9++[10]) hK hKImage hKr hKTerminal hMap10)
  have hDrop9 : (Q 9).drop 6=K := by rw [hQ9Word]; rfl
  have hPhase7 := hOld.2.2.2.2.1
  obtain ⟨U,V,hV,hQ7,hVResidual,hQ7Cases⟩ := hPhase7
  have hThirdU : (8::U).take 7=[8,13,12,16,8,9,7] := by
    simpa only [hQ7] using hThird
  obtain ⟨T,hT,hBranches⟩ := hVResidual
  refine ⟨hWhole,?_⟩
  rcases hBranches with ⟨hWord,hTImage,hTr,hTTerminal,hMap8⟩ |
    ⟨hWord,hTImage,hTr,hTTerminal,hMap8⟩ |
    ⟨hWord,hTImage,hTr,hTTerminal,hMap8⟩
  · have hOther := phase7_six_nonfour_prefix U V T 13 12 16 3 9 13
      hV hWord (by decide)
    have hBad := hThirdU.symm.trans hOther
    have hDigit : (8 : Nat)=3 := by
      simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
        congrArg (fun xs : List Nat => (xs.drop 4).headD 0) hBad
    omega
  · have hOther := phase7_six_nonfour_prefix U V T 13 12 16 8 9 3
      hV hWord (by decide)
    have hBad := hThirdU.symm.trans hOther
    have hDigit : (7 : Nat)=3 := by
      simpa only [List.drop_succ_cons,List.drop_zero,List.headD_cons] using
        congrArg (fun xs : List Nat => (xs.drop 6).headD 0) hBad
    omega
  · have hMapK : paddedScan
        (N152CarrySeparation.NeutralRunInverse.aligned T 0 0) 1 0
        (5+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned T 0 0).reverse 0) 8=
        K++[16] := by
      simpa only [hDrop9] using hMap8
    obtain ⟨A,hA,hPairCases⟩ := hPairs
    rcases hPairCases with ⟨hKWord,hAImage,hAr,hMarked,hCut⟩ |
      ⟨hKWord,hAImage,hAr,hMarked,hCut⟩
    · have hTarget : K++[16]=9::13::(A++[16]) := by
        simpa only [List.cons_append] using
          congrArg (fun xs : List Nat => xs++[16]) hKWord
      have hRest : A++[16]≠[] := by
        intro he
        have hLength := congrArg List.length he
        simp only [List.length_append,List.length_cons,List.length_nil] at hLength
        omega
      have hRaw := phase8_terminal_seven_nine_thirteen
        T (A++[16]) hRest hT hTImage hTr hTTerminal (hMapK.trans hTarget)
      obtain ⟨L,hL,hLImage,hLr,hLImageReverse,hMapL,hWords⟩ := hRaw
      rcases hWords with ⟨hTWord,hTMarked⟩ | ⟨hTWord,hLTerminal⟩
      · have hVWord : V=13::12::16::8::9::7::11::14::L := by
          rw [hWord,hTWord]
        have hEight := phase7_seven_nonfour_prefix U V (14::L)
          13 12 16 8 9 7 11 hV hVWord (by decide)
        exact Or.inl (by simpa only [hQ7] using hEight)
      · have hVWord : V=13::12::16::8::9::7::16::9::L := by
          rw [hWord,hTWord]
        have hEight := phase7_seven_nonfour_prefix U V (9::L)
          13 12 16 8 9 7 16 hV hVWord (by decide)
        exact Or.inr (by simpa only [hQ7] using hEight)
    · have hTarget : K++[16]=14::7::(A++[16]) := by
        simpa only [List.cons_append] using
          congrArg (fun xs : List Nat => xs++[16]) hKWord
      exact False.elim (phase8_terminal_seven_fourteen_seven_impossible
        T (A++[16]) hT hTImage hTr hTTerminal (hMapK.trans hTarget))

def ThirdPhaseSevenPhaseFiveResidual (Q : Nat → List Nat) : Prop :=
  ∃ L, Q 5=3::7::13::9::8::10::7::L ∧ bounded L ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) ∧
    exitCarry L.reverse 1=1 ∧ Terminal16State (L++[10,13]) 4 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned L 0 1) 1 0
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned L 0 1).reverse 0) 2=
      (Q 7).drop 7++[4]

theorem closing_q11_raw_twenty_six_third_phase7_phase5
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,8,13,10,3,7,12])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7]) :
    ClosingOpeningWholeState Q B n ∧
      SeventeenFifteenResidual (Q 9) ((Q 11).drop 9) ∧
      RawTwentySixPhaseSevenResidual Q ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) ∧
      ThirdPhaseSevenPhaseFiveResidual Q := by
  have hOld := closing_q11_raw_twenty_six_phase1_phase3_phase5
    Q B n hWhole hPrefix
  have hCases := (closing_q7_raw_twenty_six_phase6_three_cells
    Q B n 7 hWhole hPrefix (Or.inr rfl) hThird).2
  have hResult : ThirdPhaseSevenPhaseFiveResidual Q := by
    obtain ⟨L,hL,hBranches⟩ := hCases
    rcases hBranches with ⟨hz,hAWord,hLImage,hLr,hLTerminal,hCut⟩ |
      ⟨hz,hAWord,hLImage,hLr,hLTerminal,hCut⟩ |
      ⟨hz,hAWord,hLImage,hLr,hLTerminal,hCut⟩ |
      ⟨hz,hAWord,hLImage,hLr,hLTerminal,hCut⟩
    · omega
    · omega
    · have hEighth := (closing_q11_raw_twenty_six_third_phase7_eighth
        Q B n hWhole hPrefix hThird).2
      have hNext : ∃ d, (d=11 ∨ d=16) ∧
          (Q 7).drop 7++[4]=d::((Q 7).drop 8++[4]) := by
        rcases hEighth with hEleven | hSixteen
        · have hQ7Word : Q 7=8::13::12::16::8::9::7::11::(Q 7).drop 8 := by
            simpa only [hEleven,List.cons_append,List.nil_append] using
              (List.take_append_drop 8 (Q 7)).symm
          refine ⟨11,Or.inl rfl,?_⟩
          rw [hQ7Word]
          rfl
        · have hQ7Word : Q 7=8::13::12::16::8::9::7::16::(Q 7).drop 8 := by
            simpa only [hSixteen,List.cons_append,List.nil_append] using
              (List.take_append_drop 8 (Q 7)).symm
          refine ⟨16,Or.inr rfl,?_⟩
          rw [hQ7Word]
          rfl
      obtain ⟨d,hd,hTarget7⟩ := hNext
      have hPhase4 := hOld.2.2.2.2.2.2.1
      obtain ⟨T,hQ3Word,hT,hTImage,hTr,hTTerminal,hMap4⟩ := hPhase4
      have hTarget5 : (Q 5).drop 4++[10]=8::10::3::(L++[10]) := by
        simpa only [List.cons_append] using
          congrArg (fun xs : List Nat => xs++[10]) hAWord
      have hRest : (Q 7).drop 8++[4]≠[] := by
        intro he
        have hLength := congrArg List.length he
        simp only [List.length_append,List.length_cons,List.length_nil] at hLength
        omega
      exact False.elim (phase4_phase6_eight_ten_three_impossible
        T L ((Q 7).drop 8++[4]) d hd hRest
        hT hTImage hTr hTTerminal (hMap4.trans hTarget5)
        hL hLImage hLr hLTerminal (hCut.trans hTarget7))
    · have hPhase6 := hOld.2.2.2.2.2.1
      obtain ⟨A,hQ5Word,hA,hAImage,hAr,hAImageReverse,hATerminal,hMap6⟩ := hPhase6
      have hDrop5 : (Q 5).drop 4=A := by rw [hQ5Word]; rfl
      have hATail : A=8::10::7::L := by simpa only [hDrop5] using hAWord
      have hWord : Q 5=3::7::13::9::8::10::7::L := by rw [hQ5Word,hATail]
      exact ⟨L,hWord,hL,hLImage,hLr,hLTerminal,hCut⟩
  exact ⟨hWhole,hOld.2.2.2.1,hOld.2.2.2.2.1,
    hOld.2.2.2.2.2.2.1,hOld.2.2.2.2.2.2.2,hResult⟩

#print axioms closing_q7_raw_twenty_six_phase6_three_cells
#print axioms closing_q11_raw_twenty_six_third_phase7_eighth
#print axioms closing_q11_raw_twenty_six_third_phase7_phase5
end B537RawTwentySixThirdPhaseSevenSameWord
end UniformCapLeftTailDynamics
