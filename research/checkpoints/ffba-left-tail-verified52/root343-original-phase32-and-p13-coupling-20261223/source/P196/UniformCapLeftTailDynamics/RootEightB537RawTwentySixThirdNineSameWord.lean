import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixThirdPhaseSevenSameWord
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseSixThirdCaseTwelveNine
import P196.UniformCapLeftTailDynamics.RootEightPhaseSevenNonfourPrefix

/-! The surviving third raw26 Q7 branch carries one SAME triple
of residual words through phase6, phase8 and phase10. The source
markers14/state4 and13/state3 remain literal, and every physical
boundary is kept. This is a restriction, not a full exclusion.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open B537RawTwentySixSeventeenFifteenSameWord B537RawTwentySixPhaseSevenSameWord
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537Q9RawTwentySixSeven B537Q9RawTwentySixSevenPairs
open B537PhaseEightFirstCaseEighth B537PhaseEightThirdCasePairs
open B537RawTwentySixThirdPhaseSevenSameWord B537PhaseSixThirdCaseTwelveNine
open PhaseSevenNonfourPrefix PhaseSixteenTwentyPaddedTerminalStates
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixThirdNineSameWord

def ThirdNineResidual (Q : Nat → List Nat) : Prop :=
  ∃ F S M,
    Q 5=3::7::13::9::8::10::7::12::9::F ∧
    (Q 7).take 9=[8,13,12,16,8,9,7,11,14] ∧
    S=(Q 7).drop 9++[4] ∧
    Q 9=15::13::10::12::17::15::9::13::M ∧
    bounded F ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned F 1 1) ∧
    exitCarry F.reverse 1=0 ∧
    exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned F 1 1).reverse 0=1 ∧
    Terminal16State (F++[10,13]) 1 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned F 1 1) 0 0 0 2=S ∧
    bounded S ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) ∧
    exitCarry S.reverse 0=0 ∧
    exitCarry
      (N152CarrySeparation.NeutralRunInverse.aligned S 1 0).reverse 0=1 ∧
    Terminal16State (14::(S++[10])) 4 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned S 1 0) 0 0 0 8=
      M++[16] ∧
    bounded M ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned M 1 1) ∧
    exitCarry M.reverse 1=0 ∧
    Terminal16State (13::(M++[16,16])) 3 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned M 1 1) 0 1
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned M 1 1).reverse 1) 4=
      12::((Q 11).drop 9++[10])

theorem closing_q11_raw_twenty_six_third_nine_same_word
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,8,13,10,3,7,12])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7]) :
    ClosingOpeningWholeState Q B n ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) ∧
      ThirdNineResidual Q := by
  have hSaved := closing_q11_raw_twenty_six_third_phase7_phase5
    Q B n hWhole hPrefix hThird
  have hSeventeen := hSaved.2.1
  obtain ⟨K,hQ9Word,hK,hKImage,hKr,hKTerminal,hMap10⟩ := hSeventeen
  have hPairs := phase10_raw_twenty_six_seven_pairs
    K ((Q 11).drop 9++[10])
    (phase10_raw_twenty_six_seven
      K ((Q 11).drop 9++[10]) hK hKImage hKr hKTerminal hMap10)
  have hDrop9 : (Q 9).drop 6=K := by rw [hQ9Word]; rfl
  have hPhase7 := hSaved.2.2.1
  obtain ⟨U,V,hV,hQ7,hVResidual,hQ7Cases⟩ := hPhase7
  have hThirdU : (8::U).take 7=[8,13,12,16,8,9,7] := by
    simpa only [hQ7] using hThird
  have hPhase5 := hSaved.2.2.2.2.2
  obtain ⟨X,hQ5Word,hX,hXImage,hXr,hXTerminal,hMap6⟩ := hPhase5
  have hJoint : ThirdNineResidual Q := by
    obtain ⟨T,hT,hBranches⟩ := hVResidual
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
      obtain ⟨M,hM,hPairBranches⟩ := hPairs
      rcases hPairBranches with ⟨hKWord,hMImage,hMr,hMMarked,hMapM⟩ |
        ⟨hKWord,hMImage,hMr,hMMarked,hMapM⟩
      · have hTarget : K++[16]=9::13::(M++[16]) := by
          simpa only [List.cons_append] using
            congrArg (fun xs : List Nat => xs++[16]) hKWord
        have hMRest : M++[16]≠[] := by
          intro he
          have hLength := congrArg List.length he
          simp only [List.length_append,List.length_cons,List.length_nil] at hLength
          omega
        have hRaw := phase8_terminal_seven_nine_thirteen
          T (M++[16]) hMRest hT hTImage hTr hTTerminal (hMapK.trans hTarget)
        obtain ⟨S,hS,hSImage,hSr,hSImageReverse,hMapS,hTWords⟩ := hRaw
        rcases hTWords with ⟨hTWord,hSMarked⟩ | ⟨hTWord,hSTerminal⟩
        · have hVWord : V=13::12::16::8::9::7::11::14::S := by
            rw [hWord,hTWord]
          have hNineU := phase7_prefix_nonfour U V [13,12,16,8,9,7,11] S 14
            hV hVWord (by decide)
          have hNine : (Q 7).take 9=[8,13,12,16,8,9,7,11,14] := by
            simpa only [hQ7,List.length_cons,List.length_nil,Nat.reduceAdd,
              List.cons_append,List.nil_append] using hNineU
          have hQ7Word : Q 7=8::13::12::16::8::9::7::11::14::(Q 7).drop 9 := by
            simpa only [hNine,List.cons_append,List.nil_append] using
              (List.take_append_drop 9 (Q 7)).symm
          have hUWord : U=13::12::16::8::9::7::11::14::(Q 7).drop 9 :=
            (List.cons.inj (hQ7.symm.trans hQ7Word)).2
          have hVFromQ7 : V=13::12::16::8::9::7::11::14::((Q 7).drop 9++[4]) := by
            rw [hV,hUWord]
            rfl
          have hSWord : S=(Q 7).drop 9++[4] := by
            simpa only [List.drop_succ_cons,List.drop_zero] using
              congrArg (fun xs : List Nat => xs.drop 8) (hVWord.symm.trans hVFromQ7)
          have hDrop7 : (Q 7).drop 7=11::14::(Q 7).drop 9 := by
            rw [hQ7Word]
            rfl
          have hTarget6 : (Q 7).drop 7++[4]=11::14::S := by
            rw [hDrop7,List.cons_append,List.cons_append,hSWord]
          have hSRest : S≠[] := by
            intro he
            have hLength := congrArg List.length (hSWord.symm.trans he)
            simp only [List.length_append,List.length_cons,List.length_nil] at hLength
            omega
          have hRaw6 := phase6_third_case_eleven_fourteen
            X S hSRest hX hXImage hXr hXTerminal (hMap6.trans hTarget6)
          obtain ⟨F,hXWord,hF,hFImage,hFr,hFImageReverse,hFTerminal,hMapF⟩ := hRaw6
          have hQ5Full : Q 5=3::7::13::9::8::10::7::12::9::F := by
            rw [hQ5Word,hXWord]
          have hQ9Full : Q 9=15::13::10::12::17::15::9::13::M := by
            rw [hQ9Word,hKWord]
          exact ⟨F,S,M,hQ5Full,hNine,hSWord,hQ9Full,
            hF,hFImage,hFr,hFImageReverse,hFTerminal,hMapF,
            hS,hSImage,hSr,hSImageReverse,hSMarked,hMapS,
            hM,hMImage,hMr,hMMarked,hMapM⟩
        · have hVWord : V=13::12::16::8::9::7::16::9::S := by
            rw [hWord,hTWord]
          have hEightU := phase7_seven_nonfour_prefix U V (9::S)
            13 12 16 8 9 7 16 hV hVWord (by decide)
          have hEight : (Q 7).take 8=[8,13,12,16,8,9,7,16] := by
            simpa only [hQ7] using hEightU
          have hQ7Word : Q 7=8::13::12::16::8::9::7::16::(Q 7).drop 8 := by
            simpa only [hEight,List.cons_append,List.nil_append] using
              (List.take_append_drop 8 (Q 7)).symm
          have hDrop7 : (Q 7).drop 7=16::(Q 7).drop 8 := by rw [hQ7Word]; rfl
          have hTarget6 : (Q 7).drop 7++[4]=16::((Q 7).drop 8++[4]) := by
            rw [hDrop7]
            rfl
          have hRest : (Q 7).drop 8++[4]≠[] := by
            intro he
            have hLength := congrArg List.length he
            simp only [List.length_append,List.length_cons,List.length_nil] at hLength
            omega
          exact False.elim (phase6_third_case_sixteen_impossible
            X ((Q 7).drop 8++[4]) hRest hX hXImage hXr (hMap6.trans hTarget6))
      · have hTarget : K++[16]=14::7::(M++[16]) := by
          simpa only [List.cons_append] using
            congrArg (fun xs : List Nat => xs++[16]) hKWord
        exact False.elim (phase8_terminal_seven_fourteen_seven_impossible
          T (M++[16]) hT hTImage hTr hTTerminal (hMapK.trans hTarget))
  exact ⟨hWhole,hSaved.2.2.2.1,hSaved.2.2.2.2.1,hJoint⟩

#print axioms closing_q11_raw_twenty_six_third_nine_same_word
end B537RawTwentySixThirdNineSameWord
end UniformCapLeftTailDynamics
