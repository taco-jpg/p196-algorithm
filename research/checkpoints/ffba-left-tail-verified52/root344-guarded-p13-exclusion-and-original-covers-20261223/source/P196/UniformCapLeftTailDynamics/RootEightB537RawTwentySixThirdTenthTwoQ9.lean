import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixThirdTenthSameWord
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseEightSixSixteenExclusion

/-! Remove the six/sixteen Q9 continuation through the SAME complete
phase8 map. Both remaining actual Q9 ten-cell words retain the full
ThirdNine and phase10 terminal/map records.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
open B537RawTwentySixThirdTenthSameWord B537PhaseEightSixSixteenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixThirdTenthTwoQ9

theorem closing_q11_raw_twenty_six_third_tenth_q9_two_cases
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7]) :
    ClosingOpeningWholeState Q B n ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) ∧
      ThirdNineResidual Q ∧
      MarkedTwelveNineResidual ((Q 9).drop 8) ((Q 11).drop 10++[10]) ∧
      ((Q 9).take 10=[15,13,10,12,17,15,9,13,2,6] ∨
        (Q 9).take 10=[15,13,10,12,17,15,9,13,6,12]) := by
  have hOld := closing_q11_raw_twenty_six_third_tenth_same_word
    Q B n hWhole hPrefix hThird
  have hJoint := hOld.2.2.2.1
  have hRaw := hOld.2.2.2.2
  have hTwoCases : (Q 9).take 10=[15,13,10,12,17,15,9,13,2,6] ∨
      (Q 9).take 10=[15,13,10,12,17,15,9,13,6,12] := by
    obtain ⟨F,S,M,hQ5Word,hQ7Prefix,hSWord,hQ9Word,
      hF,hFImage,hFr,hFImageReverse,hFTerminal,hMapF,
      hS,hSImage,hSr,hSImageReverse,hSMarked,hMapS,
      hM,hMImage,hMr,hMMarked,hMapM⟩ := hJoint
    have hDrop9 : (Q 9).drop 8=M := by rw [hQ9Word]; rfl
    have hRawM : MarkedTwelveNineResidual M ((Q 11).drop 10++[10]) := by
      simpa only [hDrop9] using hRaw
    obtain ⟨J,hJ,hBranches⟩ := hRawM
    rcases hBranches with ⟨hMWord,hJImage,hJr,hJTerminal,hMapJ⟩ |
      ⟨hMWord,hJImage,hJr,hJTerminal,hMapJ⟩ |
      ⟨hMWord,hJImage,hJr,hJTerminal,hMapJ⟩
    · apply Or.inl
      rw [hQ9Word,hMWord]
      rfl
    · apply Or.inr
      rw [hQ9Word,hMWord]
      rfl
    · have hTarget : M++[16]=6::16::(J++[16]) := by
        simpa only [List.cons_append] using
          congrArg (fun xs : List Nat => xs++[16]) hMWord
      have hRest : J++[16]≠[] := by
        intro he
        have hLength := congrArg List.length he
        simp only [List.length_append,List.length_cons,List.length_nil] at hLength
        omega
      exact False.elim (phase8_low_one_positive_image_six_sixteen_impossible
        S (J++[16]) hRest hS hSImage hSr hSImageReverse (hMapS.trans hTarget))
  exact ⟨hWhole,hOld.2.1,hOld.2.2.1,hOld.2.2.2.1,hOld.2.2.2.2,hTwoCases⟩

#print axioms closing_q11_raw_twenty_six_third_tenth_q9_two_cases
end B537RawTwentySixThirdTenthTwoQ9
end UniformCapLeftTailDynamics
