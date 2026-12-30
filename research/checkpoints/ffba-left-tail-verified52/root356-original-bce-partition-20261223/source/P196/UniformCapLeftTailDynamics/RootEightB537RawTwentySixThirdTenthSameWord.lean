import P196.UniformCapLeftTailDynamics.RootEightB537RawTwentySixThirdNineSameWord
import P196.UniformCapLeftTailDynamics.RootEightB537PhaseTenMarkedThirteenTwelveNine

/-! Use the actual tenth coefficient9 of original raw26. It is retained
as take10 of the SAME Q11, then transported into the already-coupled
physical Q9.drop8 residual. No new orbit or endpoint hypothesis is added.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open B537PhaseFourThreeSevenThirteenNine B537PhaseTwoTenTwelveEightFive
open B537RawTwentySixThirdNineSameWord B537PhaseTenMarkedThirteenTwelveNine
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537RawTwentySixThirdTenthSameWord

theorem closing_q11_raw_twenty_six_third_tenth_same_word
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 10=[9,11,10,8,13,10,3,7,12,9])
    (hThird : (Q 7).take 7=[8,13,12,16,8,9,7]) :
    ClosingOpeningWholeState Q B n ∧
      PhaseFourFourResidual (Q 3) ((Q 5).drop 4++[10]) ∧
      PhaseTwoFourCases (Q 1) ((Q 3).drop 4++[16]) ∧
      ThirdNineResidual Q ∧
      MarkedTwelveNineResidual ((Q 9).drop 8) ((Q 11).drop 10++[10]) := by
  have hQ11Word : Q 11=9::11::10::8::13::10::3::7::12::9::(Q 11).drop 10 := by
    simpa only [hPrefix,List.cons_append,List.nil_append] using
      (List.take_append_drop 10 (Q 11)).symm
  have hPrefix9 : (Q 11).take 9=[9,11,10,8,13,10,3,7,12] := by
    rw [hQ11Word]
    rfl
  have hDrop11 : (Q 11).drop 9=9::(Q 11).drop 10 := by
    rw [hQ11Word]
    rfl
  have hOld := closing_q11_raw_twenty_six_third_nine_same_word
    Q B n hWhole hPrefix9 hThird
  have hJoint := hOld.2.2.2
  have hJointSaved := hJoint
  obtain ⟨F,S,M,hQ5Word,hQ7Prefix,hSWord,hQ9Word,
    hF,hFImage,hFr,hFImageReverse,hFTerminal,hMapF,
    hS,hSImage,hSr,hSImageReverse,hSMarked,hMapS,
    hM,hMImage,hMr,hMMarked,hMapM⟩ := hJoint
  have hDrop9 : (Q 9).drop 8=M := by rw [hQ9Word]; rfl
  have hTargetMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned M 1 1) 0 1
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned M 1 1).reverse 1) 4=
      12::9::((Q 11).drop 10++[10]) := by
    simpa only [hDrop11,List.cons_append] using hMapM
  have hRest : (Q 11).drop 10++[10]≠[] := by
    intro he
    have hLength := congrArg List.length he
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  have hRaw := phase10_marked_thirteen_twelve_nine
    M ((Q 11).drop 10++[10]) hRest hM hMImage hMr hMMarked hTargetMap
  exact ⟨hWhole,hOld.2.1,hOld.2.2.1,hJointSaved,
    by simpa only [hDrop9] using hRaw⟩

#print axioms closing_q11_raw_twenty_six_third_tenth_same_word
end B537RawTwentySixThirdTenthSameWord
end UniformCapLeftTailDynamics
