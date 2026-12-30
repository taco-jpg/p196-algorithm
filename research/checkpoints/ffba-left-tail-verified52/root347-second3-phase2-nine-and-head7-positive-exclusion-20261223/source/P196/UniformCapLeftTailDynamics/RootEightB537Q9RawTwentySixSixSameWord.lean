import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawTwentySixFirstSix
import P196.UniformCapLeftTailDynamics.RootEightB537Q9FourCellSameWord

/-! SAME-parent first-six alternatives for original raw26.
The13/5 and17/15 branches keep their distinct image inlets and
terminal states. The independent cut9 does not change n.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor
open B537Q9FourCellRigidity B537Q9FourCellSameWord B537Q9RawTwentySixFirstSix
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9RawTwentySixSixSameWord

def SixResidual (X R : List Nat) : Prop :=
  ∃ A, X=15::13::10::12::A ∧ FirstSixCases A (R++[10])

theorem closing_q11_raw_twenty_six_first_six
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,8,13,10,3,7,12]) :
    ClosingOpeningWholeState Q B n ∧
      Q9FourCellResidual (Q 9) ((Q 11).drop 4) 6 ∧
      SixResidual (Q 9) ((Q 11).drop 9) := by
  have hPrefix4 : (Q 11).take 4=[9,11,10,2+6] := by
    have hTake := congrArg (fun xs : List Nat => xs.take 4) hPrefix
    simpa [List.take_take] using hTake
  have hOld := closing_q11_nine_eleven_ten_four_cell Q B n 6
    (Or.inr rfl) hWhole hPrefix4
  have hFour := hOld.2
  obtain ⟨A,hCases,hA,hAImage,hAr,hMap⟩ := hOld.2
  have hFourData :
      Q 9=15::13::10::12::A ∧ Terminal16State (A++[16,16]) 8 := by
    rcases hCases with ⟨hBad,_,_⟩ | ⟨_,hWord,hT⟩
    · omega
    · exact ⟨hWord,hT⟩
  have hSplit : Q 11=[9,11,10,8,13,10,3,7,12]++(Q 11).drop 9 := by
    simpa only [hPrefix] using (List.take_append_drop 9 (Q 11)).symm
  have hDrop4 : (Q 11).drop 4=13::10::3::7::12::(Q 11).drop 9 := by
    have hDrop := congrArg (fun xs : List Nat => xs.drop 4) hSplit
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
      using hDrop
  have hFull : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=
      13::10::3::7::12::((Q 11).drop 9++[10]) := by
    simpa only [List.cons_append] using
      hMap.trans (congrArg (fun xs : List Nat => xs++[10]) hDrop4)
  have hSix := phase10_raw_twenty_six_first_six A ((Q 11).drop 9++[10])
    hA hAImage hAr hFourData.2 hFull
  exact ⟨hWhole,hFour,A,hFourData.1,hSix⟩

#print axioms closing_q11_raw_twenty_six_first_six
end B537Q9RawTwentySixSixSameWord
end UniformCapLeftTailDynamics
