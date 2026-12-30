import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeThreeTen
import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeNineSameWord

/-! The SAME raw3 Q9 word has eleven forced cells. The original Q11
residual head is7 or8, with its exact dependence on the remaining Q9
source reverse carry. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor
open B537Q9FourCellRigidity B537Q9RawThreeFifthSameWord
open B537Q9RawThreeSixthSameWord B537Q9RawThreeSixthEightSameWord
open B537Q9RawThreeNineSameWord B537Q9RawThreeThreeTen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9RawThreeElevenSameWord

def Q9RawThreeElevenResidual (X R : List Nat) : Prop :=
  R≠[] ∧ ∃ W s, X=15::13::10::10::10::8::14::6::8::3::10::W ∧
    s≤1 ∧ bounded W ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned W 1 1) ∧
    exitCarry W.reverse 1=s ∧ Terminal16State (W++[16,16]) 8 ∧
    R.headD 0=7+s ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned W 1 1) 0 1
      (s+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned W 1 1).reverse 1) 4=
      R.tail++[10]

theorem closing_q11_raw_three_eleven
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 10=[9,11,10,4,3,10,17,12,11,14])
    (hR : (Q 11).drop 10≠[])
    (hHead : ((Q 11).drop 10).headD 0≤8) :
    ClosingOpeningWholeState Q B n ∧
      Q9FourCellResidual (Q 9) ((Q 11).drop 4) 2 ∧
      Q9RawThreeFifthResidual (Q 9) ((Q 11).drop 6) ∧
      Q9RawThreeSixthResidual (Q 9) ((Q 11).drop 9) ∧
      Q9RawThreeSixthEightResidual (Q 9) ((Q 11).drop 9) ∧
      Q9RawThreeNineResidual (Q 9) ((Q 11).drop 9) ∧
      Q9RawThreeElevenResidual (Q 9) ((Q 11).drop 10) := by
  have hPrefix9 : (Q 11).take 9=[9,11,10,4,3,10,17,12,11] := by
    have hTake := congrArg (fun xs : List Nat => xs.take 9) hPrefix
    simpa [List.take_take] using hTake
  have hOld := closing_q11_raw_three_nine Q B n hWhole hPrefix9
  have hFour := hOld.2.1
  have hFifth := hOld.2.2.1
  have hSixth := hOld.2.2.2.1
  have hEight := hOld.2.2.2.2.1
  have hNine := hOld.2.2.2.2.2
  obtain ⟨V,hSource,hV,hImage,hReverse,hTerminal,hMap⟩ := hOld.2.2.2.2.2
  have hSplit : Q 11=[9,11,10,4,3,10,17,12,11,14]++(Q 11).drop 10 := by
    simpa only [hPrefix] using (List.take_append_drop 10 (Q 11)).symm
  have hDrop9 : (Q 11).drop 9=14::(Q 11).drop 10 := by
    have hDrop := congrArg (fun xs : List Nat => xs.drop 9) hSplit
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
      using hDrop
  have hCons : (Q 11).drop 10=
      ((Q 11).drop 10).headD 0::((Q 11).drop 10).tail := by
    generalize hWord : (Q 11).drop 10=R at *
    cases R with
    | nil => exact False.elim (hR rfl)
    | cons r R => rfl
  have hTarget : (Q 11).drop 9++[10]=
      14::((Q 11).drop 10).headD 0::(((Q 11).drop 10).tail++[10]) := by
    refine (congrArg (fun xs : List Nat => xs++[10]) hDrop9).trans ?_
    simpa only [List.cons_append] using
      congrArg (fun xs : List Nat => 14::(xs++[10])) hCons
  obtain ⟨W,s,hVW,hs,hW,hWImage,hWr,hWTerminal,hHeadExact,hCut⟩ :=
    complete_three_ten_rigidity V (((Q 11).drop 10).tail++[10])
      (((Q 11).drop 10).headD 0) hHead hV hImage hReverse hTerminal
      (hMap.trans hTarget)
  have hWord : Q 9=15::13::10::10::10::8::14::6::8::3::10::W := by
    simpa only [hVW] using hSource
  exact ⟨hWhole,hFour,hFifth,hSixth,hEight,hNine,hR,
    W,s,hWord,hs,hW,hWImage,hWr,hWTerminal,hHeadExact,hCut⟩

#print axioms closing_q11_raw_three_eleven
end B537Q9RawThreeElevenSameWord
end UniformCapLeftTailDynamics
