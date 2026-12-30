import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeDirectFifth
import P196.UniformCapLeftTailDynamics.RootEightB537Q9FourCellSameWord
import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeSixthFourExclusion
import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeFourteenSixEight

/-! Direct durable FourCell-to-nine bridge for original raw3.
This new replacement chain does not import any unavailable20971 module
or the earlier fifth/sixth/nine actual adapters. The whole Q/B/n,
literal terminal suffixes and each actual image port are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor
open B537Q9FourCellRigidity B537Q9FourCellSameWord
open B537Q9RawThreeDirectFifth B537Q9RawThreeSixth
open B537Q9RawThreeSixthFourExclusion B537Q9RawThreeFourteenSixEight
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9RawThreeDirectNine

def DirectNineResidual (X R : List Nat) : Prop :=
  ∃ V, X=15::13::10::10::10::8::14::6::8::V ∧ bounded V ∧
    bounded (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) ∧
    exitCarry V.reverse 1=0 ∧ Terminal16State (V++[16,16]) 1 ∧
    paddedScan (N152CarrySeparation.NeutralRunInverse.aligned V 0 1) 1 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 1).reverse 1) 4=R++[10]

theorem closing_q11_raw_three_direct_nine
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,4,3,10,17,12,11]) :
    ClosingOpeningWholeState Q B n ∧
      Q9FourCellResidual (Q 9) ((Q 11).drop 4) 2 ∧
      DirectNineResidual (Q 9) ((Q 11).drop 9) := by
  have hPrefix4 : (Q 11).take 4=[9,11,10,2+2] := by
    have hTake := congrArg (fun xs : List Nat => xs.take 4) hPrefix
    simpa [List.take_take] using hTake
  have hOld := closing_q11_nine_eleven_ten_four_cell Q B n 2
    (Or.inl rfl) hWhole hPrefix4
  have hFour := hOld.2
  obtain ⟨A,hCases,hA,hAImage,hAr,hMap⟩ := hOld.2
  have hFourData :
      Q 9=15::13::10::10::A ∧ Terminal16State (A++[16,16]) 6 := by
    rcases hCases with ⟨_,hWord,hT⟩ | ⟨hBad,_,_⟩
    · exact ⟨hWord,hT⟩
    · omega
  have hSplit : Q 11=[9,11,10,4,3,10,17,12,11]++(Q 11).drop 9 := by
    simpa only [hPrefix] using (List.take_append_drop 9 (Q 11)).symm
  have hDrop4 : (Q 11).drop 4=3::10::17::12::11::(Q 11).drop 9 := by
    have hDrop := congrArg (fun xs : List Nat => xs.drop 4) hSplit
    simpa only [List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
      using hDrop
  have hFourMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned A 1 1) 0 1
      (2+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned A 1 1).reverse 1) 4=
      3::10::17::12::11::((Q 11).drop 9++[10]) := by
    simpa only [List.cons_append] using
      hMap.trans (congrArg (fun xs : List Nat => xs++[10]) hDrop4)
  obtain ⟨U,hAU,hU,hUImage,hUr,hUTerminal,hUMap⟩ :=
    phase10_raw_three_fifth_direct A (17::12::11::((Q 11).drop 9++[10]))
      hA hAImage hAr hFourData.2 hFourMap
  have hSixth := complete_raw_three_sixth_cases U ((Q 11).drop 9)
    hU hUImage hUr hUTerminal hUMap
  obtain ⟨H,hUH,hH,hHImage,hHr,hHTerminal,hHMap⟩ :=
    complete_raw_three_sixth_eight U ((Q 11).drop 9) hSixth
  have hRest : (Q 11).drop 9++[10]≠[] := by
    intro hz
    have hLength := congrArg List.length hz
    simp only [List.length_append,List.length_cons,List.length_nil] at hLength
    omega
  obtain ⟨V,hHV,hV,hVImage,hVr,hVTerminal,hVMap⟩ :=
    complete_fourteen_six_eight_rigidity H ((Q 11).drop 9++[10]) hRest
      hH hHImage hHr hHTerminal hHMap
  have hWord : Q 9=15::13::10::10::10::8::14::6::8::V := by
    rw [hFourData.1,hAU,hUH,hHV]
  exact ⟨hWhole,hFour,V,hWord,hV,hVImage,hVr,hVTerminal,hVMap⟩

#print axioms closing_q11_raw_three_direct_nine
end B537Q9RawThreeDirectNine
end UniformCapLeftTailDynamics
