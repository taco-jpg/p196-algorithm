import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenLateTwentySixPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseTwentyEightCut

/-! Attach the exact phase28 eighth5 cut to the original D7 parent.
Both Q27 cuts are retained: cut9 is explicitly related to the earlier
cut10, whose four independent carry parameters remain unchanged.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenLateTwentySixPhysical B581U9SevenPhaseTwentySixCut
open B581U9SevenPhaseTwentyEightCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenLateTwentyEightPhysical

structure U9SevenLateTwentyEightOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenLateTwentySixOriginalData Q B
  physical_trace : PhaseTwentySevenThirtyOneTrace Q (Q 27)
  image28_bounded : bounded (aligned (Q 27) 1 1)
  phase28_map : paddedScan (aligned (Q 27) 1 1) 0 1
    (7+exitCarry (aligned (Q 27) 1 1).reverse 1) 4=Q 29++[10]
  late :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      let U := (Q 23).drop 10
      let R := (Q 25).drop 10
      let q := exitCarry ((Q 21).drop 11).reverse 1
      let t := exitCarry U.reverse 1
      let r := exitCarry R.reverse 0
      let u := exitCarry (aligned R 0 0).reverse 0
      let W := (Q 27).drop 9
      let s := exitCarry W.reverse 1
      ∃ T,
        W=(u9SevenPhaseTwentySevenPrefix q t r u).drop 9++(Q 27).drop 10 ∧
        Q 27=u9SevenPhaseTwentySevenNinePrefix++W ∧
        Q 29=u9SevenPhaseTwentyNinePrefix s++T ∧
        (Q 29).drop 9=T ∧ (Q 29).take 9=u9SevenPhaseTwentyNinePrefix s ∧
        bounded W ∧ bounded (aligned W 0 1) ∧ bounded T ∧
        T.length=W.length ∧ s≤1 ∧
        Terminal16State (T++[10,13]) (7+s) ∧
        AlignedPaddedState W (T++[10]) 0 1 1 (7+s) 4 s ∧
        paddedScan (aligned W 0 1) 1 1
          (6+s+exitCarry (aligned W 0 1).reverse 1) 4=T++[10]

theorem closing_b581_row107_u9_seven_late_twenty_eight_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenLateTwentyEightOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_late_twenty_six_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hTrace := hOld.2.2.physical_trace
  have hTraceCopy := hTrace
  rcases hTraceCopy with
    ⟨h27,h27Row,h27Forward,h27Reverse,h28Row,h28,h28Map,h29,hLater⟩
  have hImage : bounded (aligned (Q 27) 1 1) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) h28Row) h28
  have hMap : paddedScan (aligned (Q 27) 1 1) 0 1
      (7+exitCarry (aligned (Q 27) 1 1).reverse 1) 4=Q 29++[10] := by
    simpa only [PhaseTwentyEightPrefix.phase28Prefix,h28Row,paddedScan]
      using h28Map
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      physical_trace := hTrace
      image28_bounded := hImage
      phase28_map := hMap
      late := ?_ }⟩
  intro X hThree
  let U := (Q 23).drop 10
  let R := (Q 25).drop 10
  let q := exitCarry ((Q 21).drop 11).reverse 1
  let t := exitCarry U.reverse 1
  let r := exitCarry R.reverse 0
  let u := exitCarry (aligned R 0 0).reverse 0
  let W := (Q 27).drop 9
  let s := exitCarry W.reverse 1
  obtain ⟨S0,hQ25,hq,ht,hr,hu,hQ27,hDrop27,hTakeNine,hRest⟩ :=
    hOld.2.2.late X hThree
  have hTake27 : (Q 27).take 9=u9SevenPhaseTwentySevenNinePrefix := by
    simpa only [u9SevenPhaseTwentySevenNinePrefix] using hTakeNine
  have hWord27 : Q 27=u9SevenPhaseTwentySevenNinePrefix++W :=
    (List.take_append_drop 9 (Q 27)).symm.trans
      (congrArg (fun A : List Nat => A++W) hTake27)
  have hBridge0 : W=(u9SevenPhaseTwentySevenPrefix q t r u).drop 9++S0 := by
    have hh := congrArg (fun A : List Nat => A.drop 9) hQ27
    simpa only [u9SevenPhaseTwentySevenPrefix,List.cons_append,List.nil_append,
      List.drop_succ_cons,List.drop_zero] using hh
  have hBridge : W=(u9SevenPhaseTwentySevenPrefix q t r u).drop 9++(Q 27).drop 10 :=
    hBridge0.trans (congrArg (fun A : List Nat =>
      (u9SevenPhaseTwentySevenPrefix q t r u).drop 9++A) hDrop27.symm)
  have hFullBound : bounded (u9SevenPhaseTwentySevenNinePrefix++W) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hWord27) h27
  have hW : bounded W := fun a ha =>
    hFullBound a (List.mem_append.mpr (Or.inr ha))
  have hImageWord : bounded (aligned (u9SevenPhaseTwentySevenNinePrefix++W) 1 1) :=
    Eq.mp (congrArg (fun A : List Nat => bounded (aligned A 1 1)) hWord27) hImage
  have hMapWord : paddedScan (aligned (u9SevenPhaseTwentySevenNinePrefix++W) 1 1)
      0 1 (7+exitCarry (aligned (u9SevenPhaseTwentySevenNinePrefix++W) 1 1).reverse 1)
      4=Q 29++[10] :=
    Eq.mp (congrArg (fun A : List Nat => paddedScan (aligned A 1 1) 0 1
      (7+exitCarry (aligned A 1 1).reverse 1) 4=Q 29++[10]) hWord27) hMap
  obtain ⟨T,hQ29,hDrop29,hTake29,hT,hLength,hs,hState,hFrame,hExact⟩ :=
    phase28_u9_seven_nine_cell_complete_cut W (Q 29) hW h29 hImageWord hMapWord
  exact ⟨T,hBridge,hWord27,hQ29,hDrop29,hTake29,hW,hFrame.image_bounded,
    hT,hLength,hs,hState,hFrame,hExact⟩

#print axioms closing_b581_row107_u9_seven_late_twenty_eight_physical
end B581Row107U9SevenLateTwentyEightPhysical
end UniformCapLeftTailDynamics
