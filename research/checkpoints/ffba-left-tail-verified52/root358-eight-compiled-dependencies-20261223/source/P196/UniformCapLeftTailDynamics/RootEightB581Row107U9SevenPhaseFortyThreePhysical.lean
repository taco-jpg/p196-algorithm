import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenPhaseFortyTwoPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseFortyTwoFullCut
import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSixSources

/-! Attach the complete phase42 cut to the SAME original D7 orbit.
The preceding original carry correlation fixes the input prefix at1,15,12.
The surviving actual output is6,7,9. Existing SixSources is reused with
its actual phase33 head12 premise; no second6 theorem is misapplied.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open PhaseFortyOneFortyFiveComplete PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseFortyThreeSixSources
open B581Row107U9SevenPhaseFortyTwoPhysical B581U9SevenPhaseFortyTwoFullCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenPhaseFortyThreePhysical

structure U9SevenPhaseFortyThreeOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenPhaseFortyTwoOriginalData Q B
  late :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      let Y := (Q 42).drop 3
      let Z := (Q 43).drop 3
      (Q 33).headD 0=12 ∧ FortyThreeSixSourceTrace Q ∧
        Q 43=[6,7,9]++Z ∧ (Q 43).take 3=[6,7,9] ∧
        bounded Z ∧ Z.length=Y.length ∧ exitCarry Y.reverse 0≤1 ∧
        exitCarry (Q 42).reverse 0=0 ∧
        paddedScan Y 1 0 (2+exitCarry Y.reverse 0) 2=Z++[4] ∧
        Terminal16State (Q 43++[4,10]) 5 ∧
        Terminal16State (Z++[4,10]) 3 ∧
        (Q 43).tail.headD 0=7 ∧ ((Q 43).drop 2).headD 0=9

theorem closing_b581_row107_u9_seven_phase43_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenPhaseFortyThreeOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_phase42_physical
    Q B n h hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hTraceCopy := hOld.2.2.physical_trace.2.2.2
  obtain ⟨hEdges,U,h42,h43,h44,h45,h41Forward,h42Word,h42Map,
      h43Forward,h43Reverse,h44Word,h44Map,h45Map,h45Word,hU,
      hUNe,hUReverse,h45Reverse,h46Word⟩ := hTraceCopy
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      late := ?_ }⟩
  intro X hThree
  let Y := (Q 42).drop 3
  let Z := (Q 43).drop 3
  obtain ⟨hSourceWord,hY⟩ := hOld.2.2.phase42_three X hThree
  have hMap : phase42Prefix ([1,15,12]++Y)=Q 43++[4] :=
    Eq.mp (congrArg (fun A : List Nat =>
      phase42Prefix A=Q 43++[4]) hSourceWord) h42Map
  obtain ⟨Z0,hWord,hDrop,hTake,hZ,hLength,hNu,hReverse,hScan,hState,hTailState⟩ :=
    phase42_u9_seven_three_cell_complete_cut Y (Q 43) 0 hY h43 (by decide) hMap
  have hCanonical : Z0=Z := hDrop
  subst Z0
  have hWord43 : Q 43=[6,7,9]++Z := hWord
  have hOriginalReverse : exitCarry (Q 42).reverse 0=0 :=
    (congrArg (fun A : List Nat => exitCarry A.reverse 0) hSourceWord).trans hReverse
  obtain ⟨h33Trace,K,L,J,Y0,hQ33,h33Rest⟩ :=
    hOld.2.2.earlier.earlier.earlier.earlier.earlier.earlier.late X hThree
  have hHead33 : (Q 33).headD 0=12 :=
    congrArg (fun A : List Nat => A.headD 0) hQ33
  have hSix := returning_phase33_twelve_phase43_sources Q h hHead33
  have hSixTrace : FortyThreeSixSourceTrace Q := hSix.2.2.2.2.2.2
  have hSecond43 : (Q 43).tail.headD 0=7 :=
    congrArg (fun A : List Nat => A.tail.headD 0) hWord43
  have hThird43 : ((Q 43).drop 2).headD 0=9 :=
    congrArg (fun A : List Nat => (A.drop 2).headD 0) hWord43
  exact ⟨hHead33,hSixTrace,hWord43,hTake,hZ,hLength,hNu,hOriginalReverse,
    hScan,hState,hTailState,hSecond43,hThird43⟩

#print axioms closing_b581_row107_u9_seven_phase43_physical
end B581Row107U9SevenPhaseFortyThreePhysical
end UniformCapLeftTailDynamics
