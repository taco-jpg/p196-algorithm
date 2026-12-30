import P196.UniformCapLeftTailDynamics.RootEightB581Row107U9SevenLateTwentyPhysical
import P196.UniformCapLeftTailDynamics.RootEightB581U9SevenPhaseTwentyFourCut
import P196.UniformCapLeftTailDynamics.RootEightPhaseTwentyFourPhysical

/-! Attach the complete phase24 cut to the SAME original D7 trace.
The legal-return witness is an explicit input. The original five guards,
complete Late22/phase18/20 record, and physical phase23--27 trace remain.
The Q21 and Q23 residual reverse1 carries are independent.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open ClosingOpeningSameWordPredecessor PhaseThirteenCommonSixTerminalCut
open PhaseSixteenEighteenB581ForwardSources B581Row107Q11SurvivorNext
open B581Row107PhaseEightFourThirteen B581Row107ZeroPhaseSixSameWord
open B581Row107U9SevenLateTwentyPhysical B581U9SevenPhaseTwentyFourCut
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107U9SevenLateTwentyFourPhysical

structure U9SevenLateTwentyFourOriginalData
    (Q : Nat → List Nat) (B : List Nat) : Prop where
  earlier : U9SevenLateTwentyOriginalData Q B
  physical_trace : PhaseTwentyThreeTwentySevenTrace Q (Q 23)
  image24_bounded : bounded (aligned (Q 23) 1 1)
  phase24_map : paddedScan (aligned (Q 23) 1 1) 0 0
    (1+exitCarry (aligned (Q 23) 1 1).reverse 0) 2=Q 25++[4]
  late :
    ∀ X : List Nat,
      Q 3=[12,12,10,6,4,10,8,11,13,14,0,9,9,7]++X →
      ∃ U R,
        exitCarry ((Q 19).drop 11).reverse 0=1 ∧
        exitCarry ((Q 21).drop 11).reverse 1≤1 ∧
        Q 23=u9SevenPhaseTwentyThreePrefix
          (exitCarry ((Q 21).drop 11).reverse 1)++U ∧
        (Q 23).drop 10=U ∧ bounded U ∧
        Terminal16State (U++[13])
          (3+exitCarry ((Q 21).drop 11).reverse 1) ∧
        AlignedPaddedState ((Q 21).drop 11) U 1 1 1
          (3+exitCarry ((Q 21).drop 11).reverse 1) 4
          (exitCarry ((Q 21).drop 11).reverse 1) ∧
        paddedScan (aligned ((Q 21).drop 11) 1 1) 0 1
          (3+exitCarry ((Q 21).drop 11).reverse 1+
            exitCarry (aligned ((Q 21).drop 11) 1 1).reverse 1) 4=U ∧
        Q 25=u9SevenPhaseTwentyFivePrefix
          (exitCarry ((Q 21).drop 11).reverse 1)
          (exitCarry U.reverse 1)++R ∧
        (Q 25).drop 10=R ∧ bounded R ∧ R.length=U.length ∧
        exitCarry U.reverse 1≤1 ∧
        Terminal16State (R++[4,10])
          (1+2*exitCarry ((Q 21).drop 11).reverse 1+
            exitCarry U.reverse 1) ∧
        AlignedPaddedState U (R++[4]) 0 1 0
          (1+2*exitCarry ((Q 21).drop 11).reverse 1+
            exitCarry U.reverse 1) 2 (exitCarry U.reverse 1) ∧
        paddedScan (aligned U 0 1) 1 0
          (2*exitCarry ((Q 21).drop 11).reverse 1+
            exitCarry U.reverse 1+exitCarry (aligned U 0 1).reverse 0)
          2=R++[4]

theorem closing_b581_row107_u9_seven_late_twenty_four_physical
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (h : N76UniformCapAccounting.ReturningLeftCap 0 Q)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hB9 : B.take 9=b581Prefix)
    (hC10 : (Q 13).take 10=q13B581Row107)
    (hQ9Ten : (Q 9).take 10=q9FourThirteenPrefix)
    (hQ11Ten : (Q 11).take 10=q11SurvivorFive) :
    ClosingOpeningWholeState Q B n ∧ ZeroPhaseSixData Q B ∧
      U9SevenLateTwentyFourOriginalData Q B := by
  have hOld := closing_b581_row107_u9_seven_late_twenty_physical
    Q B n hWhole hB9 hC10 hQ9Ten hQ11Ten
  have hTrace := returning_phase23_twenty_seven_prefix Q h (Q 23) rfl
  have hTraceCopy := hTrace
  rcases hTraceCopy with
    ⟨hSource,hRow23,hForward,hReverse,hNonempty,hRow24,hImage24,
      hPrefixMap,hTarget,hLater⟩
  have hImage : bounded (aligned (Q 23) 1 1) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hRow24) hImage24
  have hMap : paddedScan (aligned (Q 23) 1 1) 0 0
      (1+exitCarry (aligned (Q 23) 1 1).reverse 0) 2=Q 25++[4] := by
    simpa only [PhaseTwentyFourPrefix.phase24Prefix,hRow24,paddedScan]
      using hPrefixMap
  refine ⟨hOld.1,hOld.2.1,
    { earlier := hOld.2.2
      physical_trace := hTrace
      image24_bounded := hImage
      phase24_map := hMap
      late := ?_ }⟩
  intro X hThree
  obtain ⟨N,T,W,y,hNWord,hTWord,hWWord,hT,hTImage,hW,ht,he,hv,
      hPReverse,hPortRest⟩ := hOld.2.2.late X hThree
  have hTwentyTwo := hOld.2.2.earlier.earlier
  obtain ⟨U,hQ23,hDrop23,hq,hUState,h22Frame,h22Exact⟩ := hTwentyTwo.late
  have hWord23 : Q 23=u9SevenPhaseTwentyThreePrefix
      (exitCarry ((Q 21).drop 11).reverse 1)++U := by
    simpa only [hPReverse,
      B581U9PhaseTwentyTwoResidualCut.u9PhaseTwentyThreePrefix,
      u9SevenPhaseTwentyThreePrefix,Nat.reduceMul,Nat.reduceAdd] using hQ23
  have hFullSource : bounded (u9SevenPhaseTwentyThreePrefix
      (exitCarry ((Q 21).drop 11).reverse 1)++U) :=
    Eq.mp (congrArg (fun A : List Nat => bounded A) hWord23) hSource
  have hU : bounded U := fun a ha =>
    hFullSource a (List.mem_append.mpr (Or.inr ha))
  have hState23 : Terminal16State (U++[13])
      (3+exitCarry ((Q 21).drop 11).reverse 1) := by
    simpa only [hPReverse,Nat.reduceMul,Nat.reduceAdd] using hUState
  have hFrame22 : AlignedPaddedState ((Q 21).drop 11) U 1 1 1
      (3+exitCarry ((Q 21).drop 11).reverse 1) 4
      (exitCarry ((Q 21).drop 11).reverse 1) := by
    simpa only [hPReverse,Nat.reduceMul,Nat.reduceAdd] using h22Frame
  have hExact22 : paddedScan (aligned ((Q 21).drop 11) 1 1) 0 1
      (3+exitCarry ((Q 21).drop 11).reverse 1+
        exitCarry (aligned ((Q 21).drop 11) 1 1).reverse 1) 4=U := by
    simpa only [hPReverse,Nat.reduceMul,Nat.reduceAdd] using h22Exact
  have hImageWord : bounded (aligned (u9SevenPhaseTwentyThreePrefix
      (exitCarry ((Q 21).drop 11).reverse 1)++U) 1 1) :=
    Eq.mp (congrArg (fun A : List Nat => bounded (aligned A 1 1)) hWord23)
      hImage
  have hMapWord : paddedScan (aligned (u9SevenPhaseTwentyThreePrefix
      (exitCarry ((Q 21).drop 11).reverse 1)++U) 1 1) 0 0
      (1+exitCarry (aligned (u9SevenPhaseTwentyThreePrefix
        (exitCarry ((Q 21).drop 11).reverse 1)++U) 1 1).reverse 0)
      2=Q 25++[4] :=
    Eq.mp (congrArg (fun A : List Nat => paddedScan (aligned A 1 1) 0 0
      (1+exitCarry (aligned A 1 1).reverse 0) 2=Q 25++[4]) hWord23) hMap
  obtain ⟨R,hQ25,hDrop25,hR,hLength,hu,hState25,hFrame24,hExact24⟩ :=
    phase24_u9_seven_ten_cell_complete_cut U (Q 25)
      (exitCarry ((Q 21).drop 11).reverse 1)
      hq hU hTarget hImageWord hMapWord
  exact ⟨U,R,hPReverse,hq,hWord23,hDrop23,hU,hState23,hFrame22,hExact22,
    hQ25,hDrop25,hR,hLength,hu,hState25,hFrame24,hExact24⟩

#print axioms closing_b581_row107_u9_seven_late_twenty_four_physical
end B581Row107U9SevenLateTwentyFourPhysical
end UniformCapLeftTailDynamics
