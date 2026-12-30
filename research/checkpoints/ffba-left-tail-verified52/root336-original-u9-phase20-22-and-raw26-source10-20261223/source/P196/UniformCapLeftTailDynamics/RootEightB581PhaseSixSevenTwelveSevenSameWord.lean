import P196.UniformCapLeftTailDynamics.RootEightB581PhaseSixSevenTwelveSeven
import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! The SAME complete returning parent at independent cuts3 and8.
This is a necessary residual cover, not a full exclusion.
The original parent parameter n and both complete padded maps are retained.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling PhaseSixteenTwentyPaddedTerminalStates
open PhaseThreeFiveSameWordPredecessor PhaseFiveSevenSameWordPredecessor
open PhaseSevenNineSameWordPredecessor ClosingOpeningSameWordPredecessor
open B581PhaseSixSevenTwelveSeven
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581PhaseSixSevenTwelveSevenSameWord

theorem closing_phase6_seven_twelve_seven_residual
    (Q : Nat → List Nat) (B : List Nat) (n c : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hc : c=2 ∨ c=6)
    (hQ5Prefix : (Q 5).take 3=[7,12,7])
    (hQ7Prefix : (Q 7).take 8=[8,11,10,7,8,8,1,c]) :
    ClosingOpeningWholeState Q B n ∧
    PhaseSixSevenTwelveSevenResidual ((Q 5).drop 3) ((Q 7).drop 8) c ∧
    PhaseSixSevenTwelveSevenCases ((Q 5).drop 3) ((Q 7).drop 8) c := by
  have hThree : PhaseThreeFiveWholeState Q B n := hWhole.1.1.1
  have hFive : PhaseFiveSevenPredecessorPrefix Q B n := hThree.1
  have hSeven := hFive.1.2
  rcases hSeven with
    ⟨U,V,a,A,hVword,hU,hUne,h7,hUr,hUf,h8,h8f,hA,hAne,h6,ha,
      hPrefix6,hResidual6,h6f,h6r,hQ6,hQ7,hV,hRow8,hVf,hVr,
      hMap6,hMapResidual,hMapV,hState7,hStateV,hWhole7,hWholeU,
      hLength7,hLength8,hLength9V,hLength7V,hTakeV,hTake7,hMember,hKeepV,hKeep7⟩
  rcases hFive.2 with
    ⟨U5,V5,a5,A5,b5,C5,hV5,hQ7Word,hQ6Word,hQ5Word,hQ8Word,
      hQ5Bound,hC5,hC5ne,hAligned,hForward,hReverse,hHeadCases,
      hCForward,hAForm,hMap,hMapTail,hVState,hLength56,hLength67,
      hTakeLength,hMem⟩
  let E := (Q 5).drop 3
  let R := (Q 7).drop 8
  have hQ5Split : Q 5=[7,12,7]++E := by
    calc
      Q 5=(Q 5).take 3++E := (List.take_append_drop 3 (Q 5)).symm
      _ =[7,12,7]++E := congrArg (fun W : List Nat => W++E) hQ5Prefix
  have hQ7Split : Q 7=[8,11,10,7,8,8,1,c]++R := by
    calc
      Q 7=(Q 7).take 8++R := (List.take_append_drop 8 (Q 7)).symm
      _ =[8,11,10,7,8,8,1,c]++R :=
        congrArg (fun W : List Nat => W++R) hQ7Prefix
  have hFixedBound : bounded ([7,12,7]++E) :=
    Eq.mp (congrArg bounded hQ5Split) hQ5Bound
  have hE : bounded E := fun x hx =>
    hFixedBound x (List.mem_append_right [7,12,7] hx)
  have hFullImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 5) 1 1) :=
    Eq.mp (congrArg bounded hAligned) hQ6
  have hFixedImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned ([7,12,7]++E) 1 1) :=
    Eq.mp (congrArg (fun W : List Nat =>
      bounded (N152CarrySeparation.NeutralRunInverse.aligned W 1 1)) hQ5Split)
      hFullImage
  have hFixedState : Terminal16State (([7,12,7]++E)++[10,13]) 1 :=
    Eq.mp (congrArg (fun W : List Nat =>
      Terminal16State (W++[10,13]) 1) hQ5Split) hThree.2.2.terminal_five
  have hFixedMap : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned ([7,12,7]++E) 1 1) 0 0
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned ([7,12,7]++E) 1 1).reverse 0) 2=
      Q 7++[4] :=
    Eq.mp (congrArg (fun W : List Nat =>
      paddedScan (N152CarrySeparation.NeutralRunInverse.aligned W 1 1) 0 0
        (1+exitCarry
          (N152CarrySeparation.NeutralRunInverse.aligned W 1 1).reverse 0) 2=
        Q 7++[4]) hQ5Split) hMap
  have hOutput : Q 7++[4]=[8,11,10,7,8,8,1,c]++(R++[4]) := by
    calc
      Q 7++[4]=([8,11,10,7,8,8,1,c]++R)++[4] :=
        congrArg (fun W : List Nat => W++[4]) hQ7Split
      _ =[8,11,10,7,8,8,1,c]++(R++[4]) := List.append_assoc _ _ _
  have hResult := phase6_seven_twelve_seven_from_complete_prefix E R c hc
    hE hFixedImage hFixedState (hFixedMap.trans hOutput)
  exact ⟨hWhole,hResult.1,hResult.2⟩

#print axioms closing_phase6_seven_twelve_seven_residual
end B581PhaseSixSevenTwelveSevenSameWord
end UniformCapLeftTailDynamics
