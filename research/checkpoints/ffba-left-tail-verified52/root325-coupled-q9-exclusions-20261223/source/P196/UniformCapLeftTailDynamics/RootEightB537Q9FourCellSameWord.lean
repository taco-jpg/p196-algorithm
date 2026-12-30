import P196.UniformCapLeftTailDynamics.RootEightB537Q9FourCellRigidity
import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor
import P196.UniformCapLeftTailDynamics.RootEightPhaseNineElevenSameWordPredecessor

/-! The actual Q9/Q11 four-cell rigidity on the SAME original Q/B/n.
The fixed source/target cut4 does not alter the original n.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseNineElevenSameWordPredecessor ClosingOpeningSameWordPredecessor
open B537Q9FourCellRigidity
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9FourCellSameWord

theorem closing_q11_nine_eleven_ten_four_cell
    (Q : Nat → List Nat) (B : List Nat) (n d : Nat)
    (hd : d=2 ∨ d=6)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 4=[9,11,10,2+d]) :
    ClosingOpeningWholeState Q B n ∧
      Q9FourCellResidual (Q 9) ((Q 11).drop 4) d := by
  have hNine : PhaseNineElevenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1
  rcases hNine with
    ⟨hEarlier,_,hSource,_,hRow10,_,hReverse,_,hMap,hTerminal,
      _,_,_,_,_,_,_⟩
  have hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) := by
    simpa only [hRow10] using hEarlier.1.2.1
  have hSplit : Q 11=[9,11,10,2+d]++(Q 11).drop 4 := by
    rw [←hPrefix,List.take_append_drop]
  have hFull : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) 0 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).reverse 1) 4=
      9::11::10::(2+d)::((Q 11).drop 4++[10]) := by
    simpa only [List.cons_append,List.nil_append] using
      hMap.trans (congrArg (fun xs : List Nat => xs++[10]) hSplit)
  exact ⟨hWhole,complete_q9_q11_four_cell_rigidity
    (Q 9) ((Q 11).drop 4) d hd hSource hImage hReverse hTerminal hFull⟩

#print axioms closing_q11_nine_eleven_ten_four_cell
end B537Q9FourCellSameWord
end UniformCapLeftTailDynamics
