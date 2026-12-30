import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeSixth
import P196.UniformCapLeftTailDynamics.RootEightB537Q9RawThreeFifthSameWord

/-! SAME-whole sixth-source4/8 alternatives for original raw3.
Original n and the distinct source cut5, target cut9, and literal residual cells remain.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open ClosingOpeningSameWordPredecessor
open B537Q9FourCellRigidity B537Q9RawThreeFifthSameWord B537Q9RawThreeSixth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537Q9RawThreeSixthSameWord

def Q9RawThreeSixthResidual (X R : List Nat) : Prop :=
  ∃ U, X=15::13::10::10::10::U ∧ RawThreeSixthCases U R

theorem closing_q11_raw_three_sixth
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 11).take 9=[9,11,10,4,3,10,17,12,11]) :
    ClosingOpeningWholeState Q B n ∧
      Q9FourCellResidual (Q 9) ((Q 11).drop 4) 2 ∧
      Q9RawThreeFifthResidual (Q 9) ((Q 11).drop 6) ∧
      Q9RawThreeSixthResidual (Q 9) ((Q 11).drop 9) := by
  have hPrefix6 : (Q 11).take 6=[9,11,10,4,3,10] := by
    have hSix := congrArg (fun xs : List Nat => xs.take 6) hPrefix
    simpa [List.take_take] using hSix
  have hOld := closing_q11_raw_three_fifth Q B n hWhole hPrefix6
  have hFour := hOld.2.1
  have hFifth := hOld.2.2
  have hSplit : Q 11=[9,11,10,4,3,10,17,12,11]++(Q 11).drop 9 := by
    rw [←hPrefix,List.take_append_drop]
  have hRest : (Q 11).drop 6=17::12::11::(Q 11).drop 9 := by
    simpa using congrArg (fun xs : List Nat => xs.drop 6) hSplit
  obtain ⟨U,hSource,hU,hImage,hReverse,hTerminal,hMap⟩ := hOld.2.2
  have hFull : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned U 1 1) 0 1
      (1+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned U 1 1).reverse 1) 4=
      10::17::12::11::((Q 11).drop 9++[10]) := by
    simpa only [hRest,List.cons_append] using hMap
  have hCases := complete_raw_three_sixth_cases U ((Q 11).drop 9)
    hU hImage hReverse hTerminal hFull
  exact ⟨hWhole,hFour,hFifth,U,hSource,hCases⟩

#print axioms closing_q11_raw_three_sixth
end B537Q9RawThreeSixthSameWord
end UniformCapLeftTailDynamics
