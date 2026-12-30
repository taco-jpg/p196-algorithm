import P196.UniformCapLeftTailDynamics.RootEightQ11NineThirteenOneEightSevenExclusion
import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor
import P196.UniformCapLeftTailDynamics.RootEightPhaseNineElevenSameWordPredecessor

/-! The complete shared-prefix obstruction on the SAME original whole Q/B/n.
The fixed cut5 does not modify or constrain n. No B581 or row107 premise,
finite inverse cover, or finite-length bound is introduced.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseNineElevenSameWordPredecessor ClosingOpeningSameWordPredecessor
open Q11NineThirteenOneEightSevenExclusion
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace Q11NineThirteenOneEightSevenSameWord

theorem closing_q11_shared_five_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) :
    ClosingOpeningWholeState Q B n ∧ (Q 11).take 5≠[9,13,1,8,7] := by
  refine ⟨hWhole,?_⟩
  intro hPrefix
  have hNine : PhaseNineElevenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1
  rcases hNine with
    ⟨hEarlier,_,hSource,_,hRow10,_,hReverse,_,hMap,hTerminal,
      _,_,_,_,_,_,_⟩
  have hImage : bounded (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) := by
    simpa only [hRow10] using hEarlier.1.2.1
  have hSplit : Q 11=[9,13,1,8,7]++(Q 11).drop 5 := by
    rw [←hPrefix,List.take_append_drop]
  have hFull : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1) 0 1
      (6+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned (Q 9) 1 1).reverse 1) 4=
      9::13::1::8::7::((Q 11).drop 5++[10]) := by
    simpa only [List.cons_append,List.nil_append] using
      hMap.trans (congrArg (fun W : List Nat => W++[10]) hSplit)
  exact complete_q9_q11_shared_prefix_impossible (Q 9) ((Q 11).drop 5)
    hSource hImage hReverse hTerminal hFull

#print axioms closing_q11_shared_five_impossible
end Q11NineThirteenOneEightSevenSameWord
end UniformCapLeftTailDynamics
