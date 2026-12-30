import P196.UniformCapLeftTailDynamics.RootEightB537PhaseEightThirteenFiveTen
import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! The SAME accepted Q7/Q8/Q9 parent excludes raw26's13/5/10 branch.
The extended V=U++[4], actual Q7=8::U, literal[10], whole Q/B/n,
and independent target cut7 are retained. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseFourteenThirtySmallOnePrefixInverse
open PhaseSevenNineSameWordPredecessor ClosingOpeningSameWordPredecessor
open B537PhaseEightThirteenFiveTen
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B537PhaseEightThirteenFiveSameWord

theorem closing_q9_thirteen_five_ten_impossible
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n)
    (hPrefix : (Q 9).take 7=[15,13,10,12,13,5,10]) : False := by
  have hParent : PhaseSevenNinePredecessorPrefix Q B n := hWhole.1.1.1.1.1
  obtain ⟨hNine,U,V,a,A,hVWord,hU,hUne,hQ7,hUr,hUf,hQ8,hQ8f,
    hA,hAne,hQ6,ha,hPrefix6,hResidual6,hQ6f,hQ6r,hQ6Bound,hQ7Bound,
    hV,hRow8,hVf,hVr,hMap6,hMapResidual,hMap,hState7,hStateV,
    hWhole7,hWholeU,hLength7,hLength8,hLength9V,hLength7V,
    hTakeV,hTake7,hMember,hKeepV,hKeep7⟩ := hParent
  have hImage : bounded
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) := by
    simpa only [hRow8] using hNine.2.1
  have hSplit : Q 9=[15,13,10,12,13,5,10]++(Q 9).drop 7 := by
    simpa only [hPrefix] using (List.take_append_drop 7 (Q 9)).symm
  have hFull : paddedScan
      (N152CarrySeparation.NeutralRunInverse.aligned V 0 0) 1 0
      (7+exitCarry
        (N152CarrySeparation.NeutralRunInverse.aligned V 0 0).reverse 0) 8=
      15::13::10::12::13::5::10::((Q 9).drop 7++[16]) := by
    simpa only [List.cons_append,List.nil_append] using
      hMap.trans (congrArg (fun xs : List Nat => xs++[16]) hSplit)
  exact phase8_thirteen_five_ten_impossible V ((Q 9).drop 7++[16])
    hV hImage hVr hStateV hFull

#print axioms closing_q9_thirteen_five_ten_impossible
end B537PhaseEightThirteenFiveSameWord
end UniformCapLeftTailDynamics
