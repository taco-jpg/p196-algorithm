import P196.UniformCapLeftTailDynamics.RootEightB581Row107Q11SecondBranchBounds
import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! Exclude the two source-prefix patterns covering five retained words
of original Q11 query642. Independent cuts8/10 do not change parent n.
No finite-cover result is assumed. SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open PhaseTwentyTwentyFourSixTenSourcePeeling
open PhaseElevenThirteenSameWordPredecessor ClosingOpeningSameWordPredecessor
open B581Row107Q11SecondBranchBounds
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace B581Row107Q11SecondBranchSameWord

theorem closing_q11_second_branch_terminal_restrictions
    (Q : Nat → List Nat) (B : List Nat) (n : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) :
    ClosingOpeningWholeState Q B n ∧
      (Q 11).take 8≠q11SecondBranchZero ∧
      (Q 11).take 10≠q11SecondBranchFiveFiveOne := by
  have hEleven : PhaseElevenThirteenPredecessorPrefix Q B n :=
    hWhole.1.1.1.1.1.1.1
  have hTen := hEleven.1
  rcases hTen with ⟨_,_,_,_,_,_,_,hTerminal,_,_,_⟩
  refine ⟨hWhole,?_,?_⟩
  · intro hEight
    have hSplit : Q 11=q11SecondBranchZero++(Q 11).drop 8 := by
      rw [←hEight,List.take_append_drop]
    have hFixed :
        Terminal16State ((q11SecondBranchZero++(Q 11).drop 8)++[10,13]) 6 := by
      rw [hSplit] at hTerminal
      exact hTerminal
    exact second_branch_eighth_zero_impossible ((Q 11).drop 8) hFixed
  · intro hTenPrefix
    have hSplit : Q 11=q11SecondBranchFiveFiveOne++(Q 11).drop 10 := by
      rw [←hTenPrefix,List.take_append_drop]
    have hFixed :
        Terminal16State ((q11SecondBranchFiveFiveOne++(Q 11).drop 10)++[10,13]) 6 := by
      rw [hSplit] at hTerminal
      exact hTerminal
    exact second_branch_five_five_one_impossible ((Q 11).drop 10) hFixed

#print axioms closing_q11_second_branch_terminal_restrictions
end B581Row107Q11SecondBranchSameWord
end UniformCapLeftTailDynamics
