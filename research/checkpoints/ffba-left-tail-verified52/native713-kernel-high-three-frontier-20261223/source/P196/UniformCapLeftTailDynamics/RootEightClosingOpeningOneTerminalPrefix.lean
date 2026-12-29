import P196.UniformCapLeftTailDynamics.RootEightClosingOpeningSameWordPredecessor

/-! The shortened same-Q1 terminal suffix has reverse inlet1.
It is kept distinct from the older [4,10] suffix, whose effective inlet is0.
The full-prefix border therefore uses the exact checker endpoint1.
SOURCE_ONLY_NATIVE_PENDING. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open PhaseTwentyTwentyFourSixTenSourcePeeling
open ClosingOpeningSameWordPredecessor
open TerminalSixteenExactReversePrefixBounds BackwardResidualCarryCompatibility
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000
namespace ClosingOpeningOneTerminalPrefix

theorem closing_one_short_terminal_prefix
    (Q : Nat → List Nat) (B : List Nat) (n k : Nat)
    (hWhole : ClosingOpeningWholeState Q B n) (hk : k≤(Q 1).length) :
    ClosingOpeningWholeState Q B n ∧ k≤(Q 1).length ∧
      exitCarry ((Q 1).drop k++[10]).reverse 1=
        exitCarry ((Q 1).drop k).reverse 1 ∧
      Terminal16State ((Q 1).take k++((Q 1).drop k++[10])) 4 ∧
      terminal16ExactPrefixPossible ((Q 1).take k) 4
        (exitCarry ((Q 1).drop k).reverse 1)=true ∧
      (k=(Q 1).length →
        exitCarry ((Q 1).drop k).reverse 1=1 ∧
        terminal16ExactPrefixPossible (Q 1) 4 1=true) := by
  have hSuffix := terminal_ten_reverse_one ((Q 1).drop k)
  have hFullBound : bounded (Q 1++[10]) := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hWhole.1.1.2.2.one_bounded x hx
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hx
      subst x
      decide
  have hSplit : (Q 1).take k++((Q 1).drop k++[10])=Q 1++[10] := by
    rw [←List.append_assoc,List.take_append_drop]
  have hBound : bounded ((Q 1).take k++((Q 1).drop k++[10])) := by
    rw [hSplit]
    exact hFullBound
  have hState : Terminal16State ((Q 1).take k++((Q 1).drop k++[10])) 4 := by
    rw [hSplit]
    exact hWhole.2.one_short_terminal
  have hCheck := terminal16_exact_prefix_possible_of_state
    ((Q 1).take k) ((Q 1).drop k++[10]) 4
    (exitCarry ((Q 1).drop k).reverse 1) hBound hState hSuffix.symm
  have hBorder :
      k=(Q 1).length →
        exitCarry ((Q 1).drop k).reverse 1=1 ∧
        terminal16ExactPrefixPossible (Q 1) 4 1=true := by
    intro hK
    have hEmpty : (Q 1).drop k=[] := by
      simpa only [hK] using (List.drop_length (l:=Q 1))
    have hOne : exitCarry ((Q 1).drop k).reverse 1=1 := by
      simp only [hEmpty,List.reverse_nil,exitCarry]
    refine ⟨hOne,?_⟩
    have hCheckOne : terminal16ExactPrefixPossible ((Q 1).take k) 4 1=true := by
      simpa only [hOne] using hCheck
    simpa only [hK,List.take_length] using hCheckOne
  exact ⟨hWhole,hk,hSuffix,hState,hCheck,hBorder⟩

#print axioms UniformCapLeftTailDynamics.ClosingOpeningOneTerminalPrefix.closing_one_short_terminal_prefix
end ClosingOpeningOneTerminalPrefix
end UniformCapLeftTailDynamics
