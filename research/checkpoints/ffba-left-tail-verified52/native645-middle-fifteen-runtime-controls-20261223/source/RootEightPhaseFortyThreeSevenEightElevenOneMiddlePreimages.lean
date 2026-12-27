import P196.UniformCapLeftTailDynamics.RootEightPhaseFortyThreeSevenEightElevenOneTenPreimages

/-! Necessary source bounds for the actual phase49 fourth11/14/15 arms.
The complete phase48 residual retains terminal4 and its true low0 inlet.
Existing phase46 factors and upper bounds can consume these constraints.
This source is pending native elaboration and kernel verification. -/
namespace UniformCapLeftTailDynamics
open N152CarrySeparation N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open N76UniformCapAccounting
open PhaseFortyThreeSevenEvenOpening
open PhaseFortyThreeSevenEightElevenZeroLower

namespace PhaseFortyThreeSevenEightElevenOneMiddlePreimages
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Only five scalar variables enter the finite boundary cases. -/
theorem middle_eight_source_scalar
    (l q s c t : Nat) (hq : q≤1) (hc : c≤1)
    (hL : (l+q)/10=1) (hs : s=l%10+(l+q)%10)
    (he : s%10+(8+(s+c)/10)%10=t)
    (ht : t=11 ∨ t=14 ∨ t=15) :
    11≤l ∧ ((t=14 ∨ t=15) → 13≤l) := by
  have lower : 11≤l := by
    apply Decidable.by_contra
    intro hbad
    have hcases : l=9 ∨ l=10 := by omega
    rcases hcases with rfl|rfl
    all_goals rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
    all_goals rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
    all_goals
      rcases hs with rfl
      simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at hL he <;> omega
  refine ⟨lower,?_⟩
  intro hhigh
  apply Decidable.by_contra
  intro hbad
  have hcases : l=11 ∨ l=12 := by omega
  rcases hcases with rfl|rfl
  all_goals rcases (show q=0 ∨ q=1 by omega) with rfl|rfl
  all_goals rcases (show c=0 ∨ c=1 by omega) with rfl|rfl
  all_goals
    rcases hs with rfl
    simp only [Nat.reduceAdd,Nat.reduceDiv,Nat.reduceMod] at he <;> omega

/-- The source and both carries belong to the identical aligned word.
The complete terminal4 equation is a premise, including the empty-border
boundary excluded by the explicit source/target nonemptiness hypotheses. -/
theorem middle_eight_source_bounds
    (L U T : List Nat) (t : Nat) (hL : bounded L) (hU : bounded U)
    (hLne : L≠[]) (hUne : U≠[])
    (hUword : U=aligned L 0 1) (hLr : exitCarry L.reverse 1=1)
    (h48 : eightElevenPhase48Tail 8 U=(t::T)++[4])
    (ht : t=11 ∨ t=14 ∨ t=15) :
    11≤L.headD 0 ∧ ((t=14 ∨ t=15) → 13≤L.headD 0) := by
  have hq := ffba_seven_even_tail_bound L 1 hL (by decide)
  have hc := ffba_seven_even_tail_bound U 0 hU (by decide)
  have hquot : (L.headD 0+exitCarry L.tail.reverse 1)/10=1 :=
    (ffba_seven_even_reverse_head L 1 hLne).symm.trans hLr
  have hAligned : U.headD 0=L.headD 0%10+
      (L.headD 0+exitCarry L.tail.reverse 1)%10 := by
    simpa only [Nat.add_zero] using
      ffba_seven_even_aligned_head L U 0 1 hLne hUword
  have hUr := ffba_seven_even_reverse_head U 0 hUne
  have hfirst := ffba_seven_even_padded_head U (t::T) 0 0
    ((8+exitCarry U.reverse 0)%10) (2+exitCarry U 0) 4
    hUne (by intro hn; cases hn) h48
  have hhead : U.headD 0%10+
      (8+(U.headD 0+exitCarry U.tail.reverse 0)/10)%10=t := by
    simpa only [List.headD_cons,Nat.add_zero,hUr] using hfirst
  exact middle_eight_source_scalar (L.headD 0)
    (exitCarry L.tail.reverse 1) (U.headD 0)
    (exitCarry U.tail.reverse 0) t hq hc hquot hAligned hhead ht

#print axioms middle_eight_source_scalar
#print axioms middle_eight_source_bounds
end PhaseFortyThreeSevenEightElevenOneMiddlePreimages
end UniformCapLeftTailDynamics
