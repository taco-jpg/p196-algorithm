import P196.Direct196Nongrowth.TerminalTailActual196
import P196.Direct196Nongrowth.EarlierHistoryAgeRefinement

/-! Sixteen explicit inputs bind supplied P,G,D to T-6,T-3,T. The terminal
map and complete earlier six-clock cover are derived from the same G.
No head alternative, selected seed, or global first-hit cover is assumed. -/
namespace P196.Direct196Nongrowth.EarlierHistoryRefinement
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalTailOuterHead
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

theorem actual196_refined_history_from_terminal_tail
    (T L W Z : Nat) (p g d : Nat → Nat) (hT : 6 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hd : Canonical (orbit 196 T) d Z)
    (hL : 2 ≤ L)
    (hcG : carry (columnSum g W) W = 1)
    (hcE : carry (nextColumns (columnSum g W) W) (W + 1) = 0)
    (hcQ : carry (nextColumns (nextColumns (columnSum g W) W) (W + 1)) (W + 1) = 0)
    (hD : columnSum d Z 0 ≤ 9) :
    Z = W + 1 ∧
    (∀ i, i < Z → (iterPairs (columnSum g W) W 3).2 i = columnSum d Z i) ∧
    (columnSum g W 0 = 10 ∨ columnSum g W 0 = 11) ∧
    let u := columnSum p L
    (iterPairs u L 3).1 = W ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    (∃ p5 : Nat → Nat,
      Canonical (orbit 196 (T - 5)) p5 (iterPairs u L 1).1 ∧
      ∀ i, i < (iterPairs u L 1).1 →
        columnSum p5 (iterPairs u L 1).1 i = (iterPairs u L 1).2 i) ∧
    (∃ p4 : Nat → Nat,
      Canonical (orbit 196 (T - 4)) p4 (iterPairs u L 2).1 ∧
      ∀ i, i < (iterPairs u L 2).1 →
        columnSum p4 (iterPairs u L 2).1 i = (iterPairs u L 2).2 i) ∧
    RefinedEarlierHistory u L (columnSum g W) ∧
    (8 ≤ T → 3 ≤ L → carry u L = 1 →
      carry (iterPairs u L 1).2 (iterPairs u L 1).1 = 0 →
      carry (iterPairs u L 2).2 (iterPairs u L 2).1 = 0 →
      u 1 = 7 ∨ u 1 = 8) := by
  obtain ⟨hTailWidth, hTailMap, hHead⟩ :=
    actual196_tail100_source_head T W Z g d (by omega) hg hd hcG hcE hcQ hD
  refine ⟨hTailWidth, hTailMap, hHead, ?_⟩
  exact actual196_refined_earlier_history_with_age_pruning T L W p g hT hp hg hL hHead

#print axioms actual196_refined_history_from_terminal_tail
end P196.Direct196Nongrowth.EarlierHistoryRefinement
