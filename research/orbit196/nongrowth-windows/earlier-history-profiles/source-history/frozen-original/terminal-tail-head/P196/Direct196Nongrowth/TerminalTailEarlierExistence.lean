import P196.Direct196Nongrowth.EarlierHistoryFromTerminalTail

/-! The earlier canonical source is supplied by the accepted literal196
width theorem, without an assumed or selected predecessor. Its exact numeric
width bounds, all six clocks, and every active canonical map are retained. -/
namespace P196.Direct196Nongrowth.EarlierHistoryRefinement
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 200000

/-- Twelve explicit inputs concern only the supplied G and terminal D.
The actual earlier source at T-6 and its complete history are derived. -/
theorem actual196_terminal_tail_supplies_earlier_history
    (T W Z : Nat) (g d : Nat → Nat) (hT : 6 ≤ T)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hd : Canonical (orbit 196 T) d Z)
    (hcG : carry (columnSum g W) W = 1)
    (hcE : carry (nextColumns (columnSum g W) W) (W + 1) = 0)
    (hcQ : carry (nextColumns (nextColumns (columnSum g W) W) (W + 1)) (W + 1) = 0)
    (hD : columnSum d Z 0 ≤ 9) :
    Z = W + 1 ∧
    (∀ i, i < Z → (iterPairs (columnSum g W) W 3).2 i = columnSum d Z i) ∧
    (columnSum g W 0 = 10 ∨ columnSum g W 0 = 11) ∧
    ∃ (p : Nat → Nat) (L : Nat),
      Canonical (orbit 196 (T - 6)) p L ∧
      (T - 6) + 11 ≤ 4 * L ∧ 2 * L ≤ (T - 6) + 7 ∧ 3 ≤ L ∧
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
  obtain ⟨p, L, hp, hLower, hUpper⟩ := DecimalWidthGrowth.numeric196_width_bounds (T - 6)
  have hL : 3 ≤ L := by omega
  obtain ⟨hTailWidth, hTailMap, hHead, hEarlier⟩ :=
    actual196_refined_history_from_terminal_tail T L W Z p g d hT hp hg hd
      (by omega) hcG hcE hcQ hD
  exact ⟨hTailWidth, hTailMap, hHead, p, L, hp, hLower, hUpper, hL, hEarlier⟩

#print axioms actual196_terminal_tail_supplies_earlier_history
end P196.Direct196Nongrowth.EarlierHistoryRefinement
