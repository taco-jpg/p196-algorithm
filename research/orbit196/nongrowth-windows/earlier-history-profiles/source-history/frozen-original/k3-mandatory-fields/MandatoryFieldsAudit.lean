import P196.Direct196Nongrowth.OriginalK3MandatoryFields
open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.TerminalTailOuterHead
open P196.Direct196Nongrowth.EarlierHistoryRefinement
set_option autoImplicit false
set_option Elab.async false

example
    (T W : Nat) (g : Nat → Nat) (hT : 3 ≤ T)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hcG : carry (columnSum g W) W = 1)
    (hlater : ∀ s, T - 3 < s → s ≤ T → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0) :
    let u := columnSum g W
    let v := nextColumns u W
    let r := nextColumns v (W + 1)
    carry v (W + 1) = 0 ∧ carry r (W + 1) = 0 ∧
    ∃ (e q : Nat → Nat),
      Canonical (orbit 196 (T - 2)) e (W + 1) ∧
      (∀ i, i < W + 1 → columnSum e (W + 1) i = v i) ∧
      Canonical (orbit 196 (T - 1)) q (W + 1) ∧
      (∀ i, i < W + 1 → columnSum q (W + 1) i = r i) :=
  actual196_later_nongrowth_flags T W g hT hg hcG hlater

#check @actual196_later_nongrowth_flags
#print axioms actual196_later_nongrowth_flags

example
    (T W Z : Nat) (g d : Nat → Nat) (hT : 6 ≤ T)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hd : Canonical (orbit 196 T) d Z)
    (hcG : carry (columnSum g W) W = 1)
    (hlater : ∀ s, T - 3 < s → s ≤ T → ∀ (f : Nat → Nat) (K : Nat),
      Canonical (orbit 196 s) f K → carry (columnSum f K) K = 0)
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
      u 1 = 7 ∨ u 1 = 8) :=
  actual196_later_nongrowth_supplies_earlier_history T W Z g d hT hg hd hcG hlater hD

#check @actual196_later_nongrowth_supplies_earlier_history
#print axioms actual196_later_nongrowth_supplies_earlier_history

