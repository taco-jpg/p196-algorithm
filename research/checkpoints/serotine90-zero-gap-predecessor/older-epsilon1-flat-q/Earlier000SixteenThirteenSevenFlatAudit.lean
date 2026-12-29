import P196.Direct196Nongrowth.Earlier000SixteenThirteenSevenFlat

namespace P196.Direct196Nongrowth.Earlier000SixteenThirteenSevenFlatAudit
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open P196.Direct196Nongrowth.Earlier000SixteenThirteenSevenFlat
set_option autoImplicit false
set_option Elab.async false

example (b : Nat) (s : List Nat) (hb : b < 2)
    (h : NoOverflow [16,13,7+9*b,15,9] s 0 0) :
    (b = 0 ∧ (s = [8,6,13,17,4] ∨ s = [8,6,13,17,9])) ∨
      (b = 1 ∧ s = [8,6,18,7,4]) := by
  exact nongrowing_sixteen_thirteen_seven_five b s hb h

#print axioms nongrowing_sixteen_thirteen_seven_five

example (t L b : Nat) (d : Nat → Nat) (hL : 5 ≤ L) (hb : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hpref : wordPrefix (columnSum d L) 5 = [16,13,7+9*b,15,9]) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      Admissible K (columnSum e K) ∧ K = L ∧ 5 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      carry (columnSum e K) K = 0 ∧
      NoOverflow [16,13,7+9*b,15,9] (wordPrefix (columnSum e K) 5) 0 0 ∧
      ((b = 0 ∧
        (wordPrefix (columnSum e K) 5 = [8,6,13,17,4] ∨
         wordPrefix (columnSum e K) 5 = [8,6,13,17,9])) ∨
       (b = 1 ∧ wordPrefix (columnSum e K) 5 = [8,6,18,7,4])) := by
  exact actual_sixteen_thirteen_seven_five_flat_predecessor t L b d hL hb hd hpref

#print axioms actual_sixteen_thirteen_seven_five_flat_predecessor

end P196.Direct196Nongrowth.Earlier000SixteenThirteenSevenFlatAudit
