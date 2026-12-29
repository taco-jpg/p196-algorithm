import P196.Direct196Nongrowth.Earlier000OlderFifteenFourActual
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open P196.Direct196Nongrowth.Earlier000OlderFifteenFourActual
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

example
    (t L a b x : Nat) (d : Nat → Nat)
    (hL : 5 ≤ L) (haBit : a < 2) (hbBit : b < 2)
    (hd : Canonical (orbit 196 t) d L)
    (hp : wordPrefix (columnSum d L) 4 = [15,3+9*a,4+9*b,x]) :
    a = 0 ∧ b = 0 ∧
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧ K = L ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      DecimalDigits.carry (columnSum e K) K = 0 ∧
      NoOverflow [15,3+9*a,4+9*b,x] (wordPrefix (columnSum e K) 4) 0 0 ∧
      wordPrefix (columnSum e K) 3 = [7,11,11] := by
  exact actual_fifteen_four_family_zero_bits t L a b x d hL haBit hbBit hd hp

#print axioms P196.Direct196Nongrowth.Earlier000OlderFifteenFourActual.actual_fifteen_four_family_zero_bits
