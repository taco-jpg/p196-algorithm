import P196.Direct196Nongrowth.Earlier000EightSixFiveFlat
open Lychrel196 DecimalDigits FoldedDecimal NormalizationBridge
open CarryHistory SevenColumnProjection OverflowCarryNormalization
open SevenColumn (NoOverflow)
open P196.Direct196Nongrowth.Earlier000EightSixFiveFlat
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000

example (q : Nat → Nat) (K : Nat) (ha : Admissible K q) (hK : 5 ≤ K)
    (hZero : carry q K = 0)
    (hp : ((wordPrefix (nextColumns q K) 5) = [8,6,13,17,4] ∨ (wordPrefix (nextColumns q K) 5) = [8,6,13,17,9] ∨ (wordPrefix (nextColumns q K) 5) = [8,6,18,7,4])) :
    (carry q 1 = 0 ∧ carry q (K-1) = 0 ∧
  carry q 2 = 0 ∧ carry q (K-2) = 0 ∧ carry q 3 = 0 ∧
  (((wordPrefix (nextColumns q K) 5) = [8,6,13,17,4] ∧ wordPrefix q 5 = [4,3,6,18,11] ∧
      carry q (K-3) = 1 ∧ carry q 4 = 1 ∧ carry q (K-4) = 1 ∧
      carry q 5 = 1 ∧ carry q (K-5) = 1) ∨
   ((wordPrefix (nextColumns q K) 5) = [8,6,13,17,9] ∧ wordPrefix q 5 = [4,3,6,18,14] ∧
      carry q (K-3) = 1 ∧ carry q 4 = 1 ∧ carry q (K-4) = 1 ∧
      carry q 5 = 1 ∧ carry q (K-5) = 0) ∨
   ((wordPrefix (nextColumns q K) 5) = [8,6,18,7,4] ∧ wordPrefix q 5 = [4,3,9,3,12] ∧
      carry q (K-3) = 0 ∧ carry q 4 = 0 ∧ carry q (K-4) = 1 ∧
      carry q 5 = 1 ∧ carry q (K-5) = 0))) := by
  exact nongrowing_eight_six_five_ports q K ha hK hZero hp

#print axioms nongrowing_eight_six_five_ports

example (t L : Nat) (d : Nat → Nat) (hL : 5 ≤ L)
    (hd : Canonical (orbit 196 t) d L)
    (hp : ((wordPrefix (columnSum d L) 5) = [8,6,13,17,4] ∨ (wordPrefix (columnSum d L) 5) = [8,6,13,17,9] ∨ (wordPrefix (columnSum d L) 5) = [8,6,18,7,4])) :
    ∃ e K, Canonical (orbit 196 (t-1)) e K ∧
      Admissible K (columnSum e K) ∧ K = L ∧ 5 ≤ K ∧
      nextWidth (columnSum e K) K = L ∧
      (∀ i, i < L → nextColumns (columnSum e K) K i = columnSum d L i) ∧
      carry (columnSum e K) K = 0 ∧
      NoOverflow (wordPrefix (columnSum d L) 5) (wordPrefix (columnSum e K) 5) 0 0 ∧
      (carry (columnSum e K) 1 = 0 ∧ carry (columnSum e K) (K-1) = 0 ∧
  carry (columnSum e K) 2 = 0 ∧ carry (columnSum e K) (K-2) = 0 ∧ carry (columnSum e K) 3 = 0 ∧
  (((wordPrefix (columnSum d L) 5) = [8,6,13,17,4] ∧ wordPrefix (columnSum e K) 5 = [4,3,6,18,11] ∧
      carry (columnSum e K) (K-3) = 1 ∧ carry (columnSum e K) 4 = 1 ∧ carry (columnSum e K) (K-4) = 1 ∧
      carry (columnSum e K) 5 = 1 ∧ carry (columnSum e K) (K-5) = 1) ∨
   ((wordPrefix (columnSum d L) 5) = [8,6,13,17,9] ∧ wordPrefix (columnSum e K) 5 = [4,3,6,18,14] ∧
      carry (columnSum e K) (K-3) = 1 ∧ carry (columnSum e K) 4 = 1 ∧ carry (columnSum e K) (K-4) = 1 ∧
      carry (columnSum e K) 5 = 1 ∧ carry (columnSum e K) (K-5) = 0) ∨
   ((wordPrefix (columnSum d L) 5) = [8,6,18,7,4] ∧ wordPrefix (columnSum e K) 5 = [4,3,9,3,12] ∧
      carry (columnSum e K) (K-3) = 0 ∧ carry (columnSum e K) 4 = 0 ∧ carry (columnSum e K) (K-4) = 1 ∧
      carry (columnSum e K) 5 = 1 ∧ carry (columnSum e K) (K-5) = 0))) := by
  exact actual_eight_six_five_flat_predecessor t L d hL hd hp

#print axioms actual_eight_six_five_flat_predecessor
