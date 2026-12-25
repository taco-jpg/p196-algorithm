import P196.Direct196Nongrowth.Prefix9161196Growth

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 5 ≤ nextWidth q L)
    (hp : wordPrefix (nextColumns q L) 5 = [9,16,11,9,6])
    (hz : carry q L = 0) :
    6 ≤ L ∧ wordPrefix q 5 = [4,18,5,4,13] :=
  P196.Direct196Nongrowth.Prefix9161196Growth.nongrowing_source q L ha hN hp hz

example
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hp : wordPrefix (columnSum d L) 5 = [9,16,11,9,6]) :
    6 ≤ W ∧ columnSum e W 0 = 18 ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 :=
  P196.Direct196Nongrowth.Prefix9161196Growth.numeric_after_four_growth n t hn ht e d W L he hd hL hp

example
    (t : Nat) (e d : Nat → Nat) (W L : Nat)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L) (hL : 5 ≤ L)
    (hp : wordPrefix (columnSum d L) 5 = [9,16,11,9,6]) :
    6 ≤ W ∧ columnSum e W 0 = 18 ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 :=
  P196.Direct196Nongrowth.Prefix9161196Growth.actual196_growth t e d W L he hd hL hp

#print axioms P196.Direct196Nongrowth.Prefix9161196Growth.nongrowing_source
#print axioms P196.Direct196Nongrowth.Prefix9161196Growth.numeric_after_four_growth
#print axioms P196.Direct196Nongrowth.Prefix9161196Growth.actual196_growth
