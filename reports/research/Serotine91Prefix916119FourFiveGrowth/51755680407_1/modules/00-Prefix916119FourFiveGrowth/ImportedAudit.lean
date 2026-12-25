import P196.Direct196Nongrowth.Prefix916119FourFiveGrowth

open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open DecimalPrefixObstruction SevenColumnProjection
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hN : 5 ≤ nextWidth q L)
    (hp : wordPrefix (nextColumns q L) 5 = [4,18,5,4,12]) :
    6 ≤ L ∧ carry q L = 0 ∧ wordPrefix q 5 = [2,9,2,12,5] :=
  P196.Direct196Nongrowth.Prefix916119FourFiveGrowth.prefix_4185412_inverse q L ha hN hp

example
    (n t : Nat) (hn : 0 < n) (ht : 3 ≤ t)
    (d : Nat → Nat) (L : Nat) (hd : Canonical (orbit n t) d L)
    (hL : 5 ≤ L) (hp : wordPrefix (columnSum d L) 5 = [4,18,5,4,12]) :
    False :=
  P196.Direct196Nongrowth.Prefix916119FourFiveGrowth.numeric_after_three_no_cut_prefix n t hn ht d L hd hL hp

example (q : Nat → Nat) (L r : Nat)
    (hr : r = 4 ∨ r = 5) (ha : Admissible L q)
    (hN : 5 ≤ nextWidth q L)
    (hp : wordPrefix (nextColumns q L) 5 = [9,16,11,9,r])
    (hz : carry q L = 0) :
    6 ≤ L ∧ wordPrefix q 5 = [4,18,5,4,12] :=
  P196.Direct196Nongrowth.Prefix916119FourFiveGrowth.nongrowing_source q L r hr ha hN hp hz

example
    (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (e d : Nat → Nat) (W L r : Nat) (hr : r = 4 ∨ r = 5)
    (he : Canonical (orbit n (t-1)) e W)
    (hd : Canonical (orbit n t) d L) (hL : 5 ≤ L)
    (hp : wordPrefix (columnSum d L) 5 = [9,16,11,9,r]) :
    6 ≤ W ∧ columnSum e W 0 = 18 ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 :=
  P196.Direct196Nongrowth.Prefix916119FourFiveGrowth.numeric_after_four_growth n t hn ht e d W L r hr he hd hL hp

example
    (t : Nat) (e d : Nat → Nat) (W L r : Nat) (hr : r = 4 ∨ r = 5)
    (he : Canonical (orbit 196 (t-1)) e W)
    (hd : Canonical (orbit 196 t) d L) (hL : 5 ≤ L)
    (hp : wordPrefix (columnSum d L) 5 = [9,16,11,9,r]) :
    6 ≤ W ∧ columnSum e W 0 = 18 ∧
      carry (columnSum e W) W = 1 ∧ L = W+1 :=
  P196.Direct196Nongrowth.Prefix916119FourFiveGrowth.actual196_growth t e d W L r hr he hd hL hp

#print axioms P196.Direct196Nongrowth.Prefix916119FourFiveGrowth.prefix_4185412_inverse
#print axioms P196.Direct196Nongrowth.Prefix916119FourFiveGrowth.numeric_after_three_no_cut_prefix
#print axioms P196.Direct196Nongrowth.Prefix916119FourFiveGrowth.nongrowing_source
#print axioms P196.Direct196Nongrowth.Prefix916119FourFiveGrowth.numeric_after_four_growth
#print axioms P196.Direct196Nongrowth.Prefix916119FourFiveGrowth.actual196_growth
