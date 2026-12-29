import P196.Direct196Nongrowth.FirstThreePrefixExclusion
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open DecimalPrefixObstruction
open P196.Direct196Nongrowth.FirstThreePrefixPredecessors
open P196.Direct196Nongrowth.FirstThreePrefixExclusion
set_option autoImplicit false
set_option Elab.async false

example (r : Nat → Nat) (N : Nat) (hr : Admissible N r)
    (hWord : 3 ≤ nextWidth r N ∧ nextColumns r N 0=14 ∧
      nextColumns r N 1=9 ∧ nextColumns r N 2=5) :
    carry r N=0 ∧ (3 ≤ N ∧ r 0=7 ∧ r 1=4 ∧ r 2=12) ∧
      carry r 1=0 ∧ carry r 2=0 ∧ carry r 3=1 ∧
      backCarry r N 1=0 ∧ backCarry r N 2=1 ∧ backCarry r N 3=1 :=
  raw_fourteen_nine_five_inverse r N hr hWord

example (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hGrow : carry q N=1)
    (hWord : 3 ≤ nextWidth q N ∧ nextColumns q N 0=5 ∧
      nextColumns q N 1=4 ∧ nextColumns q N 2=15) :
    (3 ≤ N ∧ q 0=14 ∧ q 1=9 ∧ q 2=5) ∧
      carry q 1=1 ∧ carry q 2=1 ∧ carry q 3=0 ∧
      backCarry q N 1=0 ∧ backCarry q N 2=0 :=
  raw_growing_five_four_fifteen_inverse q N hq hGrow hWord

example (n t : Nat) (hn : 0 < n) (ht : 4 ≤ t)
    (q : Nat → Nat) (L : Nat) (hq : Canonical (orbit n t) q L) :
    ¬ (3 ≤ L ∧ columnSum q L 0=14 ∧ columnSum q L 1=9 ∧ columnSum q L 2=5) :=
  numeric_after_four_no_fourteen_nine_five n t hn ht q L hq

example (n t : Nat) (hn : 0 < n) (ht : 5 ≤ t)
    (p : Nat → Nat) (L : Nat) (hp : Canonical (orbit n t) p L) :
    ¬ (3 ≤ L ∧ columnSum p L 0=5 ∧ columnSum p L 1=4 ∧ columnSum p L 2=15) :=
  numeric_after_five_no_five_four_fifteen n t hn ht p L hp

example (t : Nat) (ht : 5 ≤ t) (p : Nat → Nat) (L : Nat)
    (hp : Canonical (orbit 196 t) p L) :
    ¬ (3 ≤ L ∧ columnSum p L 0=5 ∧ columnSum p L 1=4 ∧ columnSum p L 2=15) :=
  decimal196_after_five_no_five_four_fifteen t ht p L hp

#print axioms P196.Direct196Nongrowth.FirstThreePrefixPredecessors.raw_fourteen_nine_five_inverse
#print axioms P196.Direct196Nongrowth.FirstThreePrefixPredecessors.raw_growing_five_four_fifteen_inverse
#print axioms P196.Direct196Nongrowth.FirstThreePrefixExclusion.numeric_after_four_no_fourteen_nine_five
#print axioms P196.Direct196Nongrowth.FirstThreePrefixExclusion.numeric_after_five_no_five_four_fifteen
#print axioms P196.Direct196Nongrowth.FirstThreePrefixExclusion.decimal196_after_five_no_five_four_fifteen
