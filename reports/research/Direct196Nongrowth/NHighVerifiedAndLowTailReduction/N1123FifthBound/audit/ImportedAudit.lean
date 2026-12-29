import P196.Direct196Nongrowth.N1123FifthUpperBound
open DecimalDigits FoldedDecimal DecimalZeroGap Lychrel196 OverflowCarryNormalization
open P196.Direct196Nongrowth.N1123FifthUpperBound
set_option autoImplicit false
set_option Elab.async false

example
    (q : Nat → Nat) (N : Nat) (hq : Admissible N q) (hN : 5 ≤ N)
    (hWord : nextColumns q N 0 = 1 ∧ nextColumns q N 1 = 1 ∧
      nextColumns q N 2 = 2 ∧ nextColumns q N 3 = 3) :
    nextColumns q N 4 ≤ 11 := by
  exact P196.Direct196Nongrowth.N1123FifthUpperBound.one_one_two_three_next_fifth_le_eleven q N hq hN hWord

example
    (n t : Nat) (hn : 0 < n) (ht : 1 ≤ t)
    (p d : Nat → Nat) (N L : Nat)
    (hp : Canonical (orbit n (t - 1)) p N)
    (hd : Canonical (orbit n t) d L) (hL : 6 ≤ L)
    (hWord : columnSum d L 0 = 1 ∧ columnSum d L 1 = 1 ∧
      columnSum d L 2 = 2 ∧ columnSum d L 3 = 3) :
    5 ≤ N ∧ carry (columnSum p N) N = 1 ∧ N + 1 = L ∧
      nextWidth (columnSum p N) N = L ∧
      (∀ i, i < L → nextColumns (columnSum p N) N i = columnSum d L i) ∧
      columnSum d L 4 ≤ 11 := by
  exact P196.Direct196Nongrowth.N1123FifthUpperBound.canonical_one_one_two_three_fifth_le_eleven n t hn ht p d N L hp hd hL hWord

example :
    Admissible 11 ten_bound_counterexample ∧
      nextColumns ten_bound_counterexample 11 0 = 1 ∧
      nextColumns ten_bound_counterexample 11 1 = 1 ∧
      nextColumns ten_bound_counterexample 11 2 = 2 ∧
      nextColumns ten_bound_counterexample 11 3 = 3 ∧
      nextColumns ten_bound_counterexample 11 4 = 11 ∧
      ¬ nextColumns ten_bound_counterexample 11 4 ≤ 10 := by
  exact P196.Direct196Nongrowth.N1123FifthUpperBound.one_one_two_three_fifth_ten_counterexample

#check P196.Direct196Nongrowth.N1123FifthUpperBound.one_one_two_three_next_fifth_le_eleven
#print axioms P196.Direct196Nongrowth.N1123FifthUpperBound.one_one_two_three_next_fifth_le_eleven
#check P196.Direct196Nongrowth.N1123FifthUpperBound.canonical_one_one_two_three_fifth_le_eleven
#print axioms P196.Direct196Nongrowth.N1123FifthUpperBound.canonical_one_one_two_three_fifth_le_eleven
#check P196.Direct196Nongrowth.N1123FifthUpperBound.one_one_two_three_fifth_ten_counterexample
#print axioms P196.Direct196Nongrowth.N1123FifthUpperBound.one_one_two_three_fifth_ten_counterexample
