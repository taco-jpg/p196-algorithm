import P196.Direct196Nongrowth.OuterOne17159Fifth

/-! Source-only intended-type audit; not compiled in this checkpoint. -/
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open P196.Direct196Nongrowth.OuterOne17159Fifth
set_option autoImplicit false
set_option Elab.async false

example (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q) (_hN : 4 ≤ nextWidth q L)
    (_h0 : nextColumns q L 0 = 1) (_h1 : nextColumns q L 1 = 7)
    (_h2 : nextColumns q L 2 = 15) (_h3 : nextColumns q L 3 = 9) :
    carry q L = 1 ∧ 7 ≤ L ∧ q 0 = 10 ∧ carry q 1 = 1 ∧
      ((q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (L-2) = 0 ∧
          extended q L 2 = 9 ∧ q 2 = 9 ∧ carry q 3 = 0 ∧ carry q (L-3) = 0) ∨
        (q 1 = 6 ∧ carry q 2 = 0 ∧ carry q (L-2) = 1 ∧
          extended q L 2 = 8 ∧ q 2 = 18 ∧ carry q 3 = 1) ∨
        (q 1 = 15 ∧ carry q 2 = 1 ∧ carry q (L-2) = 1 ∧
          extended q L 2 = 9 ∧ q 2 = 18 ∧ carry q 3 = 1)) ∧
      ((q 3 = 0 ∧ carry q 4 = 0 ∧ carry q (L-3) = 0) ∨
        (q 3 = 9 ∧ carry q 4 = 1 ∧ carry q (L-3) = 1 ∧ carry q (L-4) = 1)) ∧
      extended q L (L-4) ≤ 1 ∧ nextColumns q L 4 ≤ 10  :=
  prefix_17159_source q L _ha _hN _h0 _h1 _h2 _h3

example (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q) (_hN : 4 ≤ nextWidth q L)
    (_h0 : nextColumns q L 0 = 1) (_h1 : nextColumns q L 1 = 7)
    (_h2 : nextColumns q L 2 = 15) (_h3 : nextColumns q L 3 = 9) :
    8 ≤ nextWidth q L ∧ nextColumns q L 4 ≤ 10  :=
  output_prefix_17159_fifth_le_ten q L _ha _hN _h0 _h1 _h2 _h3

example
    (n : Nat) (d e : Nat → Nat) (W N : Nat)
    (_hsource : Canonical n d W) (_htarget : Canonical (step n) e N)
    (_hN : 4 ≤ N) (_h0 : columnSum e N 0 = 1) (_h1 : columnSum e N 1 = 7)
    (_h2 : columnSum e N 2 = 15) (_h3 : columnSum e N 3 = 9) :
    8 ≤ N ∧ columnSum e N 4 ≤ 10  :=
  canonical_prefix_17159_fifth_le_ten n d e W N _hsource _htarget _hN _h0 _h1 _h2 _h3

example
    (n t : Nat) (_hn : 0 < n) (_ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n t) d L) (_hL : 4 ≤ L)
    (_h0 : columnSum d L 0 = 1) (_h1 : columnSum d L 1 = 7)
    (_h2 : columnSum d L 2 = 15) (_h3 : columnSum d L 3 = 9) :
    8 ≤ L ∧ columnSum d L 4 ≤ 10  :=
  numeric_after_one_prefix_17159_fifth_le_ten n t _hn _ht d L _hd _hL _h0 _h1 _h2 _h3

example
    (t : Nat) (_ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit 196 t) d L) (_hL : 4 ≤ L)
    (_h0 : columnSum d L 0 = 1) (_h1 : columnSum d L 1 = 7)
    (_h2 : columnSum d L 2 = 15) (_h3 : columnSum d L 3 = 9) :
    8 ≤ L ∧ columnSum d L 4 ≤ 10  :=
  actual196_prefix_17159_fifth_le_ten t _ht d L _hd _hL _h0 _h1 _h2 _h3

#print axioms P196.Direct196Nongrowth.OuterOne17159Fifth.prefix_17159_source
#print axioms P196.Direct196Nongrowth.OuterOne17159Fifth.output_prefix_17159_fifth_le_ten
#print axioms P196.Direct196Nongrowth.OuterOne17159Fifth.canonical_prefix_17159_fifth_le_ten
#print axioms P196.Direct196Nongrowth.OuterOne17159Fifth.numeric_after_one_prefix_17159_fifth_le_ten
#print axioms P196.Direct196Nongrowth.OuterOne17159Fifth.actual196_prefix_17159_fifth_le_ten
