import P196.Direct196Nongrowth.OuterOneExtremal
open P196.Direct196Nongrowth.OuterOneExtremal
open P196.Direct196Nongrowth.OuterOneSupport
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false

example : ∀ (x c u : Nat)
    (_hx : x ≤ 18) (_hc : c ≤ 1)
    (_he : scalarFirst x c = scalarSecond x c u + 2),
    c = 0 ∧ u = 0 ∧ 10 ≤ x ∧ x = scalarFirst x c + 8 :=
  P196.Direct196Nongrowth.OuterOneExtremal.scalar_extremal_coordinates

example : ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q) (_hL : 2 ≤ L) (_hg : carry q L = 1)
    (_h0 : nextColumns q L 0 = 1)
    (_hext : nextColumns q L 1 = nextColumns q L 2 + 2),
    7 ≤ L ∧ q 0 = 10 ∧ q 1 = nextColumns q L 1 + 8 ∧ q 2 = 9 ∧
      carry q 1 = 1 ∧ carry q 2 = 1 ∧ carry q 3 = 1 ∧
      carry q (L-2) = 0 ∧ carry q (L-3) = 0 ∧
      9 ≤ nextColumns q L 3 :=
  P196.Direct196Nongrowth.OuterOneExtremal.overflow_extremal_source

example : ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q) (_hN : 3 ≤ nextWidth q L)
    (_h0 : nextColumns q L 0 = 1)
    (_hext : nextColumns q L 1 = nextColumns q L 2 + 2),
    8 ≤ nextWidth q L ∧ 9 ≤ nextColumns q L 3 :=
  P196.Direct196Nongrowth.OuterOneExtremal.output_extremal_rigidity

example : ∀ (n : Nat) (d e : Nat → Nat) (W N : Nat)
    (_hsource : Canonical n d W) (_htarget : Canonical (step n) e N)
    (_hN : 3 ≤ N) (_h0 : columnSum e N 0 = 1)
    (_hext : columnSum e N 1 = columnSum e N 2 + 2),
    8 ≤ N ∧ 9 ≤ columnSum e N 3 :=
  P196.Direct196Nongrowth.OuterOneExtremal.canonical_extremal_rigidity

example : ∀ (n t : Nat) (_hn : 0 < n) (_ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n t) d L) (_hL : 3 ≤ L)
    (_h0 : columnSum d L 0 = 1)
    (_hext : columnSum d L 1 = columnSum d L 2 + 2),
    8 ≤ L ∧ 9 ≤ columnSum d L 3 :=
  P196.Direct196Nongrowth.OuterOneExtremal.numeric_after_one_extremal

example : ∀ (t : Nat) (_ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit 196 t) d L) (_hL : 3 ≤ L)
    (_h0 : columnSum d L 0 = 1)
    (_hext : columnSum d L 1 = columnSum d L 2 + 2),
    8 ≤ L ∧ 9 ≤ columnSum d L 3 :=
  P196.Direct196Nongrowth.OuterOneExtremal.actual196_extremal

#print axioms P196.Direct196Nongrowth.OuterOneExtremal.scalar_extremal_coordinates
#print axioms P196.Direct196Nongrowth.OuterOneExtremal.overflow_extremal_source
#print axioms P196.Direct196Nongrowth.OuterOneExtremal.output_extremal_rigidity
#print axioms P196.Direct196Nongrowth.OuterOneExtremal.canonical_extremal_rigidity
#print axioms P196.Direct196Nongrowth.OuterOneExtremal.numeric_after_one_extremal
#print axioms P196.Direct196Nongrowth.OuterOneExtremal.actual196_extremal
