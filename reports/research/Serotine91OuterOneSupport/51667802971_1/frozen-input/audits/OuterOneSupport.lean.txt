import P196.Direct196Nongrowth.OuterOneSupport
open P196.Direct196Nongrowth.OuterOneSupport
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false

example : ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q) (_hL : 2 ≤ L) (_hg : carry q L = 1)
    (_h0 : nextColumns q L 0 = 1),
    ∃ x c u : Nat, x ≤ 18 ∧ c ≤ 1 ∧ u < 10 ∧
      nextColumns q L 1 = scalarFirst x c ∧
      nextColumns q L 2 = scalarSecond x c u :=
  P196.Direct196Nongrowth.OuterOneSupport.overflow_scalar_coordinates

example : ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q) (_hN : 3 ≤ nextWidth q L)
    (_h0 : nextColumns q L 0 = 1),
    Support (nextColumns q L 1) (nextColumns q L 2) :=
  P196.Direct196Nongrowth.OuterOneSupport.output_support

example : ∀ (n : Nat) (d e : Nat → Nat) (W N : Nat)
    (_hsource : Canonical n d W) (_htarget : Canonical (step n) e N)
    (_hN : 3 ≤ N) (_h0 : columnSum e N 0 = 1),
    Support (columnSum e N 1) (columnSum e N 2) :=
  P196.Direct196Nongrowth.OuterOneSupport.canonical_output_support

example : ∀ (n t : Nat) (_hn : 0 < n) (_ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n t) d L) (_hL : 3 ≤ L)
    (_h0 : columnSum d L 0 = 1),
    Support (columnSum d L 1) (columnSum d L 2) :=
  P196.Direct196Nongrowth.OuterOneSupport.numeric_after_one_support

example : ∀ (t : Nat) (_ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit 196 t) d L) (_hL : 3 ≤ L)
    (_h0 : columnSum d L 0 = 1),
    Support (columnSum d L 1) (columnSum d L 2) :=
  P196.Direct196Nongrowth.OuterOneSupport.actual196_prefix_support

example : ∀ (a b : Nat),
    Support a b ↔
    ∃ n d e, 0 < n ∧ Canonical n d 7 ∧ Canonical (step n) e 8 ∧
      columnSum e 8 0 = 1 ∧ columnSum e 8 1 = a ∧ columnSum e 8 2 = b :=
  P196.Direct196Nongrowth.OuterOneSupport.support_iff_seven_digit_witness

example : ∀ (a b : Nat),
    Support a b ↔
    ∃ n d e W N, 0 < n ∧ Canonical n d W ∧ Canonical (step n) e N ∧
      3 ≤ N ∧ columnSum e N 0 = 1 ∧ columnSum e N 1 = a ∧
      columnSum e N 2 = b :=
  P196.Direct196Nongrowth.OuterOneSupport.support_iff_one_step

#print axioms P196.Direct196Nongrowth.OuterOneSupport.overflow_scalar_coordinates
#print axioms P196.Direct196Nongrowth.OuterOneSupport.output_support
#print axioms P196.Direct196Nongrowth.OuterOneSupport.canonical_output_support
#print axioms P196.Direct196Nongrowth.OuterOneSupport.numeric_after_one_support
#print axioms P196.Direct196Nongrowth.OuterOneSupport.actual196_prefix_support
#print axioms P196.Direct196Nongrowth.OuterOneSupport.support_iff_seven_digit_witness
#print axioms P196.Direct196Nongrowth.OuterOneSupport.support_iff_one_step
