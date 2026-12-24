import P196.Direct196Nongrowth.Prefix10690Ancestry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
open P196.Direct196Nongrowth.Prefix10690Ancestry
set_option autoImplicit false
set_option Elab.async false

example : ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q)
    (_hp : (4 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 10 ∧ (nextColumns q L) 1 = 6 ∧ (nextColumns q L) 2 = 9 ∧ (nextColumns q L) 3 = 0)),
    carry q L = 0 ∧ (4 ≤ L ∧ q 0 = 5 ∧ q 1 = 3 ∧ q 2 = 4 ∧ q 3 = 10) :=
  P196.Direct196Nongrowth.Prefix10690Ancestry.prefix_10690_inverse

example : ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q)
    (_hp : (4 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 5 ∧ (nextColumns q L) 1 = 3 ∧ (nextColumns q L) 2 = 4 ∧ (nextColumns q L) 3 = 10)),
    carry q L = 0 ∧ (4 ≤ L ∧ q 0 = 2 ∧ q 1 = 11 ∧ q 2 = 11 ∧ q 3 = 14) :=
  P196.Direct196Nongrowth.Prefix10690Ancestry.prefix_53410_inverse

example : ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q)
    (_hp : (4 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 2 ∧ (nextColumns q L) 1 = 11 ∧ (nextColumns q L) 2 = 11 ∧ (nextColumns q L) 3 = 14)),
    carry q L = 0 ∧ (4 ≤ L ∧ q 0 = 1 ∧ q 1 = 5 ∧ q 2 = 15 ∧ q 3 = 16) :=
  P196.Direct196Nongrowth.Prefix10690Ancestry.prefix_2111114_inverse

example : ∀ (n : Nat) (_hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n 4) d L),
    ¬ (4 ≤ L ∧ (columnSum d L) 0 = 10 ∧ (columnSum d L) 1 = 6 ∧ (columnSum d L) 2 = 9 ∧ (columnSum d L) 3 = 0) :=
  P196.Direct196Nongrowth.Prefix10690Ancestry.numeric_four_step_no_prefix

example : ∀ (n t : Nat) (_hn : 0 < n) (_ht : 4 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n t) d L),
    ¬ (4 ≤ L ∧ (columnSum d L) 0 = 10 ∧ (columnSum d L) 1 = 6 ∧ (columnSum d L) 2 = 9 ∧ (columnSum d L) 3 = 0) :=
  P196.Direct196Nongrowth.Prefix10690Ancestry.numeric_after_four_no_prefix

example : ∀ (t : Nat) (_ht : 4 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit 196 t) d L),
    ¬ (4 ≤ L ∧ (columnSum d L) 0 = 10 ∧ (columnSum d L) 1 = 6 ∧ (columnSum d L) 2 = 9 ∧ (columnSum d L) 3 = 0) :=
  P196.Direct196Nongrowth.Prefix10690Ancestry.actual196_after_four_no_prefix

#print axioms P196.Direct196Nongrowth.Prefix10690Ancestry.prefix_10690_inverse
#print axioms P196.Direct196Nongrowth.Prefix10690Ancestry.prefix_53410_inverse
#print axioms P196.Direct196Nongrowth.Prefix10690Ancestry.prefix_2111114_inverse
#print axioms P196.Direct196Nongrowth.Prefix10690Ancestry.numeric_four_step_no_prefix
#print axioms P196.Direct196Nongrowth.Prefix10690Ancestry.numeric_after_four_no_prefix
#print axioms P196.Direct196Nongrowth.Prefix10690Ancestry.actual196_after_four_no_prefix
