import P196.Direct196Nongrowth.Prefix17159RemainingAncestry
open DecimalDigits FoldedDecimal Lychrel196 OverflowCarryNormalization CarryHistory
set_option autoImplicit false
set_option Elab.async false

/-! All thirteen intended types expand the finite prefix predicates explicitly. -/

example : ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q)
    (_hp : (4 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 10 ∧ (nextColumns q L) 1 = 6 ∧ (nextColumns q L) 2 = 18 ∧ (nextColumns q L) 3 = 0)),
    carry q L = 0 ∧ (4 ≤ L ∧ q 0 = 5 ∧ q 1 = 3 ∧ q 2 = 9 ∧ q 3 = 0) :=
  P196.Direct196Nongrowth.Prefix17159RemainingAncestry.prefix_106180_inverse

example : ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q)
    (_hp : (4 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 10 ∧ (nextColumns q L) 1 = 6 ∧ (nextColumns q L) 2 = 18 ∧ (nextColumns q L) 3 = 9)),
    carry q L = 0 ∧ (4 ≤ L ∧ q 0 = 5 ∧ q 1 = 3 ∧ q 2 = 9 ∧ q 3 = 4) :=
  P196.Direct196Nongrowth.Prefix17159RemainingAncestry.prefix_106189_inverse

example : ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q),
    ¬ (4 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 5 ∧ (nextColumns q L) 1 = 3 ∧ (nextColumns q L) 2 = 9 ∧ (nextColumns q L) 3 = 0) :=
  P196.Direct196Nongrowth.Prefix17159RemainingAncestry.no_output_prefix_5390

example : ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q)
    (_hp : (4 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 5 ∧ (nextColumns q L) 1 = 3 ∧ (nextColumns q L) 2 = 9 ∧ (nextColumns q L) 3 = 4)),
    carry q L = 0 ∧ (4 ≤ L ∧ q 0 = 2 ∧ q 1 = 11 ∧ q 2 = 14 ∧ q 3 = 1) :=
  P196.Direct196Nongrowth.Prefix17159RemainingAncestry.prefix_5394_inverse

example : ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q)
    (_hp : (4 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 2 ∧ (nextColumns q L) 1 = 11 ∧ (nextColumns q L) 2 = 14 ∧ (nextColumns q L) 3 = 1)),
    carry q L = 0 ∧ (4 ≤ L ∧ q 0 = 1 ∧ q 1 = 5 ∧ q 2 = 17 ∧ q 3 = 0) :=
  P196.Direct196Nongrowth.Prefix17159RemainingAncestry.prefix_211141_inverse

example : ∀ (q : Nat → Nat) (L : Nat)
    (_ha : Admissible L q),
    ¬ (3 ≤ (nextWidth q L) ∧ (nextColumns q L) 0 = 10 ∧ (nextColumns q L) 1 = 15 ∧ (nextColumns q L) 2 = 18) :=
  P196.Direct196Nongrowth.Prefix17159RemainingAncestry.no_output_prefix_101518

example : ∀ (n : Nat) (e f : Nat → Nat) (W N : Nat)
    (_hs : Canonical n e W) (_ht : Canonical (step n) f N),
    ¬ (4 ≤ N ∧ (columnSum f N) 0 = 5 ∧ (columnSum f N) 1 = 3 ∧ (columnSum f N) 2 = 9 ∧ (columnSum f N) 3 = 0) :=
  P196.Direct196Nongrowth.Prefix17159RemainingAncestry.canonical_one_step_no_5390

example : ∀ (n : Nat) (_hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n 2) d L),
    ¬ (4 ≤ L ∧ (columnSum d L) 0 = 10 ∧ (columnSum d L) 1 = 6 ∧ (columnSum d L) 2 = 18 ∧ (columnSum d L) 3 = 0) :=
  P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_two_step_no_106180

example : ∀ (n t : Nat) (_hn : 0 < n) (_ht : 2 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n t) d L),
    ¬ (4 ≤ L ∧ (columnSum d L) 0 = 10 ∧ (columnSum d L) 1 = 6 ∧ (columnSum d L) 2 = 18 ∧ (columnSum d L) 3 = 0) :=
  P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_after_two_no_106180

example : ∀ (n : Nat) (_hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n 4) d L),
    ¬ (4 ≤ L ∧ (columnSum d L) 0 = 10 ∧ (columnSum d L) 1 = 6 ∧ (columnSum d L) 2 = 18 ∧ (columnSum d L) 3 = 9) :=
  P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_four_step_no_106189

example : ∀ (n t : Nat) (_hn : 0 < n) (_ht : 4 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n t) d L),
    ¬ (4 ≤ L ∧ (columnSum d L) 0 = 10 ∧ (columnSum d L) 1 = 6 ∧ (columnSum d L) 2 = 18 ∧ (columnSum d L) 3 = 9) :=
  P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_after_four_no_106189

example : ∀ (n : Nat) (_hn : 0 < n) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n 1) d L),
    ¬ (3 ≤ L ∧ (columnSum d L) 0 = 10 ∧ (columnSum d L) 1 = 15 ∧ (columnSum d L) 2 = 18) :=
  P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_one_step_no_101518

example : ∀ (n t : Nat) (_hn : 0 < n) (_ht : 1 ≤ t) (d : Nat → Nat) (L : Nat)
    (_hd : Canonical (orbit n t) d L),
    ¬ (3 ≤ L ∧ (columnSum d L) 0 = 10 ∧ (columnSum d L) 1 = 15 ∧ (columnSum d L) 2 = 18) :=
  P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_after_one_no_101518

#print axioms P196.Direct196Nongrowth.Prefix17159RemainingAncestry.prefix_106180_inverse
#print axioms P196.Direct196Nongrowth.Prefix17159RemainingAncestry.prefix_106189_inverse
#print axioms P196.Direct196Nongrowth.Prefix17159RemainingAncestry.no_output_prefix_5390
#print axioms P196.Direct196Nongrowth.Prefix17159RemainingAncestry.prefix_5394_inverse
#print axioms P196.Direct196Nongrowth.Prefix17159RemainingAncestry.prefix_211141_inverse
#print axioms P196.Direct196Nongrowth.Prefix17159RemainingAncestry.no_output_prefix_101518
#print axioms P196.Direct196Nongrowth.Prefix17159RemainingAncestry.canonical_one_step_no_5390
#print axioms P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_two_step_no_106180
#print axioms P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_after_two_no_106180
#print axioms P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_four_step_no_106189
#print axioms P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_after_four_no_106189
#print axioms P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_one_step_no_101518
#print axioms P196.Direct196Nongrowth.Prefix17159RemainingAncestry.numeric_after_one_no_101518
