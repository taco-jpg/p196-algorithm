import P196.Direct196Nongrowth.TwoEntryHeadThirteenObligation

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual
open Direct196Nongrowth.TwoEntryHeadThirteenObligation

set_option autoImplicit false
set_option Elab.async false

example : LateHeadThirteenPairEscape ↔
    (∀ (τ W : Nat) (g : Nat → Nat),
    108 ≤ τ →
    Canonical (orbit 196 τ) g W →
    (∀ s, s ≤ τ → ¬ Palindrome (orbit 196 s)) →
    columnSum g W 0 = 13 →
    ∃ i, 0 < i ∧ i < W ∧
      ¬ Direct196History100.AllowedPair
        (columnSum g W (i - 1)) (columnSum g W i)) := Iff.rfl

example (hEscape : LateHeadThirteenPairEscape)
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hg : Canonical (orbit 196 (t - 2)) g W)
    (hentry : IncomingEntryProfiledRun t L 2 W d e g) :
    columnSum g W 0 ≠ 13 :=
  same_two_head_thirteen_excluded_if hEscape t L W d e g ht hfirst hg hentry

example (hEscape : LateHeadThirteenPairEscape)
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    IncomingEntryCases t L d ∧ RefinedEntryCases t L d ∧
      ∀ (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
        Canonical (orbit 196 (t - 2)) g W →
        IncomingEntryProfiledRun t L 2 W d e g →
        columnSum g W 0 ≠ 13 :=
  first_hit_head_thirteen_excluded_if hEscape t L d ht hcan hfirst hpal

#print axioms Direct196Nongrowth.TwoEntryHeadThirteenObligation.LateHeadThirteenPairEscape
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenObligation.same_two_head_thirteen_excluded_if
#print axioms Direct196Nongrowth.TwoEntryHeadThirteenObligation.first_hit_head_thirteen_excluded_if
