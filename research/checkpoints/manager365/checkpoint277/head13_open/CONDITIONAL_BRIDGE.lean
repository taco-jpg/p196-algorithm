import P196.Direct196Nongrowth.TwoEntryActualPrefixResidual

/-!
One explicitly OPEN actual-history obligation for the entire incoming-head
13 case. No theorem proving this obligation is supplied. Its scope is
future-independent: it uses only the actual row and the no-earlier-hit
history through that row. It is stronger than the remaining k=2 obligation.

The conditional bridges below do not select a new incoming witness and do
not change the operative four-head frontier. They consume hEscape openly.
-/
namespace Direct196Nongrowth.TwoEntryHeadThirteenObligation

open Lychrel196 DecimalDigits FoldedDecimal
open Direct196Nongrowth.IncomingEntryFrontier
open Direct196Nongrowth.TwoEntryActualPrefixResidual

set_option autoImplicit false
set_option Elab.async false

/-- OPEN: actual late words with head 13 leave the projected adjacency
language somewhere. This is a proposition definition, not an axiom or
an accepted invariant. Neither future palindrome nor SourceGuard occurs
in this proposed actual-history statement. -/
def LateHeadThirteenPairEscape : Prop :=
  ∀ (τ W : Nat) (g : Nat → Nat),
    108 ≤ τ →
    Canonical (orbit 196 τ) g W →
    (∀ s, s ≤ τ → ¬ Palindrome (orbit 196 s)) →
    columnSum g W 0 = 13 →
    ∃ i, 0 < i ∧ i < W ∧
      ¬ Direct196History100.AllowedPair
        (columnSum g W (i - 1)) (columnSum g W i)

/-- Conditional sufficiency on the SAME original k=2 witness.
The only new input is the explicitly unproved hEscape obligation. -/
theorem same_two_head_thirteen_excluded_if
    (hEscape : LateHeadThirteenPairEscape)
    (t L W : Nat) (d e g : Nat → Nat)
    (ht : 110 ≤ t)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hg : Canonical (orbit 196 (t - 2)) g W)
    (hentry : IncomingEntryProfiledRun t L 2 W d e g) :
    columnSum g W 0 ≠ 13 := by
  intro h13
  have hage : 108 ≤ t - 2 := by omega
  have hpast : ∀ s, s ≤ t - 2 → ¬ Palindrome (orbit 196 s) := by
    intro s hs
    exact hfirst s (by omega)
  obtain ⟨i, hi, hiW, hbad⟩ := hEscape (t - 2) W g hage hg hpast h13
  have hpairs := (hentry.strong.entry.two_source rfl).2.2
  exact hbad (hpairs i hi hiW)

/-- Retain the literal original seven first-hit inputs after the explicit
future obligation. The whole old result and four-head refinement remain
first; the conditional conclusion applies to every supplied SAME k=2 row.
This theorem does not establish hEscape or an unconditional head exclusion. -/
theorem first_hit_head_thirteen_excluded_if
    (hEscape : LateHeadThirteenPairEscape)
    (t L : Nat) (d : Nat → Nat)
    (ht : 110 ≤ t) (hcan : Canonical (orbit 196 t) d L)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1))) :
    IncomingEntryCases t L d ∧ RefinedEntryCases t L d ∧
      ∀ (g : Nat → Nat) (W : Nat) (e : Nat → Nat),
        Canonical (orbit 196 (t - 2)) g W →
        IncomingEntryProfiledRun t L 2 W d e g →
        columnSum g W 0 ≠ 13 := by
  have hOld := first_hit_two_source_residual t L d ht hcan hfirst hpal
  refine ⟨hOld.1, hOld.2, ?_⟩
  intro g W e hg hentry
  exact same_two_head_thirteen_excluded_if hEscape t L W d e g
    ht hfirst hg hentry

#print axioms LateHeadThirteenPairEscape
#print axioms same_two_head_thirteen_excluded_if
#print axioms first_hit_head_thirteen_excluded_if

end Direct196Nongrowth.TwoEntryHeadThirteenObligation
