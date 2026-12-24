import P196.Direct196Nongrowth.Incoming1110LowRuns
import P196.Direct196Nongrowth.Incoming1110MixedRuns
import P196.Direct196Nongrowth.Incoming1110LowDouble
import P196.Direct196Nongrowth.Incoming1110RunGuard
import P196.Direct196Nongrowth.Incoming1110Canonical

/-!
Expanded imported intended-type and axiom audit for five incoming1110
modules and seven public endpoints. Every result is stated in full.
Inactive source only: native compilation and official replay are pending.
-/

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

-- LowRuns: actual second-successor boundary from a zero original left flank.
example (r : Nat → Nat) (L a b : Nat)
    (ha : FoldedDecimal.Admissible L r)
    (hg : DecimalDigits.carry r L = 1)
    (hsource : Direct196Nongrowth.Original110Grammar
      (FoldedDecimal.nextColumns r L) (L + 1))
    (hr : RunAncestry.MaximalRun r L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hlen : a + 1 < b) (hzero : r (a - 1) = 0) (hh : r b < 9) :
    FoldedDecimal.nextColumns (FoldedDecimal.nextColumns r L)
      (L + 1) (a + 1) = 8 :=
  Direct196Nongrowth.incoming1110_zero_left_boundary
    r L a b ha hg hsource hr hal hbr hlen hzero hh

-- LowRuns: every internal original low/low nine-run has at most two positions.
example (r : Nat → Nat) (L a b : Nat)
    (ha : FoldedDecimal.Admissible L r)
    (hg : DecimalDigits.carry r L = 1)
    (hsource : Direct196Nongrowth.Original110Grammar
      (FoldedDecimal.nextColumns r L) (L + 1))
    (hr : RunAncestry.MaximalRun r L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hl : r (a - 1) < 9) (hh : r b < 9) :
    b ≤ a + 2 :=
  Direct196Nongrowth.incoming1110_low_nine_length
    r L a b ha hg hsource hr hal hbr hl hh

-- MixedRuns: length bound and the original-flank sum for a double run.
example (r : Nat → Nat) (L a b : Nat)
    (ha : FoldedDecimal.Admissible L r)
    (hg : DecimalDigits.carry r L = 1)
    (hsource : Direct196Nongrowth.Original110Grammar
      (FoldedDecimal.nextColumns r L) (L + 1))
    (hr : RunAncestry.MaximalRun r L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hop : PaperCompanionRuns.kap (r (a - 1)) +
      PaperCompanionRuns.kap (r b) = 1) :
    b ≤ a + 2 ∧ (b = a + 2 → r (a - 1) + r b ≤ 18) :=
  Direct196Nongrowth.incoming1110_mixed_nine_run_guard
    r L a b ha hg hsource hr hal hbr hop

-- LowDouble: all three necessary alternatives for the two original low flanks.
example (r : Nat → Nat) (L a b : Nat)
    (ha : FoldedDecimal.Admissible L r)
    (hg : DecimalDigits.carry r L = 1)
    (hsource : Direct196Nongrowth.Original110Grammar
      (FoldedDecimal.nextColumns r L) (L + 1))
    (hr : RunAncestry.MaximalRun r L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hdouble : b = a + 2) (hl : r (a - 1) < 9) (hh : r b < 9) :
    ((r (a - 1) = 0 ∧ r b = 1) ∨
      (r (a - 1) = 1 ∧ r b = 0) ∨
      (1 ≤ r (a - 1) ∧ 1 ≤ r b ∧ r (a - 1) + r b ≤ 9)) :=
  Direct196Nongrowth.incoming1110_low_double_guard
    r L a b ha hg hsource hr hal hbr hdouble hl hh

-- RunGuard: the entire universally quantified two-clause conclusion is expanded.
example (r : Nat → Nat) (L : Nat)
    (ha : FoldedDecimal.Admissible L r)
    (hg : DecimalDigits.carry r L = 1)
    (hsource : Direct196Nongrowth.Original110Grammar
      (FoldedDecimal.nextColumns r L) (L + 1)) :
    ∀ a b : Nat, RunAncestry.MaximalRun r L 9 a b → 0 < a → b < L →
      (((r (a - 1) < 9 ∨ r b < 9) → b ≤ a + 2) ∧
        (b = a + 2 →
          PaperCompanionRuns.kap (r (a - 1)) + PaperCompanionRuns.kap (r b) = 1 →
          r (a - 1) + r b ≤ 18)) :=
  Direct196Nongrowth.Research1110.incoming1110_run_guard r L ha hg hsource

-- Canonical: the same represented integer, all three actual carries, fourth output.
example (n : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : DecimalDigits.Canonical n d L)
    (hrep : ∀ i, i < L → DecimalDigits.columnSum d L i = r i)
    (hfirst : DecimalDigits.carry r L = 1)
    (hsecond : DecimalDigits.carry
      (FoldedDecimal.nextColumns r L) (L + 1) = 1)
    (hthird : DecimalDigits.carry
      (FoldedDecimal.nextColumns (FoldedDecimal.nextColumns r L) (L + 1))
      ((L + 1) + 1) = 1)
    (hpal : Lychrel196.Palindrome (Lychrel196.orbit n 4)) :
    ∀ a b : Nat, RunAncestry.MaximalRun r L 9 a b → 0 < a → b < L →
      (((r (a - 1) < 9 ∨ r b < 9) → b ≤ a + 2) ∧
        (b = a + 2 →
          PaperCompanionRuns.kap (r (a - 1)) + PaperCompanionRuns.kap (r b) = 1 →
          r (a - 1) + r b ≤ 18) ∧
        (b = a + 2 → r (a - 1) < 9 → r b < 9 →
          ((r (a - 1) = 0 ∧ r b = 1) ∨
            (r (a - 1) = 1 ∧ r b = 0) ∨
            (1 ≤ r (a - 1) ∧ 1 ≤ r b ∧ r (a - 1) + r b ≤ 9)))) :=
  Direct196Nongrowth.Research1110.canonical_three_overflows_fourth_palindrome_run_constraints
    n d r L hcan hrep hfirst hsecond hthird hpal

-- Actual196: every constraint refers to the original row at t; final clock is t+4.
example (t : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : DecimalDigits.Canonical (Lychrel196.orbit 196 t) d L)
    (hrep : ∀ i, i < L → DecimalDigits.columnSum d L i = r i)
    (hfirst : DecimalDigits.carry r L = 1)
    (hsecond : DecimalDigits.carry
      (FoldedDecimal.nextColumns r L) (L + 1) = 1)
    (hthird : DecimalDigits.carry
      (FoldedDecimal.nextColumns (FoldedDecimal.nextColumns r L) (L + 1))
      ((L + 1) + 1) = 1)
    (hpal : Lychrel196.Palindrome (Lychrel196.orbit 196 (t + 4))) :
    ∀ a b : Nat, RunAncestry.MaximalRun r L 9 a b → 0 < a → b < L →
      (((r (a - 1) < 9 ∨ r b < 9) → b ≤ a + 2) ∧
        (b = a + 2 →
          PaperCompanionRuns.kap (r (a - 1)) + PaperCompanionRuns.kap (r b) = 1 →
          r (a - 1) + r b ≤ 18) ∧
        (b = a + 2 → r (a - 1) < 9 → r b < 9 →
          ((r (a - 1) = 0 ∧ r b = 1) ∨
            (r (a - 1) = 1 ∧ r b = 0) ∨
            (1 ≤ r (a - 1) ∧ 1 ≤ r b ∧ r (a - 1) + r b ≤ 9)))) :=
  Direct196Nongrowth.Research1110.actual196_three_overflows_fourth_palindrome_run_constraints
    t d r L hcan hrep hfirst hsecond hthird hpal

#print axioms Direct196Nongrowth.incoming1110_zero_left_boundary
#print axioms Direct196Nongrowth.incoming1110_low_nine_length
#print axioms Direct196Nongrowth.incoming1110_mixed_nine_run_guard
#print axioms Direct196Nongrowth.incoming1110_low_double_guard
#print axioms Direct196Nongrowth.Research1110.incoming1110_run_guard
#print axioms Direct196Nongrowth.Research1110.canonical_three_overflows_fourth_palindrome_run_constraints
#print axioms Direct196Nongrowth.Research1110.actual196_three_overflows_fourth_palindrome_run_constraints
