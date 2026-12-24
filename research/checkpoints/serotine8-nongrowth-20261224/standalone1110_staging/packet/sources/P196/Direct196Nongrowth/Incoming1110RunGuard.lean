import P196.Direct196Nongrowth.Incoming1110LowRuns
import P196.Direct196Nongrowth.Incoming1110MixedRuns

/-!
# Necessary whole-word run guard before a terminal 1110 grammar

Inactive source draft: compilation, same-object replay, and axiom audit
remain pending. The original admissible word actually overflows, and its
literal complete successor satisfies the accepted original110 grammar.

This module combines the separately proved low/low and mixed-flank run
bounds. Its source-only predicate is exactly the two-clause guard in the
preserved proposal. It asserts neither sufficiency nor orbit membership.
-/

namespace Direct196Nongrowth.Research1110

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- Every maximal internal original nine run with a low flank has length
at most two. An opposite-flank double run additionally has flank sum at
most eighteen. All positions belong to the same complete original word. -/
def Incoming1110RunGuard (r : Nat → Nat) (L : Nat) : Prop :=
  ∀ a b : Nat, MaximalRun r L 9 a b → 0 < a → b < L →
    (((r (a - 1) < 9 ∨ r b < 9) → b ≤ a + 2) ∧
      (b = a + 2 → kap (r (a - 1)) + kap (r b) = 1 →
        r (a - 1) + r b ≤ 18))

/-- Necessary original-source constraints for every internal maximal nine
run. The same actual carry and literal width-(L+1) successor are passed
to both component theorems without additional history assumptions. -/
theorem incoming1110_run_guard
    (r : Nat → Nat) (L : Nat)
    (ha : Admissible L r) (hg : carry r L = 1)
    (hsource : Original110Grammar (nextColumns r L) (L + 1)) :
    Incoming1110RunGuard r L := by
  intro a b hr hal hbr
  constructor
  · intro hlow
    by_cases hl : r (a - 1) < 9
    · by_cases hh : r b < 9
      · exact incoming1110_low_nine_length
          r L a b ha hg hsource hr hal hbr hl hh
      · have hn : r b ≠ 9 :=
          hr.2.2.2.2.resolve_left (by omega)
        have hhigh : 10 ≤ r b := by omega
        have hkl : kap (r (a - 1)) = 0 := if_neg (by omega)
        have hkr : kap (r b) = 1 := if_pos hhigh
        have hop : kap (r (a - 1)) + kap (r b) = 1 := by
          rw [hkl, hkr]
        exact (incoming1110_mixed_nine_run_guard
          r L a b ha hg hsource hr hal hbr hop).1
    · have hh : r b < 9 := hlow.resolve_left hl
      have hn : r (a - 1) ≠ 9 :=
        hr.2.2.2.1.resolve_left (by omega)
      have hhigh : 10 ≤ r (a - 1) := by omega
      have hkl : kap (r (a - 1)) = 1 := if_pos hhigh
      have hkr : kap (r b) = 0 := if_neg (by omega)
      have hop : kap (r (a - 1)) + kap (r b) = 1 := by
        rw [hkl, hkr]
      exact (incoming1110_mixed_nine_run_guard
        r L a b ha hg hsource hr hal hbr hop).1
  · intro hdouble hop
    exact (incoming1110_mixed_nine_run_guard
      r L a b ha hg hsource hr hal hbr hop).2 hdouble

#print axioms incoming1110_run_guard

end Direct196Nongrowth.Research1110
