import P196.Direct196Nongrowth.OriginalSourceGrammar
import P196.Direct196Nongrowth.SourceNineContacts

/-!
# Mixed original nine-runs before a terminal 1110 grammar

INACTIVE SOURCE DRAFT: compilation and kernel replay are pending.

The complete original source actually overflows. Its literal successor,
at the physical width L+1, satisfies the accepted original110 grammar.
Every internal maximal original nine-run with opposite flank classes
has length at most two; a double run has original flank sum at most eighteen.

The accepted exact descendant is used directly. No carry ports, alternate
intermediate word, recurrence, finite census, or first-hit premise is added.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The mixed-flank part of the complete incoming1110 run guard.
Both conclusions refer to the same maximal interval of the original word.
The descendant interval and its two actual boundary values are retained. -/
theorem incoming1110_mixed_nine_run_guard
    (r : Nat → Nat) (L a b : Nat)
    (ha : Admissible L r) (hg : carry r L = 1)
    (hfuture : Original110Grammar (nextColumns r L) (L + 1))
    (hr : MaximalRun r L 9 a b) (hal : 0 < a) (hbr : b < L)
    (hop : kap (r (a - 1)) + kap (r b) = 1) :
    b ≤ a + 2 ∧
      (b = a + 2 → r (a - 1) + r b ≤ 18) := by
  have hab := hr.1
  by_cases hsize : a + 1 < b
  · have hwidth : nextWidth r L = L + 1 := by
      simp only [nextWidth, hg, Nat.one_ne_zero, if_false]
    have hnext := NormalizationBridge.admissible_next r L ha
    rw [hwidth] at hnext
    obtain ⟨hnextCarry, hnextGrammar⟩ :=
      (overflow_successor_local_iff_original (nextColumns r L) (L + 1)
        hnext).mpr hfuture
    obtain ⟨hdesc, hleft, hright, hclasses, _⟩ :=
      nine_opposite_overflow r L a b ha hr hal hbr hsize hop hg
    rw [hwidth] at hdesc
    have hdescClasses :
        kap (nextColumns r L (a + 1 - 1)) +
          kap (nextColumns r L b) = 1 := by
      simpa only [Nat.add_sub_cancel] using hclasses
    have hsingle :=
      overflow_before_small_grammar_opposite_nine_singleton
        (nextColumns r L) (L + 1) (a + 1) b
        hnext hnextCarry hnextGrammar hdesc (by omega) (by omega)
        hdescClasses
    have hsum :=
      overflow_before_small_grammar_opposite_nine_sum
        (nextColumns r L) (L + 1) (a + 1) b
        hnext hnextCarry hnextGrammar hdesc (by omega) (by omega)
        hdescClasses
    rw [show a + 1 - 1 = a by omega, hleft, hright] at hsum
    have hleftNonNine : r (a - 1) ≠ 9 :=
      hr.2.2.2.1.resolve_left (by omega)
    have hrightNonNine : r b ≠ 9 :=
      hr.2.2.2.2.resolve_left (by omega)
    have hleftFlip :=
      (flankFlip_properties (r (a - 1))
        (ha.2.2.1 (a - 1) (by omega)) hleftNonNine).2.2.2
    have hrightFlip :=
      (flankFlip_properties (r b) (ha.2.2.1 b hbr)
        hrightNonNine).2.2.2
    have hsumOriginal : r (a - 1) + r b ≤ 18 := by
      omega
    exact ⟨by omega, fun _ => hsumOriginal⟩
  · refine ⟨by omega, ?_⟩
    intro hdouble
    omega

#print axioms incoming1110_mixed_nine_run_guard

end Direct196Nongrowth
