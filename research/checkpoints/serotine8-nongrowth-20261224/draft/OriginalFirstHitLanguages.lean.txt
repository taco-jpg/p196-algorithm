import P196.Direct196Nongrowth.OriginalNongrowthCanonical
import P196.Direct196Nongrowth.OriginalFirstHit110

/-!
# Exclusive original-source languages at the actual entry clock

INACTIVE SOURCE DRAFT: not compiled or kernel-replayed.

Both canonical words represent the same ordinary 196 orbit at t-2 and
t-1. The supplied later source overflows and the output at t+1 is a
palindrome. The original word therefore belongs to exactly one of its
complete 010 and 110 languages.

The earlier carry is not an assumption: its zero/one split follows from
the bounded columns of the original canonical word. The preceding-zero
alternative remains present. No first-hit minimality, whole-frontier
classification, or all-time avoidance statement is asserted.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal OverflowCarryNormalization Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- The two complete original-source grammars exhaust the supplied actual
entry situation and are mutually exclusive at the same earlier word. -/
theorem one_entry_original_grammar_cases
    (t U W : Nat) (h g : Nat → Nat)
    (ht : 2 ≤ t)
    (hh : Canonical (orbit 196 (t - 2)) h U)
    (hg : Canonical (orbit 196 (t - 1)) g W)
    (hnext : carry (columnSum g W) W = 1)
    (hpal : Palindrome (orbit 196 (t + 1))) :
    (Original010Grammar (columnSum h U) U ∧
      ¬Original110Grammar (columnSum h U) U) ∨
    (Original110Grammar (columnSum h U) U ∧
      ¬Original010Grammar (columnSum h U) U) := by
  have ha := NormalizationBridge.canonical_admissible
    (orbit 196 (t - 2)) h U hh
  have hbound : carry (columnSum h U) U ≤ 1 :=
    carry_bounded (columnSum h U) U ha.2.2.1 U (Nat.le_refl U)
  have hzero := one_entry_nongrowth_iff_original
    t U W h g ht hh hg hnext hpal
  have hone := one_entry_overflow_iff_original
    t U W h g ht hh hg hnext hpal
  by_cases hc : carry (columnSum h U) U = 0
  · left
    refine ⟨hzero.mp hc, ?_⟩
    intro hother
    have hcarryOne := hone.mpr hother
    omega
  · have hcOne : carry (columnSum h U) U = 1 := by omega
    right
    refine ⟨hone.mp hcOne, ?_⟩
    intro hother
    exact hc (hzero.mpr hother)

#print axioms one_entry_original_grammar_cases

end Direct196Nongrowth
