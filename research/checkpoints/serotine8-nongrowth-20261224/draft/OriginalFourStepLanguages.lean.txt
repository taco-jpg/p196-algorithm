import P196.Direct196Nongrowth.Original0110Canonical
import P196.Direct196Nongrowth.Original1110Canonical

/-!
# Exclusive original-source languages for the actual four-step growth tail

Source draft; native verification is pending. The first carry is not a
hypothesis. Both later carries belong to the actual successor widths of
the supplied original canonical row. The final palindrome is at t+4.
-/

namespace Direct196Nongrowth

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

/-- With the two later overflows and the fourth palindrome retained, the
actual original row belongs to exactly one of the complete0110/1110
languages. This is a classification, not an all-time exclusion. -/
theorem actual196_four_step_growth_tail_source_languages
    (t : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i)
    (hsecond : carry (nextColumns r L) (nextWidth r L) = 1)
    (hthird : carry (nextColumns (nextColumns r L) (nextWidth r L))
      (nextWidth r L + 1) = 1)
    (hpal : Palindrome (orbit 196 (t + 4))) :
    (Original0110Grammar r L ∧ ¬ Original1110Grammar r L) ∨
      (Original1110Grammar r L ∧ ¬ Original0110Grammar r L) := by
  have ha := NormalizationBridge.admissible_congr L (columnSum d L) r
    (NormalizationBridge.canonical_admissible (orbit 196 t) d L hcan) hrep
  have hc := carry_bounded r L ha.2.2.1 L (Nat.le_refl L)
  by_cases hzero : carry r L = 0
  · have hw : nextWidth r L = L := by
      simp only [nextWidth, hzero, if_true]
    have hsecond' : carry (nextColumns r L) L = 1 := by
      simpa only [hw] using hsecond
    have hthird' : carry (nextColumns (nextColumns r L) L) (L + 1) = 1 := by
      simpa only [hw] using hthird
    have hgrammar :=
      (actual196_nongrowth_two_overflows_fourth_palindrome_iff_original
        t d r L hcan hrep).mp ⟨hzero, hsecond', hthird', hpal⟩
    refine Or.inl ⟨hgrammar, ?_⟩
    intro hother
    have hone := ((overflow_then_original110_iff_original1110 r L ha).mpr hother).1
    omega
  · have hone : carry r L = 1 := by omega
    have hw : nextWidth r L = L + 1 := by
      simp only [nextWidth, hone, Nat.one_ne_zero, if_false]
    have hsecond' : carry (nextColumns r L) (L + 1) = 1 := by
      simpa only [hw] using hsecond
    have hthird' : carry (nextColumns (nextColumns r L) (L + 1))
        ((L + 1) + 1) = 1 := by
      simpa only [hw] using hthird
    have hgrammar :=
      (actual196_three_overflows_fourth_palindrome_iff_original
        t d r L hcan hrep).mp ⟨hone, hsecond', hthird', hpal⟩
    refine Or.inr ⟨hgrammar, ?_⟩
    intro hother
    have hfirstZero := ((nongrowth_then_original110_iff_original0110 r L ha).mpr hother).1
    omega

#print axioms actual196_four_step_growth_tail_source_languages

end Direct196Nongrowth
