import P196.Direct196Nongrowth.OriginalOverflowNineRuns
import P196.Direct196Nongrowth.Original1110Grammar
import P196.Direct196Nongrowth.Original1110Canonical
import P196.Direct196Nongrowth.OriginalFourStepLanguages

/-!
Expanded imported intended-type audit for the four-module complete1110
source-language cohort. Exactly six public endpoints are applied below.
Source draft only: native compilation, replay, and axiom checks are pending.
This audit does not include the separate incoming1110 necessary-guard cohort.
-/

open DecimalDigits FoldedDecimal RunAncestry PaperCompanionRuns PaperBandBudgets
  Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2000000

example (r : Nat → Nat) (L i v : Nat)
    (ha : Admissible L r) (hg : carry r L = 1) (hi : i ≤ L) :
    (i ≤ L ∧
      (((i = 0 ∨ i = L) ∧ v = r 0 % 10 + 1) ∨
        (0 < i ∧ i < L ∧
          ∃ lo back, Direct196Nongrowth.OriginalResetCut r i lo ∧
            Direct196Nongrowth.OriginalResetCut r (L - i) back ∧
            v = (r i + lo) % 10 + (r (i - 1) + back) % 10))) ↔
      nextColumns r L i = v :=
  Direct196Nongrowth.original_overflow_emission_iff r L i v ha hg hi

#print axioms Direct196Nongrowth.original_overflow_emission_iff

example (r : Nat → Nat) (L a b : Nat)
    (ha : Admissible L r) (hg : carry r L = 1) :
    (a < b ∧ b ≤ L + 1 ∧
      (∀ i, a ≤ i → i < b →
        Direct196Nongrowth.OriginalOverflowEmission r L i 9) ∧
      (a = 0 ∨ ∃ v,
        Direct196Nongrowth.OriginalOverflowEmission r L (a - 1) v ∧ v ≠ 9) ∧
      (b = L + 1 ∨ ∃ v,
        Direct196Nongrowth.OriginalOverflowEmission r L b v ∧ v ≠ 9)) ↔
      (a < b ∧ b ≤ L + 1 ∧
        (∀ i, a ≤ i → i < b → nextColumns r L i = 9) ∧
        (a = 0 ∨ nextColumns r L (a - 1) ≠ 9) ∧
        (b = L + 1 ∨ nextColumns r L b ≠ 9)) :=
  Direct196Nongrowth.original_overflow_nine_run_iff r L a b ha hg

#print axioms Direct196Nongrowth.original_overflow_nine_run_iff

example (r : Nat → Nat) (L : Nat) (ha : Admissible L r) :
    (carry r L = 1 ∧
      Direct196Nongrowth.Original110Grammar (nextColumns r L) (L + 1)) ↔
      (2 ≤ L + 1 ∧ Direct196Nongrowth.OriginalResetCut r L 1 ∧
        Direct196Nongrowth.OriginalOverflowEmission r L 0 9 ∧
        (∃ h, 10 ≤ h ∧
          Direct196Nongrowth.OriginalOverflowEmission r L 1 h) ∧
        (∀ i a b, 0 < i → i ≤ L + 1 →
          Direct196Nongrowth.Original1110Emission r L (i - 1) a →
          Direct196Nongrowth.Original1110Emission r L i b →
          a ≠ 9 → b ≠ 9 → base a + base b ≤ 9) ∧
        (∀ i a b, 0 < i → i + 1 ≤ L + 1 →
          Direct196Nongrowth.Original1110Emission r L (i - 1) a →
          Direct196Nongrowth.Original1110Emission r L i 9 →
          Direct196Nongrowth.Original1110Emission r L (i + 1) b →
          (a = 0 ∧ b = 0) ∨ (9 ≤ a ∧ 9 ≤ b))) :=
  Direct196Nongrowth.overflow_then_original110_iff_original1110 r L ha

#print axioms Direct196Nongrowth.overflow_then_original110_iff_original1110

example (n : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : Canonical n d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i) :
    (carry r L = 1 ∧
      carry (nextColumns r L) (L + 1) = 1 ∧
      carry (nextColumns (nextColumns r L) (L + 1)) ((L + 1) + 1) = 1 ∧
      Palindrome (orbit n 4)) ↔
      Direct196Nongrowth.Original1110Grammar r L :=
  Direct196Nongrowth.canonical_three_overflows_fourth_palindrome_iff_original
    n d r L hcan hrep

#print axioms Direct196Nongrowth.canonical_three_overflows_fourth_palindrome_iff_original

example (t : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i) :
    (carry r L = 1 ∧
      carry (nextColumns r L) (L + 1) = 1 ∧
      carry (nextColumns (nextColumns r L) (L + 1)) ((L + 1) + 1) = 1 ∧
      Palindrome (orbit 196 (t + 4))) ↔
      Direct196Nongrowth.Original1110Grammar r L :=
  Direct196Nongrowth.actual196_three_overflows_fourth_palindrome_iff_original
    t d r L hcan hrep

#print axioms Direct196Nongrowth.actual196_three_overflows_fourth_palindrome_iff_original

example (t : Nat) (d r : Nat → Nat) (L : Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hrep : ∀ i, i < L → columnSum d L i = r i)
    (hsecond : carry (nextColumns r L) (nextWidth r L) = 1)
    (hthird : carry (nextColumns (nextColumns r L) (nextWidth r L))
      (nextWidth r L + 1) = 1)
    (hpal : Palindrome (orbit 196 (t + 4))) :
    (Direct196Nongrowth.Original0110Grammar r L ∧
      ¬ Direct196Nongrowth.Original1110Grammar r L) ∨
      (Direct196Nongrowth.Original1110Grammar r L ∧
        ¬ Direct196Nongrowth.Original0110Grammar r L) :=
  Direct196Nongrowth.actual196_four_step_growth_tail_source_languages
    t d r L hcan hrep hsecond hthird hpal

#print axioms Direct196Nongrowth.actual196_four_step_growth_tail_source_languages

