import P196.Direct196Overflow.AZeroMinimumWidthResidue
import P196.Direct196Overflow.AZeroMinimumWidthPalindromicCore

/-!
# The full17 palindrome-aware NonfullA0 consumer

The complete old16-field result on SAME e/d is retained and2*m+12≤L is appended.
No new caller assumption or row selection is introduced.
-/
namespace Direct196Overflow.AZeroMinimumWidthPalindromic

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection DecimalMass

set_option autoImplicit false
set_option Elab.async false

/-- Retain every old result field on the supplied SAME e/d history. -/
theorem supplied_first_hit_A0_palindromic_strict_width
    (t L m : Nat) (d e : Nat → Nat)
    (ht : 110 ≤ t) (hm : 4 ≤ m) (hfit : m + 5 ≤ L)
    (hcan : Canonical (orbit 196 t) d L)
    (hc : DecimalDigits.carry (columnSum d L) L = 1)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s))
    (hpal : Palindrome (orbit 196 (t + 1)))
    (hp : wordPrefix (columnSum d L) (m + 5) = (11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0])))
    (he : Canonical (orbit 196 (t - 1)) e L)
    (hce : DecimalDigits.carry (columnSum e L) L = 0)
    (hsource : wordPrefix (columnSum e L) (m + 5) = (5 :: 10 :: 5 :: (List.replicate m 0 ++ [5, 10])))
    (hwide : 2 * m + 9 ≤ L) :
    110 ≤ t ∧ 4 ≤ m ∧ m + 5 ≤ L ∧
      Canonical (orbit 196 t) d L ∧
      DecimalDigits.carry (columnSum d L) L = 1 ∧
      (∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) ∧
      Palindrome (orbit 196 (t + 1)) ∧
      wordPrefix (columnSum d L) (m + 5) = (11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0])) ∧
      Canonical (orbit 196 (t - 1)) e L ∧
      DecimalDigits.carry (columnSum e L) L = 0 ∧
      wordPrefix (columnSum e L) (m + 5) = (5 :: 10 :: 5 :: (List.replicate m 0 ++ [5, 10])) ∧
      2 * m + 9 ≤ L ∧
      2 * m + 11 ≤ L ∧
      nextWidth (columnSum e L) L = L ∧
      (∀ i, i < L → DecimalDigits.output (columnSum e L) i = d i) ∧
      (∀ i, i < L → nextColumns (columnSum e L) L i = columnSum d L i) ∧
      2 * m + 12 ≤ L := by
  have hOld := AZeroMinimumWidthResidue.supplied_first_hit_A0_strict_width
    t L m d e ht hm hfit hcan hc hfirst hpal hp he hce hsource hwide
  have hpRange : (List.range (m + 5)).map (columnSum d L) =
      (11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0])) := by
    simpa only [wordPrefix_eq_range_map] using hp
  have hstrong := AZeroMinimumWidthPalindromicCore.actual_A0_palindromic_strict_width
    t L m d hcan hpRange hc hpal hwide
  obtain ⟨ht',hm',hfit',hcan',hc',hfirst',hpal',hp',he',hce',hsource',hwide',
    hprior',hwidth',hdigits',hcolumns'⟩ := hOld
  exact ⟨ht',hm',hfit',hcan',hc',hfirst',hpal',hp',he',hce',hsource',hwide',
    hprior',hwidth',hdigits',hcolumns',hstrong⟩

#print axioms supplied_first_hit_A0_palindromic_strict_width

end Direct196Overflow.AZeroMinimumWidthPalindromic
