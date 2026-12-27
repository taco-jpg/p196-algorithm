import P196.Direct196Overflow.AZeroMinimumWidthResidueCore
import P196.Agent104P620Witness.ActualPrefix

/-!
# The full supplied NonfullA0 first-hit consumer

This module preserves all original premises and the SAME e/d witnesses.
The target and source are the exact unfolded ZeroGapA literals. The only
new arithmetic restriction is2*m+11≤L. No predecessor is selected.
-/
namespace Direct196Overflow.AZeroMinimumWidthResidue

open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open Direct196Overflow DecimalMass

set_option autoImplicit false
set_option Elab.async false

/-- Return the full supplied first-hit frame, with a stronger width bound
and complete joins on its existing e/d witnesses. The digit join uses
ordinary output because the supplied e carry is0. -/
theorem supplied_first_hit_A0_strict_width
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
      (∀ i, i < L → nextColumns (columnSum e L) L i = columnSum d L i) := by
  have hpRange : (List.range (m + 5)).map (columnSum d L) =
      (11 :: 0 :: 11 :: (List.replicate m 0 ++ [11, 0])) := by
    simpa only [wordPrefix_eq_range_map] using hp
  have hstrong :=
    AZeroMinimumWidthResidueCore.actual_A0_strict_width t L m d hcan hpRange hwide
  have hnext := canonical_next_no_overflow (orbit 196 (t - 1)) e L he hce
  change Canonical (orbit 196 ((t - 1) + 1))
    (DecimalDigits.output (columnSum e L)) L at hnext
  have hclock : (t - 1) + 1 = t := by omega
  rw [hclock] at hnext
  have hdigits : ∀ i, i < L → DecimalDigits.output (columnSum e L) i = d i :=
    value_injective (DecimalDigits.output (columnSum e L)) d L
      hnext.2.1 hcan.2.1 (hnext.2.2.2.trans hcan.2.2.2.symm)
  have hwidth : nextWidth (columnSum e L) L = L := by
    simp only [nextWidth, hce, ite_true]
  have hcolumns : ∀ i, i < L →
      nextColumns (columnSum e L) L i = columnSum d L i := by
    intro i hi
    simp only [nextColumns, hce, ite_true, columnSum, reflected]
    rw [hdigits i hi, hdigits (L - 1 - i) (by omega)]
  exact ⟨ht,hm,hfit,hcan,hc,hfirst,hpal,hp,he,hce,hsource,hwide,
    hstrong,hwidth,hdigits,hcolumns⟩

#print axioms supplied_first_hit_A0_strict_width

end Direct196Overflow.AZeroMinimumWidthResidue
