import P196.Direct196History100.Physical

/-! The complete canonical 100 history. No intermediate source is selected
independently: widths are L,L+1,L+1,L+1 and all carries remain actual. -/
namespace Direct196History100
open Lychrel196 DecimalDigits FoldedDecimal Direct196Nongrowth
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

theorem canonical_hundred_palindrome_iff_small (n L : Nat) (d : Nat → Nat)
    (hcan : Canonical n d L)
    (hc0 : carry (columnSum d L) L = 1)
    (hc1 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0) :
    Palindrome (orbit n 3) ↔
      ∀ i, i < L + 1 → nextColumns (nextColumns (columnSum d L) L) (L + 1) i ≤ 9 := by
  let q := columnSum d L
  let r := nextColumns q L
  have hr : r = columnSum (extended q L) (L + 1) := overflow_eq_columns q L hc0
  have hcan1 : Canonical (orbit n 1) (extended q L) (L + 1) :=
    canonical_next_overflow n d L hcan hc0
  have hc1' : carry (columnSum (extended q L) (L + 1)) (L + 1) = 0 := by
    rw [← hr]
    exact hc1
  have hcan2 : Canonical (orbit n 2) (output r) (L + 1) := by
    have h := canonical_next_no_overflow (orbit n 1) (extended q L) (L + 1) hcan1 hc1'
    rw [← hr] at h
    exact h
  have hsecond : nextColumns r (L + 1) = columnSum (output r) (L + 1) := by
    funext i
    simp only [nextColumns, show carry r (L + 1) = 0 from hc1, if_true]
  have hc2' : carry (columnSum (output r) (L + 1)) (L + 1) = 0 := by
    rw [← hsecond]
    exact hc2
  have hiff := step_palindrome_iff_no_overflow (output r) (L + 1)
    hcan2.1 hcan2.2.1 hcan2.2.2.1 hc2'
  rw [hcan2.2.2.2, ← hsecond] at hiff
  exact hiff

theorem canonical_hundred_restrictions (n L : Nat) (d : Nat → Nat)
    (hcan : Canonical n d L)
    (hc0 : carry (columnSum d L) L = 1)
    (hc1 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit n 3)) :
    (10 ≤ columnSum d L 0 ∧ columnSum d L 0 ≤ 13) ∧
      ∀ i, 0 < i → i < L → AllowedPair (columnSum d L (i - 1)) (columnSum d L i) := by
  let q := columnSum d L
  have hsmall := (canonical_hundred_palindrome_iff_small n L d hcan hc0 hc1 hc2).mp hpal
  exact ⟨hundred_outer q L hcan.1 (columnSum_bounded d L hcan.2.1)
    (columnSum_symmetric d L) hc0 hc1 hsmall,
    hundred_adjacent q L (columnSum_bounded d L hcan.2.1)
      (columnSum_symmetric d L) hc0 hc1 hsmall⟩

theorem actual196_hundred_restrictions (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 1)
    (hc1 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0)
    (hpal : Palindrome (orbit 196 (t + 3))) :
    (10 ≤ columnSum d L 0 ∧ columnSum d L 0 ≤ 13) ∧
      ∀ i, 0 < i → i < L → AllowedPair (columnSum d L (i - 1)) (columnSum d L i) := by
  apply canonical_hundred_restrictions (orbit 196 t) L d hcan hc0 hc1 hc2
  simpa only [← LychrelCertificates.orbit_add] using hpal

#print axioms canonical_hundred_palindrome_iff_small
#print axioms canonical_hundred_restrictions
#print axioms actual196_hundred_restrictions
end Direct196History100
