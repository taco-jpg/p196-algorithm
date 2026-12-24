import P196.Direct196History100.Actual

/-!
An exact source-word criterion for the original carry history 100.
Every coefficient and both later inlet carries belong to the same actual
overflow successor. The projected AllowedPair relation is not used as a
sufficient condition. Both exterior positions and the actual midpoint are
included in the quantified original-width guard.
-/
namespace Direct196History100

open Lychrel196 DecimalDigits FoldedDecimal Direct196Nongrowth

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- The first successor coefficient, expressed at the original source.
The two exterior positions use the appended leading carry one; every
interior position uses its two adjacent original coefficients and carries. -/
def sourceCoefficient (q : Nat → Nat) (L i : Nat) : Nat :=
  if i = 0 ∨ i = L then q 0 % 10 + 1
  else mix (q (i - 1)) (q i) (carry q (i - 1)) (carry q (L - 1 - i))

/-- The complete source guard keeps the SAME actual first successor
in both later carry positions. No per-position carry choices are made. -/
def SourceGuard (q : Nat → Nat) (L : Nat) : Prop :=
  ∀ i, i < L + 1 → LowGuard (sourceCoefficient q L i)
    (carry (nextColumns q L) i) (carry (nextColumns q L) (L - i))

/-- Exact equality includes both exteriors, every interior position, and
the midpoint for either parity of the original physical width. -/
theorem sourceCoefficient_eq_next (q : Nat → Nat) (L i : Nat)
    (hL : 0 < L) (hi : i < L + 1)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc : carry q L = 1) :
    sourceCoefficient q L i = nextColumns q L i := by
  have houter : nextColumns q L 0 = q 0 % 10 + 1 := by
    have h := next_column_overflow_outer q L hL hc
    have hfirst : carry q 1 = q 0 / 10 := by simp [carry]
    rw [hfirst] at h
    have hd := Nat.mod_add_div (q 0) 10
    omega
  by_cases hi0 : i = 0
  · subst i
    simpa only [sourceCoefficient, true_or, if_true] using houter.symm
  by_cases hiL : i = L
  · subst i
    have hsym := overflow_symm q L hc 0 (by omega)
    have hlast : nextColumns q L L = nextColumns q L 0 := by
      simpa only [Nat.add_sub_cancel, Nat.sub_zero] using hsym.symm
    simp only [sourceCoefficient, or_true, if_true]
    exact houter.symm.trans hlast.symm
  · have hin : i < L := by omega
    have hip : 0 < i := by omega
    simp only [sourceCoefficient, hi0, hiL, or_self, if_false]
    exact (overflow_interior_eq_mix q L i hip hin hs hc).symm

/-- The next actual nongrowth word is low at every coefficient exactly
when the source guard holds. Both later inlets are calculated from the
same complete overflow output; the equivalence has no independent ports. -/
theorem hundred_small_iff_sourceGuard (q : Nat → Nat) (L : Nat)
    (hL : 0 < L)
    (hs : ∀ j, j < L → q j = q (L - 1 - j))
    (hc0 : carry q L = 1)
    (hc1 : carry (nextColumns q L) (L + 1) = 0) :
    (∀ i, i < L + 1 → nextColumns (nextColumns q L) (L + 1) i ≤ 9) ↔
      SourceGuard q L := by
  let r := nextColumns q L
  have hb := overflow_bound q L hc0
  have hsym := overflow_symm q L hc0
  have hlocal (i : Nat) (hi : i < L + 1) :
      nextColumns r (L + 1) i ≤ 9 ↔
        LowGuard (sourceCoefficient q L i) (carry r i) (carry r (L - i)) := by
    rw [sourceCoefficient_eq_next q L i hL hi hs hc0]
    rw [next_column_eq_image r (L + 1) i hi hsym hc1]
    have hleft : carry r i ≤ 1 :=
      carry_bounded r (L + 1) hb i (by omega)
    have hright : carry r (L - i) ≤ 1 :=
      carry_bounded r (L + 1) hb (L - i) (by omega)
    simpa only [Nat.add_sub_cancel] using
      image_small_iff (r i) (carry r i) (carry r (L - i)) (hb i hi) hleft hright
  constructor
  · intro h i hi
    exact (hlocal i hi).mp (h i hi)
  · intro h i hi
    exact (hlocal i hi).mpr (h i hi)

/-- Exact original-integer equivalence under its actual 100 carry clock.
Every coefficient, including the center, is part of SourceGuard. -/
theorem canonical_hundred_palindrome_iff_sourceGuard (n L : Nat) (d : Nat → Nat)
    (hcan : Canonical n d L)
    (hc0 : carry (columnSum d L) L = 1)
    (hc1 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0) :
    Palindrome (orbit n 3) ↔ SourceGuard (columnSum d L) L := by
  exact (canonical_hundred_palindrome_iff_small n L d hcan hc0 hc1 hc2).trans
    (hundred_small_iff_sourceGuard (columnSum d L) L hcan.1
      (columnSum_symmetric d L) hc0 hc1)

/-- The same equivalence at an arbitrary actual196 starting time. -/
theorem actual196_hundred_palindrome_iff_sourceGuard (t L : Nat) (d : Nat → Nat)
    (hcan : Canonical (orbit 196 t) d L)
    (hc0 : carry (columnSum d L) L = 1)
    (hc1 : carry (nextColumns (columnSum d L) L) (L + 1) = 0)
    (hc2 : carry (nextColumns (nextColumns (columnSum d L) L) (L + 1)) (L + 1) = 0) :
    Palindrome (orbit 196 (t + 3)) ↔ SourceGuard (columnSum d L) L := by
  simpa only [← LychrelCertificates.orbit_add] using
    canonical_hundred_palindrome_iff_sourceGuard (orbit 196 t) L d hcan hc0 hc1 hc2

#print axioms sourceCoefficient_eq_next
#print axioms hundred_small_iff_sourceGuard
#print axioms canonical_hundred_palindrome_iff_sourceGuard
#print axioms actual196_hundred_palindrome_iff_sourceGuard

end Direct196History100
