import P196.Direct196Overflow.ZeroGapAFirstHit

/-! Reflection plus the canonical centre strengthens the even-prefix width bound.
The actual-orbit parity-to-palindrome implication is reused unchanged from
ZeroGapAFirstHit. These are necessary width bounds, not orbit closure. -/
namespace Direct196Overflow.EvenPrefixWidth
open Lychrel196 DecimalDigits FoldedDecimal SevenColumnProjection
open NormalizationBridge
set_option Elab.async false

/-- A paired profile is even if an even prefix and its reflection cover every
noncentral position. The possible remaining centre is twice one digit. -/
theorem even_prefix_covers_profile (L k : Nat) (d : Nat → Nat)
    (hwidth : L ≤ 2 * k + 1)
    (hprefix : ∀ i, i < k → columnSum d L i % 2 = 0) :
    PaperEvenProfiles.AllEven (columnSum d L) L := by
  intro i hi
  by_cases hik : i < k
  · exact hprefix i hik
  · by_cases hjk : L - 1 - i < k
    · rw [columnSum_symmetric d L i hi]
      exact hprefix (L - 1 - i) hjk
    · have hcentre : L - 1 - i = i := by omega
      simp only [columnSum, reflected, hcentre]
      omega

/-- A positive-time nonpalindromic actual196 row with large outer pair needs
at least two positions beyond the reflected even prefix. -/
theorem actual_nonpal_even_prefix_width (t L k : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d L)
    (hnot : ¬ Palindrome (orbit 196 t))
    (hhead : 10 < columnSum d L 0)
    (hprefix : ∀ i, i < k → columnSum d L i % 2 = 0) :
    2 * k + 2 ≤ L := by
  by_cases hw : 2 * k + 2 ≤ L
  · exact hw
  · exfalso
    have heven := even_prefix_covers_profile L k d (by omega) hprefix
    exact hnot (ZeroGapAFirstHit.actual_even_high_head_palindrome
      t L d ht hcan heven hhead)

/-- The all-even surviving A second-prefix row forces width at least2m+12.
The equality is a prefix assertion, not a complete-word hypothesis. -/
theorem actual_zeroFourteen_prefix_width (t L m : Nat) (d : Nat → Nat)
    (ht : 0 < t) (hcan : Canonical (orbit 196 t) d L)
    (hnot : ¬ Palindrome (orbit 196 t))
    (hp : wordPrefix (columnSum d L) (m + 5) = ZeroGapAFull.zeroFourteen m) :
    2 * m + 12 ≤ L := by
  have hlen : (ZeroGapAFull.zeroFourteen m).length = m + 5 := by
    simp only [ZeroGapAFull.zeroFourteen, List.length_cons,
      List.length_append, List.length_replicate, List.length_nil] <;> omega
  have hlist : ∀ v ∈ ZeroGapAFull.zeroFourteen m, v % 2 = 0 := by
    intro v hv
    simp only [ZeroGapAFull.zeroFourteen, List.mem_cons, List.mem_append,
      List.mem_replicate, List.not_mem_nil, or_false] at hv
    omega
  have heven : ∀ i, i < m + 5 → columnSum d L i % 2 = 0 := by
    intro i hi
    have hiw : i < (ZeroGapAFull.zeroFourteen m).length := by omega
    have hv : (ZeroGapAFull.zeroFourteen m)[i] % 2 = 0 :=
      hlist _ (List.mem_of_getElem (rfl :
        (ZeroGapAFull.zeroFourteen m)[i] = (ZeroGapAFull.zeroFourteen m)[i]))
    have hread := ZeroGapBWhole.prefix_value (columnSum d L)
      (m + 5) (ZeroGapAFull.zeroFourteen m) hp i hi
    rw [hread]
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hiw] using hv
  have hzero : columnSum d L 0 = 14 := by
    simpa [ZeroGapAFull.zeroFourteen] using
      ZeroGapBWhole.prefix_value (columnSum d L) (m + 5)
        (ZeroGapAFull.zeroFourteen m) hp 0 (by omega)
  have hw := actual_nonpal_even_prefix_width t L (m + 5) d ht hcan hnot
    (by omega) heven
  omega

/-- In the A first-hit history the same second predecessor has widthL-1,
so its all-even surviving prefix forces final width at least2m+13. -/
theorem first_hit_zeroFourteen_predecessor_width
    (t L m : Nat) (f : Nat → Nat) (ht : 2 < t)
    (hcan : Canonical (orbit 196 (t - 2)) f (L - 1))
    (hp : wordPrefix (columnSum f (L - 1)) (m + 5) =
      ZeroGapAFull.zeroFourteen m)
    (hfirst : ∀ s, s ≤ t → ¬ Palindrome (orbit 196 s)) :
    2 * m + 13 ≤ L := by
  have hw := actual_zeroFourteen_prefix_width (t - 2) (L - 1) m f
    (by omega) hcan (hfirst (t - 2) (by omega)) hp
  omega

#print axioms even_prefix_covers_profile
#print axioms actual_nonpal_even_prefix_width
#print axioms actual_zeroFourteen_prefix_width
#print axioms first_hit_zeroFourteen_predecessor_width
end Direct196Overflow.EvenPrefixWidth
