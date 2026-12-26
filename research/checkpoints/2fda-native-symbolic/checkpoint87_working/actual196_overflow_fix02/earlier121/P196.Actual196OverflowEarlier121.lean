import P196.Actual196OverflowImage

/-!
# An earlier factor of 121 in the overflowing-palindrome branch

The existing foundation theorem puts a factor of 121 on the palindrome
produced by an even-width overflow. Here the complete physical carry
symmetry of a genuine preceding image puts that factor on the image
itself, one ordinary step earlier.

The proof retains the complete finite word. Its positional identity uses
the actual inner carries and the actual 0/11 mask; neither quantity is a
freely chosen witness. The final statement retains the same actual196
indices k, k+1 and k+2.

This does not assert that the actual196 orbit avoids multiples of 121,
does not eliminate odd widths, and does not produce a returning cap.
The imported whole-word image theorem is a separate pending source.

SOURCE ONLY: independent review and strict verification pending.
-/

namespace OverflowPalindromeImage

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

/-- Positional value of the genuine carries after the first two positions. -/
def innerCarryValue (q : Nat → Nat) (L : Nat) : Nat :=
  value (fun i => carry q (i + 2)) (L - 2)

/-- Positional value of the complete actual 0/11 mask. -/
def maskValue (q : Nat → Nat) (L : Nat) : Nat :=
  value (fun i => nextColumns q L i / 11) L

private theorem first_carry_zero (q : Nat → Nat) (hq : q 0 = 5) :
    carry q 1 = 0 := by
  change (q 0 + carry q 0) / 10 = 0
  rw [hq, show carry q 0 = 0 by rfl]

private theorem width_at_least_two (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hz : ZeroEleven (nextWidth q L) (nextColumns q L)) :
    2 ≤ L := by
  have hq := ((zeroEleven_preimage_iff q L ha).mp hz).2.1
  by_cases h : 2 ≤ L
  · exact h
  · have hL : L = 1 := by
      have hpos := ha.1
      omega
    have hmid : 0 = L - 1 - 0 := by omega
    have hcentre := (centre_restriction q L ha hz 0 ha.1 hmid).1
    omega

private theorem whole_mask_scale (q : Nat → Nat) (L : Nat)
    (hc : carry q L = 0)
    (hz : ZeroEleven (nextWidth q L) (nextColumns q L)) :
    value (nextColumns q L) L = 11 * maskValue q L := by
  have hw : nextWidth q L = L := by
    simp only [nextWidth, hc, if_true]
  unfold maskValue
  rw [← AstraModular.value_scale]
  apply value_congr
  intro i hi
  have h := hz.2 i (by simpa only [hw] using hi)
  omega

/-- The two end carries are not dropped: both vanish, and the actual
carry symmetry identifies the reversed remaining carry value. -/
private theorem carry_values (q : Nat → Nat) (M : Nat)
    (hc : carry q (M + 2) = 0) (hfirst : carry q 1 = 0)
    (hr : ImageRows q (M + 2)) :
    value (carry q) (M + 2) =
        100 * value (fun i => carry q (i + 2)) M ∧
    value (fun i => carry q (i + 1)) (M + 2) =
        10 * value (fun i => carry q (i + 2)) M ∧
    value (fun i => carry q (M + 2 - 1 - i)) (M + 2) =
        value (fun i => carry q (i + 2)) M := by
  have hzero : carry q 0 = 0 := rfl
  have hshift : value (fun i => carry q (i + 1)) (M + 1) =
      carry q 1 + 10 * value (fun i => carry q (i + 2)) M :=
    value_shift (fun i => carry q (i + 1)) M
  have hfull := value_shift (carry q) (M + 1)
  have hC : value (carry q) (M + 2) =
      100 * value (fun i => carry q (i + 2)) M := by
    rw [hshift, hzero, hfirst] at hfull
    simpa only [Nat.zero_add, ← Nat.mul_assoc] using hfull
  have hD : value (fun i => carry q (i + 1)) (M + 2) =
      10 * value (fun i => carry q (i + 2)) M := by
    change value (fun i => carry q (i + 1)) (M + 1) +
        carry q (M + 2) * 10 ^ (M + 1) = _
    simp only [hc, hshift, hfirst, Nat.zero_mul, Nat.add_zero, Nat.zero_add]
  have hRlow :
      value (fun i => carry q (M + 2 - 1 - i)) M =
        value (fun i => carry q (i + 2)) M := by
    apply value_congr
    intro i hi
    have hs := (hr (i + 1) (by omega)).1
    have hindex : M + 2 - (i + 1) = M + 2 - 1 - i := by omega
    change carry q (i + 2) = carry q (M + 2 - (i + 1)) at hs
    rw [hindex] at hs
    exact hs.symm
  have hRlast : carry q (M + 2 - 1 - M) = 0 := by
    have hindex : M + 2 - 1 - M = 1 := by omega
    rw [hindex, hfirst]
  have hRtop : carry q (M + 2 - 1 - (M + 1)) = 0 := by
    have hindex : M + 2 - 1 - (M + 1) = 0 := by omega
    rw [hindex, hzero]
  have hR :
      value (fun i => carry q (M + 2 - 1 - i)) (M + 2) =
        value (fun i => carry q (i + 2)) M := by
    change
      (value (fun i => carry q (M + 2 - 1 - i)) M +
        carry q (M + 2 - 1 - M) * 10 ^ M) +
        carry q (M + 2 - 1 - (M + 1)) * 10 ^ (M + 1) = _
    simp only [hRlow, hRlast, hRtop, Nat.zero_mul, Nat.add_zero]
  exact ⟨hC, hD, hR⟩

/-- A whole-word numeric identity, with both values computed from the
same actual carries and next coefficient word. It holds at odd widths too. -/
theorem zeroEleven_value_identity (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hz : ZeroEleven (nextWidth q L) (nextColumns q L)) :
    2 * value q L = 11 * maskValue q L + 99 * innerCarryValue q L := by
  have hL := width_at_least_two q L ha hz
  obtain ⟨M, hM⟩ : ∃ M, L = M + 2 := ⟨L - 2, by omega⟩
  subst L
  obtain ⟨hc, hq, hr⟩ := (zeroEleven_preimage_iff q (M + 2) ha).mp hz
  have hfirst := first_carry_zero q hq
  obtain ⟨hC, hD, hR⟩ := carry_values q M hc hfirst hr
  have hpoint :
      value (fun i => nextColumns q (M + 2) i +
        20 * carry q (i + 1)) (M + 2) =
      value (fun i => 2 * q i + carry q i +
        carry q (M + 2 - 1 - i)) (M + 2) := by
    apply value_congr
    intro i hi
    have hrow := next_column_no_overflow q (M + 2) i hi ha.2.2.2.1 hc
    have hsame := (hr i hi).1
    omega
  have hsum :
      value (nextColumns q (M + 2)) (M + 2) +
        20 * value (fun i => carry q (i + 1)) (M + 2) =
      2 * value q (M + 2) + value (carry q) (M + 2) +
        value (fun i => carry q (M + 2 - 1 - i)) (M + 2) := by
    simpa only [value_add, AstraModular.value_scale] using hpoint
  have hscale := whole_mask_scale q (M + 2) hc hz
  rw [hC, hD, hR, hscale] at hsum
  have hinner : innerCarryValue q (M + 2) =
      value (fun i => carry q (i + 2)) M := by
    simp only [innerCarryValue, Nat.add_sub_cancel]
  rw [hinner]
  omega

private theorem even_mask_dvd11 (q : Nat → Nat) (L : Nat)
    (hc : carry q L = 0) (he : L % 2 = 0) :
    11 ∣ maskValue q L := by
  change 11 ∣ value (fun i => nextColumns q L i / 11) L
  apply AstraModular.even_symmetric_value_dvd11
  · exact he
  · intro i hi
    have hs := columnSum_symmetric (output q) L i hi
    have hn : nextColumns q L i = nextColumns q L (L - 1 - i) := by
      simpa only [nextColumns, hc, if_true] using hs
    exact congrArg (fun a => a / 11) hn

private theorem even_inner_carry_dvd11 (q : Nat → Nat) (L : Nat)
    (he : L % 2 = 0) (hr : ImageRows q L) :
    11 ∣ innerCarryValue q L := by
  change 11 ∣ value (fun i => carry q (i + 2)) (L - 2)
  apply AstraModular.even_symmetric_value_dvd11
  · omega
  · intro i hi
    change carry q (i + 2) = carry q (L - 2 - 1 - i + 2)
    have hs := (hr (i + 1) (by omega)).1
    have hindex : L - (i + 1) = L - 2 - 1 - i + 2 := by omega
    change carry q (i + 2) = carry q (L - (i + 1)) at hs
    rw [hindex] at hs
    exact hs

/-- Unlike the existing foundation endpoint, the factor of 121 is on
the genuine image immediately before the palindrome, not only on its successor. -/
theorem zeroEleven_even_image_dvd121 (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hz : ZeroEleven (nextWidth q L) (nextColumns q L))
    (he : L % 2 = 0) :
    121 ∣ value q L := by
  obtain ⟨hc, _hq, hr⟩ := (zeroEleven_preimage_iff q L ha).mp hz
  have hbalance := zeroEleven_value_identity q L ha hz
  obtain ⟨s, hs⟩ := even_mask_dvd11 q L hc he
  obtain ⟨e, heval⟩ := even_inner_carry_dvd11 q L he hr
  rw [hs, heval] at hbalance
  have hdouble : 2 * value q L = 121 * (s + 9 * e) := by omega
  have heven : (s + 9 * e) % 2 = 0 := by omega
  refine ⟨(s + 9 * e) / 2, ?_⟩
  omega

/-- A hypothetical overflowing palindrome at actual time k+2 and even
preceding width forces two consecutive actual values divisible by 121.
The earlier value is obtained from the new carry identity; the later one
reuses the existing foundation theorem. -/
theorem actual196_two_step_overflow_divisibility (k L : Nat) (d : Nat → Nat)
    (hcan : Canonical (Lychrel196.orbit 196 k) d L)
    (hpal : Lychrel196.Palindrome (Lychrel196.orbit 196 (k + 2)))
    (hover : carry (nextColumns (columnSum d L) L)
      (nextWidth (columnSum d L) L) = 1)
    (he : L % 2 = 0) :
    121 ∣ Lychrel196.orbit 196 (k + 1) ∧
      121 ∣ Lychrel196.orbit 196 (k + 2) := by
  let q := columnSum d L
  have hinfo := actual196_overflow_palindrome_source k L d hcan hpal hover
  have hc : carry q L = 0 := hinfo.2.1
  have hnext : Canonical (Lychrel196.orbit 196 (k + 1)) (output q) L :=
    hinfo.2.2.2.1
  have ha : Admissible L q :=
    NormalizationBridge.canonical_admissible (Lychrel196.orbit 196 k) d L hcan
  have hw : nextWidth q L = L := by
    simp only [nextWidth, hc, if_true]
  have hz : ZeroEleven (nextWidth q L) (nextColumns q L) := by
    simpa only [hw] using hinfo.1
  have hvalue : Lychrel196.orbit 196 (k + 1) = value q L :=
    step_eq_word_value (Lychrel196.orbit 196 k) d q L hcan (fun _ _ => rfl)
  constructor
  · rw [hvalue]
    exact zeroEleven_even_image_dvd121 q L ha hz he
  · have hcarry : carry (columnSum (output q) L) L = 1 := by
      have hoverQ : carry (nextColumns q L) (nextWidth q L) = 1 := hover
      have hcolumns : nextColumns q L = columnSum (output q) L := by
        funext i
        simp only [nextColumns, hc, if_true]
      simpa only [hw, hcolumns] using hoverQ
    exact AstraModular.even_width_palindromic_overflow_dvd121
      (Lychrel196.orbit 196 (k + 1)) (output q) L hnext he hcarry hpal

#print axioms zeroEleven_value_identity
#print axioms zeroEleven_even_image_dvd121
#print axioms actual196_two_step_overflow_divisibility

end OverflowPalindromeImage
