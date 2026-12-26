import P196.Foundations.LychrelDigitSums

/-!
# Whole-word recovery at an overflowing palindrome predecessor

This source concerns genuine reverse-and-add images whose complete mirrored
coefficient word has outer coefficient 11 and uses only 0 and 11. It does not
assume a cap, a periodic exterior, a free carry choice, or a fixed finite width.

The preceding addition has no overflow. Its actual carries satisfy a spatial
two-position recurrence. That recurrence reconstructs every digit of the image
from its complete coefficient word, and makes the preceding symmetric
coefficient word unique. The ordinary196 endpoint retains the actual values at
times k, k+1 and k+2. It is conditional on the overflowing-palindrome branch,
not a branch exclusion or an entry into the eight-bulk cap machinery.

The first-hit frontier and the generic symmetric-value inverse already present
in the repository are not reproved. In particular, this source does not
identify a spatial carry recurrence with a temporal returning cap.

SOURCE ONLY: independent review and strict verification pending.
-/

namespace OverflowPalindromeImage

open DecimalDigits FoldedDecimal

set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 800000

/-- The complete overflow-palindrome predecessor word, including its root. -/
def ZeroEleven (L : Nat) (w : Nat → Nat) : Prop :=
  w 0 = 11 ∧ ∀ i, i < L → w i = 0 ∨ w i = 11

/-- A source-only local grammar. Every inlet is the actual carry of q.
The target word and its digits do not occur in this predicate. -/
def ImageRows (q : Nat → Nat) (L : Nat) : Prop :=
  ∀ i, i < L →
    carry q (i + 1) = carry q (L - i) ∧
    ((carry q i = carry q (L - 1 - i) ∧
      carry q i ≤ carry q (L - i) ∧
      q i + carry q i = 10 * carry q (L - i)) ∨
     (carry q i + carry q (L - 1 - i) = 1 ∧
      q i = 5 + 10 * carry q (L - i)))

private def DetailedRows (q : Nat → Nat) (L : Nat) : Prop :=
  ∀ i, i < L →
    carry q (i + 1) = carry q (L - i) ∧
    ((nextColumns q L i = 0 ∧
      carry q i = carry q (L - 1 - i) ∧
      carry q i ≤ carry q (L - i) ∧
      q i + carry q i = 10 * carry q (L - i) ∧
      output q i = 0) ∨
     (nextColumns q L i = 11 ∧
      carry q i + carry q (L - 1 - i) = 1 ∧
      q i = 5 + 10 * carry q (L - i) ∧
      output q i = 5 + carry q i))

/-- The first component is the low incoming carry; the second is the next
one. The recursion is spatial in the digit position, not in ordinary time. -/
def memory (w : Nat → Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | i + 1 =>
      ((memory w i).2,
        if w i = 0 then (memory w i).1 else 1 - (memory w i).1)

def recoveredDigit (w : Nat → Nat) (i : Nat) : Nat :=
  if w i = 0 then 0 else 5 + (memory w i).1

private theorem scalar_zero (a u v x y d e : Nat)
    (hu : u ≤ 1) (hv : v ≤ 1) (_hd : d ≤ 1) (_he : e ≤ 1)
    (hx : x + 10 * d = a + u) (hy : y + 10 * e = a + v)
    (hs : x + y = 0) :
    d = e ∧ u = v ∧ u ≤ e ∧ a + u = 10 * e ∧ x = 0 := by
  omega

private theorem scalar_eleven (a u v x y d e : Nat)
    (hu : u ≤ 1) (hv : v ≤ 1) (_hd : d ≤ 1) (_he : e ≤ 1)
    (hxb : x ≤ 9) (hyb : y ≤ 9)
    (hx : x + 10 * d = a + u) (hy : y + 10 * e = a + v)
    (hs : x + y = 11) :
    d = e ∧ u + v = 1 ∧ a = 5 + 10 * e ∧ x = 5 + u := by
  omega

private theorem no_overflow_of_outer_eleven (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (ho : nextColumns q L 0 = 11) :
    carry q L = 0 := by
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  by_cases hz : carry q L = 0
  · exact hz
  · have hc : carry q L = 1 := by omega
    have hn := next_column_overflow_outer q L ha.1 hc
    have hl := column_equation q 0
    have hd := output_bounded q 0
    have hzero : carry q 0 = 0 := rfl
    simp only [hzero, Nat.zero_add, Nat.add_zero] at hl
    rw [ho] at hn
    omega

private theorem rows_of_zeroEleven (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hz : ZeroEleven (nextWidth q L) (nextColumns q L))
    (hc : carry q L = 0) : ImageRows q L := by
  have hw : nextWidth q L = L := by simp only [nextWidth, hc, if_true]
  intro i hi
  have hjn : L - 1 - i + 1 = L - i := by omega
  have hu := carry_bounded q L ha.2.2.1 i (by omega)
  have hv := carry_bounded q L ha.2.2.1 (L - 1 - i) (by omega)
  have hd := carry_bounded q L ha.2.2.1 (i + 1) (by omega)
  have he := carry_bounded q L ha.2.2.1 (L - i) (by omega)
  have hlow := column_equation q i
  have hhigh := column_equation q (L - 1 - i)
  rw [hjn, ← ha.2.2.2.1 i hi] at hhigh
  have hem : nextColumns q L i = output q i + output q (L - 1 - i) := by
    simp only [nextColumns, hc, if_true, columnSum, reflected]
  have hcase := hz.2 i (by simpa only [hw] using hi)
  rcases hcase with hzero | heleven
  · have hs : output q i + output q (L - 1 - i) = 0 := by
      exact hem.symm.trans hzero
    obtain ⟨hde, huv, hue, hq, _hx⟩ :=
      scalar_zero (q i) (carry q i) (carry q (L - 1 - i))
        (output q i) (output q (L - 1 - i))
        (carry q (i + 1)) (carry q (L - i)) hu hv hd he hlow hhigh hs
    exact ⟨hde, Or.inl ⟨huv, hue, hq⟩⟩
  · have hs : output q i + output q (L - 1 - i) = 11 := by
      exact hem.symm.trans heleven
    obtain ⟨hde, huv, hq, _hx⟩ :=
      scalar_eleven (q i) (carry q i) (carry q (L - 1 - i))
        (output q i) (output q (L - 1 - i))
        (carry q (i + 1)) (carry q (L - i)) hu hv hd he
        (output_bounded q i) (output_bounded q (L - 1 - i)) hlow hhigh hs
    exact ⟨hde, Or.inr ⟨huv, hq⟩⟩

private theorem rows_complete (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hc : carry q L = 0) (hr : ImageRows q L) :
    DetailedRows q L := by
  intro i hi
  have hsame := (hr i hi).1
  have hlow := column_equation q i
  have hpair := next_column_no_overflow q L i hi ha.2.2.2.1 hc
  refine ⟨hsame, ?_⟩
  rcases (hr i hi).2 with hzero | heleven
  · obtain ⟨huv, hue, hq⟩ := hzero
    refine Or.inl ⟨?_, huv, hue, hq, ?_⟩ <;> omega
  · obtain ⟨huv, hq⟩ := heleven
    refine Or.inr ⟨?_, huv, hq, ?_⟩ <;> omega

/-- Exact whole-word characterization, with all inlets and both ends retained. -/
theorem zeroEleven_preimage_iff (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) :
    ZeroEleven (nextWidth q L) (nextColumns q L) ↔
      carry q L = 0 ∧ q 0 = 5 ∧ ImageRows q L := by
  constructor
  · intro hz
    have hc := no_overflow_of_outer_eleven q L ha hz.1
    have hr := rows_of_zeroEleven q L ha hz hc
    have hfirst := (rows_complete q L ha hc hr 0 ha.1).2
    have hq : q 0 = 5 := by
      rcases hfirst with hzero | heleven
      · have hbad := hzero.1
        have hroot := hz.1
        omega
      · have he := heleven.2.2.1
        simpa only [Nat.sub_zero, hc, Nat.mul_zero, Nat.add_zero] using he
    exact ⟨hc, hq, hr⟩
  · rintro ⟨hc, hq, hr⟩
    have hdetail := rows_complete q L ha hc hr
    have hw : nextWidth q L = L := by simp only [nextWidth, hc, if_true]
    constructor
    · rcases (hdetail 0 ha.1).2 with hzero | heleven
      · have he := hzero.2.2.2.1
        have h0 : carry q 0 = 0 := rfl
        have he' : q 0 + carry q 0 = 10 * carry q L := by
          simpa only [Nat.sub_zero] using he
        omega
      · exact heleven.1
    · intro i hi
      have hiL : i < L := by simpa only [hw] using hi
      rcases (hdetail i hiL).2 with hzero | heleven
      · exact Or.inl hzero.1
      · exact Or.inr heleven.1

private theorem root_carries (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hz : ZeroEleven (nextWidth q L) (nextColumns q L)) :
    carry q 1 = 0 ∧ carry q (L - 1) = 1 := by
  obtain ⟨hc, hq, hr⟩ := (zeroEleven_preimage_iff q L ha).mp hz
  have hdetail := rows_complete q L ha hc hr
  constructor
  · change (q 0 + carry q 0) / 10 = 0
    rw [hq, show carry q 0 = 0 by rfl]
  · rcases (hdetail 0 ha.1).2 with hzero | heleven
    · have hbad := hzero.1
      have hroot := hz.1
      omega
    · have he := heleven.2.1
      have h0 : carry q 0 = 0 := rfl
      simpa only [h0, Nat.zero_add, Nat.sub_zero] using he

/-- Consecutive spatial positions share the actual reverse carry. Thus the
same binary memory is propagated through the whole physical word. -/
theorem spatial_recurrence (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hz : ZeroEleven (nextWidth q L) (nextColumns q L))
    (i : Nat) (hi : i + 1 < L) :
    (nextColumns q L i = 0 ∧ carry q (i + 2) = carry q i) ∨
    (nextColumns q L i = 11 ∧ carry q i + carry q (i + 2) = 1) := by
  have hclass := (zeroEleven_preimage_iff q L ha).mp hz
  have hr := rows_complete q L ha hclass.1 hclass.2.2
  have hn := (hr (i + 1) hi).1
  have hleft : (i + 1) + 1 = i + 2 := by omega
  have hright : L - (i + 1) = L - 1 - i := by omega
  rw [hleft, hright] at hn
  rcases (hr i (by omega)).2 with hzero | heleven
  · exact Or.inl ⟨hzero.1, hn.trans hzero.2.1.symm⟩
  · refine Or.inr ⟨heleven.1, ?_⟩
    rw [hn]
    exact heleven.2.1

private theorem memory_actual (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hz : ZeroEleven (nextWidth q L) (nextColumns q L)) :
    ∀ i, i + 1 ≤ L →
      memory (nextColumns q L) i = (carry q i, carry q (i + 1)) := by
  intro i
  induction i with
  | zero =>
    intro _
    have hc := (root_carries q L ha hz).1
    change (0, 0) = (carry q 0, carry q 1)
    rw [hc]
    rfl
  | succ i ih =>
    intro hi
    have hprev := ih (by omega)
    have hs := spatial_recurrence q L ha hz i (by omega)
    have hu := carry_bounded q L ha.2.2.1 i (by omega)
    rcases hs with hzero | heleven
    · simp only [memory, hprev, hzero.1, if_true, Prod.fst, Prod.snd]
      apply Prod.ext
      · rfl
      · exact hzero.2.symm
    · have hn : nextColumns q L i ≠ 0 := by omega
      have hnxt : 1 - carry q i = carry q (i + 2) := by omega
      simp only [memory, hprev, hn, if_false, Prod.fst, Prod.snd]
      apply Prod.ext
      · rfl
      · exact hnxt

/-- All digits, not only a fixed prefix, are recovered from the complete
0/11 coefficient word. There is no candidate enumeration in this definition. -/
theorem zeroEleven_digit_decoder (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hz : ZeroEleven (nextWidth q L) (nextColumns q L)) :
    ∀ i, i < L →
      output q i = recoveredDigit (nextColumns q L) i ∧
      (output q i = 0 ∨ output q i = 5 ∨ output q i = 6) ∧
      (q i = 0 ∨ q i = 5 ∨ q i = 9 ∨ q i = 10 ∨ q i = 15) := by
  have hclass := (zeroEleven_preimage_iff q L ha).mp hz
  have hr := rows_complete q L ha hclass.1 hclass.2.2
  intro i hi
  have hm := memory_actual q L ha hz i (by omega)
  have hu := carry_bounded q L ha.2.2.1 i (by omega)
  have he := carry_bounded q L ha.2.2.1 (L - i) (by omega)
  rcases (hr i hi).2 with hzero | heleven
  · refine ⟨?_, Or.inl hzero.2.2.2.2, ?_⟩
    · simp only [recoveredDigit, hzero.1, if_true]
      exact hzero.2.2.2.2
    · have hbalance := hzero.2.2.2.1
      have horder := hzero.2.2.1
      omega
  · have hn : nextColumns q L i ≠ 0 := by omega
    refine ⟨?_, ?_, ?_⟩
    · simp only [recoveredDigit, hn, if_false, hm, Prod.fst]
      exact heleven.2.2.2
    · have hx := heleven.2.2.2
      omega
    · have hcoeff := heleven.2.2.1
      omega

/-- A real odd centre retains the original even-coefficient condition. -/
theorem centre_restriction (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q)
    (hz : ZeroEleven (nextWidth q L) (nextColumns q L))
    (i : Nat) (hi : i < L) (hmid : i = L - 1 - i) :
    (q i = 0 ∨ q i = 10) ∧ output q i = 0 := by
  have hclass := (zeroEleven_preimage_iff q L ha).mp hz
  have hr := rows_complete q L ha hclass.1 hclass.2.2
  have heven := ha.2.2.2.2 i hi hmid
  have hu := carry_bounded q L ha.2.2.1 i (by omega)
  have he := carry_bounded q L ha.2.2.1 (L - i) (by omega)
  rcases (hr i hi).2 with hzero | heleven
  · have hb := hzero.2.2.2.1
    have hx := hzero.2.2.2.2
    exact ⟨by omega, hx⟩
  · have hcoeff := heleven.2.2.1
    omega

private theorem memory_congr (w v : Nat → Nat) (L : Nat)
    (h : ∀ i, i < L → w i = v i) :
    ∀ i, i ≤ L → memory w i = memory v i := by
  intro i
  induction i with
  | zero => intro _; rfl
  | succ i ih =>
    intro hi
    simp only [memory, ih (by omega), h i (by omega)]

/-- Within this complete image class, the next mirrored word determines the
entire preceding symmetric word. This does not determine the original digit
split of that preceding integer. The generic numeric inverse is reused. -/
theorem zeroEleven_nextColumns_injective (q r : Nat → Nat) (L : Nat)
    (hq : Admissible L q) (hr : Admissible L r)
    (hzq : ZeroEleven (nextWidth q L) (nextColumns q L))
    (hzr : ZeroEleven (nextWidth r L) (nextColumns r L))
    (heq : ∀ i, i < L → nextColumns q L i = nextColumns r L i) :
    ∀ i, i < L → q i = r i := by
  have hqc := ((zeroEleven_preimage_iff q L hq).mp hzq).1
  have hrc := ((zeroEleven_preimage_iff r L hr).mp hzr).1
  have hm := memory_congr (nextColumns q L) (nextColumns r L) L heq
  have hout : ∀ i, i < L → output q i = output r i := by
    intro i hi
    rw [(zeroEleven_digit_decoder q L hq hzq i hi).1,
      (zeroEleven_digit_decoder r L hr hzr i hi).1]
    simp only [recoveredDigit, heq i hi, hm i (by omega)]
  have hv : value (output q) L = value (output r) L :=
    value_congr _ _ L hout
  have hqv := value_output q L
  have hrv := value_output r L
  simp only [hqc, Nat.zero_mul, Nat.add_zero] at hqv
  simp only [hrc, Nat.zero_mul, Nat.add_zero] at hrv
  have hval : value q L = value r L :=
    hqv.symm.trans (hv.trans hrv)
  exact ReverseAddInverse.symmetric_value_injective q r L
    hq.2.2.1 hr.2.2.1 hq.2.2.2.1 hr.2.2.2.1 hval

/-- The complete actual second-past row of an overflowing palindrome on196.
The overflow premise concerns the next actual coefficient word, rather than
a supplied abstract bit. All recovered digits represent orbit196(k+1). -/
theorem actual196_overflow_palindrome_source (k L : Nat) (d : Nat → Nat)
    (hcan : Canonical (Lychrel196.orbit 196 k) d L)
    (hpal : Lychrel196.Palindrome (Lychrel196.orbit 196 (k + 2)))
    (hover : carry (nextColumns (columnSum d L) L)
      (nextWidth (columnSum d L) L) = 1) :
    let q := columnSum d L
    ZeroEleven L (nextColumns q L) ∧
    carry q L = 0 ∧ q 0 = 5 ∧
    Canonical (Lychrel196.orbit 196 (k + 1)) (output q) L ∧
    carry q 1 = 0 ∧ carry q (L - 1) = 1 ∧
    ImageRows q L ∧
    (∀ i, i < L → output q i = recoveredDigit (nextColumns q L) i) := by
  let q := columnSum d L
  have ha : Admissible L q :=
    NormalizationBridge.canonical_admissible (Lychrel196.orbit 196 k) d L hcan
  obtain ⟨e, he, hnext⟩ :=
    representation_next (Lychrel196.orbit 196 k) d q L hcan (fun _ _ => rfl)
  have hce : carry (columnSum e (nextWidth q L)) (nextWidth q L) = 1 := by
    rw [carry_congr_upto (columnSum e (nextWidth q L))
      (nextColumns q L) (nextWidth q L) hnext (nextWidth q L) (Nat.le_refl _)]
    exact hover
  have hp : Lychrel196.Palindrome
      (Lychrel196.step (value e (nextWidth q L))) := by
    rw [he.2.2.2]
    exact hpal
  have hpattern := (step_palindrome_iff_overflow e (nextWidth q L)
    he.1 he.2.1 he.2.2.1 hce).mp hp
  have hz : ZeroEleven (nextWidth q L) (nextColumns q L) := by
    constructor
    · simpa only [hnext 0 he.1] using hpattern.1
    · intro i hi
      simpa only [hnext i hi] using hpattern.2 i hi
  obtain ⟨hc, hroot, hrows⟩ := (zeroEleven_preimage_iff q L ha).mp hz
  have hw : nextWidth q L = L := by simp only [nextWidth, hc, if_true]
  have hactual : Canonical (Lychrel196.orbit 196 (k + 1)) (output q) L :=
    canonical_next_no_overflow (Lychrel196.orbit 196 k) d L hcan hc
  have hb := root_carries q L ha hz
  refine ⟨?_, hc, hroot, hactual, hb.1, hb.2, hrows, ?_⟩
  · simpa only [hw] using hz
  · intro i hi
    exact (zeroEleven_digit_decoder q L ha hz i hi).1

#print axioms zeroEleven_preimage_iff
#print axioms spatial_recurrence
#print axioms zeroEleven_digit_decoder
#print axioms centre_restriction
#print axioms zeroEleven_nextColumns_injective
#print axioms actual196_overflow_palindrome_source

end OverflowPalindromeImage
