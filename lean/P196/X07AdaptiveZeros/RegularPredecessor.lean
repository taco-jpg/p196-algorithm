import P196.X07AdaptiveZeros.ReturnGrowth
import P196.Agent105NumericDecoder.Agent105DecoderTarget9df76b

/-! Every actual immediate predecessor of the regular X07 landing family
has positive paired columns. The complete predecessor decoder's existing
WidthChoice and PayloadSpec are reused; no new inverse transition model
or repeated normalization proof is introduced. -/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open Agent105DecoderTarget9df76b

theorem regular_target_units_zero (s : Nat) (hs : 1≤s) :
    digitAt (W 10 s) 0=0 := by
  unfold W
  rw [digitAt_append_left (List.replicate s 0) _ 0 (by simp; omega)]
  exact digitAt_replicate s 0 0 (by omega)

/-- The occupied middle and upper nine-run in the actual normalized
target numeral, rather than its paired-column abstraction. -/
theorem regular_target_large_digit (s i : Nat) (hlo : s≤i) (hhi : i<2*s+2) :
    8≤digitAt (W 10 s) i := by
  unfold W
  rw [digitAt_append_right (List.replicate s 0) _ i (by simp; omega)]
  simp only [List.length_replicate]
  by_cases hsmall : i-s<2
  · rw [digitAt_append_left [10-1,10-2] _ (i-s) (by simpa using hsmall)]
    have hcases : i-s=0 ∨ i-s=1 := by omega
    rcases hcases with h | h <;> rw [h] <;> decide
  · rw [digitAt_append_right [10-1,10-2] _ (i-s) (by simp; omega)]
    simp only [List.length_cons,List.length_nil,Nat.reduceAdd]
    rw [digitAt_append_left (List.replicate s (10-1)) _ (i-s-2) (by simp; omega)]
    rw [digitAt_replicate s (10-1) (i-s-2) (by omega)]
    decide

/-- The existing physical payload of this exact target forces overflow,
the old width, and its outer pair sum. The target's zero units digit is
used before choosing a width branch. -/
theorem regular_predecessor_output_data (q : Nat → Nat) (L s h : Nat)
    (hs : 2≤s)
    (hw : WidthChoice (digitAt (W 10 s)) (W 10 s).length L h)
    (hp : PayloadSpec (digitAt (W 10 s)) L h q) :
    carry q L=1 ∧ L=2*s+3 ∧ q 0=10 := by
  have ha := hp.1
  have hzero := (hp.2.1 0 ha.1).trans (regular_target_units_zero s (by omega))
  have houter : q 0=10 := by
    have hpos := ha.2.1
    have hbound := ha.2.2.1 0 ha.1
    change q 0%10=0 at hzero
    omega
  have hmirror := ha.2.2.2.1 0 ha.1
  simp only [Nat.sub_zero] at hmirror
  have hL : 0<L := ha.1
  have hcolumn : output q (L-1) + 10*carry q L = q (L-1)+carry q (L-1) := by
    simpa only [show L-1+1=L by omega] using column_equation q (L-1)
  have houtput := output_bounded q (L-1)
  have hcarryBound := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  rw [←hmirror,houter] at hcolumn
  have hcarry : carry q L=1 := by omega
  have hh : h=1 := hp.2.2.symm.trans hcarry
  have htargetLength := W_length s
  have hlength : L=2*s+3 := by
    rcases hw with ⟨hW,hz⟩ | ⟨hW,ho,htop⟩ <;> omega
  exact ⟨hcarry,hlength,houter⟩

/-- Every old paired column is positive. A zero old coefficient emits
only its binary incoming carry, whereas the target middle/upper digits
are at least eight. Old reflection covers the remaining internal indices. -/
theorem regular_predecessor_payload_positive (q : Nat → Nat) (L s h : Nat)
    (hs : 2≤s)
    (hw : WidthChoice (digitAt (W 10 s)) (W 10 s).length L h)
    (hp : PayloadSpec (digitAt (W 10 s)) L h q) :
    carry q L=1 ∧ L=2*s+3 ∧ q 0=10 ∧ ∀ i, i<L → 0<q i := by
  obtain ⟨hcarry,hlength,houter⟩ := regular_predecessor_output_data q L s h hs hw hp
  have ha := hp.1
  refine ⟨hcarry,hlength,houter,?_⟩
  have hupper (j : Nat) (hjlo : s≤j) (hjhi : j<L-1) : 0<q j := by
    have hdigit := regular_target_large_digit s j hjlo (by omega)
    have hcolumn := column_equation q j
    have hcarryBit := carry_bounded q L ha.2.2.1 j (by omega)
    rw [hp.2.1 j (by omega)] at hcolumn
    omega
  intro i hi
  by_cases hi0 : i=0
  · subst i
    exact ha.2.1
  · by_cases hlast : i=L-1
    · have hmirror := ha.2.2.2.1 0 ha.1
      simp only [Nat.sub_zero] at hmirror
      rw [hlast,←hmirror]
      exact ha.2.1
    · by_cases hhigh : s≤i
      · exact hupper i hhigh (by omega)
      · rw [ha.2.2.2.1 i hi]
        exact hupper (L-1-i) (by omega) (by omega)

/-- Actual-number adapter for an arbitrary existing paired-column model.
The imported complete decoder supplies all physical carry/output data,
and its prefix-congruence theorem transfers the chosen representation. -/
theorem regular_predecessor_model_positive (n L s : Nat) (d q : Nat → Nat)
    (hc : DecimalDigits.Canonical n d L)
    (hrep : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (hs : 2≤s) (he : Lychrel196.step n=val 10 (W 10 s)) :
    carry q L=1 ∧ L=2*s+3 ∧ q 0=10 ∧ ∀ i, i<L → 0<q i := by
  have ht : DecimalDigits.Canonical (val 10 (W 10 s))
      (digitAt (W 10 s)) (W 10 s).length := by
    apply (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
    simpa only [phase_zero] using phase_actual_canonical 0 s (by omega)
  obtain ⟨h,hw,hp⟩ := canonical_predecessor_payload (val 10 (W 10 s)) n
    (digitAt (W 10 s)) d (W 10 s).length L ht hc he
  have hpq := payload_congr (digitAt (W 10 s)) L h
    (DecimalDigits.columnSum d L) q hp hrep
  exact regular_predecessor_payload_positive q L s h hs hw hpq

theorem regular_predecessor_columns_positive (n L s : Nat) (d : Nat → Nat)
    (hc : DecimalDigits.Canonical n d L) (hs : 2≤s)
    (he : Lychrel196.step n=val 10 (W 10 s)) :
    ∀ i, i<L → 0<DecimalDigits.columnSum d L i := by
  exact (regular_predecessor_model_positive n L s d (DecimalDigits.columnSum d L)
    hc (fun _ _ => rfl) hs he).2.2.2

#print axioms regular_target_units_zero
#print axioms regular_target_large_digit
#print axioms regular_predecessor_output_data
#print axioms regular_predecessor_payload_positive
#print axioms regular_predecessor_model_positive
#print axioms regular_predecessor_columns_positive
end X07AdaptiveZeros
