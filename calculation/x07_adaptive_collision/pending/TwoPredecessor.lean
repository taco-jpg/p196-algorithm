import P196.X07AdaptiveZeros.RegularPredecessor
import P196.X07AdaptiveZeros.OuterTwoTerminal

/-!
UNVERIFIED RESEARCH DRAFT.  Quantitative information on the complete
immediate predecessor settles the nonoverflow branch one step farther back.
The overflow branch remains a separate full-row obligation.  No numerical
return, complete two-step positivity claim, or new parameter bound is assumed.

The first-predecessor decoder and outer-width conclusions are reused from
RegularPredecessor.  This file strengthens its scalar lower bound without
reconstructing the normalization or inverse carry table.
-/
namespace X07AdaptiveZeros
open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent120.Neutral PaperRegularFamily PaperRegularNoReturn
open Agent105DecoderTarget9df76b

/-- The existing payload data actually gives a uniform lower bound seven.
The stronger conclusion follows from output >= 8 and incoming carry <= 1. -/
theorem regular_predecessor_payload_ge_seven (q : Nat → Nat) (L s h : Nat)
    (hs : 2≤s)
    (hw : WidthChoice (digitAt (W 10 s)) (W 10 s).length L h)
    (hp : PayloadSpec (digitAt (W 10 s)) L h q) :
    ∀ i, i<L → 7≤q i := by
  obtain ⟨_,hlength,houter⟩ := regular_predecessor_output_data q L s h hs hw hp
  have ha := hp.1
  have hupper (j : Nat) (hjlo : s≤j) (hjhi : j<L-1) : 7≤q j := by
    have hdigit := regular_target_large_digit s j hjlo (by omega)
    have hcolumn := column_equation q j
    have hcarryBit := carry_bounded q L ha.2.2.1 j (by omega)
    rw [hp.2.1 j (by omega)] at hcolumn
    omega
  intro i hi
  by_cases hi0 : i=0
  · rw [hi0,houter]
    decide
  · by_cases hlast : i=L-1
    · have hmirror := ha.2.2.2.1 0 ha.1
      simp only [Nat.sub_zero] at hmirror
      rw [hlast,←hmirror,houter]
      decide
    · by_cases hhigh : s≤i
      · exact hupper i hhigh (by omega)
      · rw [ha.2.2.2.1 i hi]
        exact hupper (L-1-i) (by omega) (by omega)

/-- The quantitative bound applies to the actual paired columns of every
ordinary immediate predecessor, through the existing complete decoder. -/
theorem regular_predecessor_model_ge_seven (n L s : Nat) (d q : Nat → Nat)
    (hc : DecimalDigits.Canonical n d L)
    (hrep : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (hs : 2≤s) (he : Lychrel196.step n=val 10 (W 10 s)) :
    ∀ i, i<L → 7≤q i := by
  have ht : DecimalDigits.Canonical (val 10 (W 10 s))
      (digitAt (W 10 s)) (W 10 s).length := by
    apply (Agent422DecimalCompatibility.canonical_iff _ _ _).mp
    simpa only [phase_zero] using phase_actual_canonical 0 s (by omega)
  obtain ⟨h,hw,hp⟩ := canonical_predecessor_payload (val 10 (W 10 s)) n
    (digitAt (W 10 s)) d (W 10 s).length L ht hc he
  have hpq := payload_congr (digitAt (W 10 s)) L h
    (DecimalDigits.columnSum d L) q hp hrep
  exact regular_predecessor_payload_ge_seven q L s h hs hw hpq

/-- A zero coefficient cannot emit a coefficient at least three without
overflow.  This is an immediate application of the existing full-word law. -/
theorem source_positive_of_next_ge_three_no_overflow (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hg : carry q L=0)
    (hnext : ∀ i, i<L → 3≤nextColumns q L i) :
    ∀ i, i<L → 0<q i := by
  intro i hi
  have he := next_column_no_overflow q L i hi ha.2.2.2.1 hg
  have hl := carry_bounded q L ha.2.2.1 i (by omega)
  have hh := carry_bounded q L ha.2.2.1 (L-1-i) (by omega)
  have hn := hnext i hi
  omega

/-- Every actual two-step predecessor whose first step has no overflow
has positive paired columns.  No condition is imposed on the final overflow;
the complete target decoder supplies the intermediate lower bound. -/
theorem regular_two_predecessor_model_positive_no_overflow
    (n L s : Nat) (d q : Nat → Nat)
    (hc : DecimalDigits.Canonical n d L)
    (hrep : ∀ i, i<L → DecimalDigits.columnSum d L i=q i)
    (hs : 2≤s) (hg : carry q L=0)
    (he : Lychrel196.step (Lychrel196.step n)=val 10 (W 10 s)) :
    ∀ i, i<L → 0<q i := by
  have ha := NormalizationBridge.admissible_congr L (DecimalDigits.columnSum d L) q
    (NormalizationBridge.canonical_admissible n d L hc) hrep
  obtain ⟨e,hcNext,hrepNext⟩ := representation_next n d q L hc hrep
  have hwidth : nextWidth q L=L := by simp [nextWidth,hg]
  rw [hwidth] at hcNext hrepNext
  have hlarge := regular_predecessor_model_ge_seven (Lychrel196.step n) L s
    e (nextColumns q L) hcNext hrepNext hs he
  exact source_positive_of_next_ge_three_no_overflow q L ha hg
    (fun i hi => Nat.le_trans (by decide) (hlarge i hi))

private theorem outer_two_penultimate_finite :
    ∀ a ∈ List.range 19, ∀ b ∈ List.range 19, ∀ e ∈ [0,1], 0<a →
      outerTwoNext a b e=(10,9) →
        (a=5 ∧ b=4 ∧ e=1 ∧ outerTwoCarry a b e=0) ∨
        (a=9 ∧ b=9 ∧ e=1 ∧ outerTwoCarry a b e=1) := by decide

/-- A complete finite prefix case split.  The second case alone does not
imply positivity of the unobserved source interior. -/
theorem outer_two_penultimate_inverse (a b e : Nat)
    (ha : 0<a) (ha18 : a≤18) (hb : b≤18) (he : e≤1)
    (ht : outerTwoNext a b e=(10,9)) :
    (a=5 ∧ b=4 ∧ e=1 ∧ outerTwoCarry a b e=0) ∨
    (a=9 ∧ b=9 ∧ e=1 ∧ outerTwoCarry a b e=1) := by
  exact outer_two_penultimate_finite a (by simp; omega) b (by simp; omega)
    e (by simp; omega) ha ht

#print axioms regular_predecessor_payload_ge_seven
#print axioms regular_predecessor_model_ge_seven
#print axioms source_positive_of_next_ge_three_no_overflow
#print axioms regular_two_predecessor_model_positive_no_overflow
#print axioms outer_two_penultimate_inverse
end X07AdaptiveZeros
