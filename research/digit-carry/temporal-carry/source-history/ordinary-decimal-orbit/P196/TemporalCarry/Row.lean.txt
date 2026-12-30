import P196.Foundations.LychrelDigitSums

/-!
Exact carry accounting for two ordinary steps. The only bits used are from
the first step. Index zero is the units column before reflection.
-/
namespace P196.TemporalCarry

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open DecimalWidthGrowth NormalizationBridge

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000
set_option maxRecDepth 8000

/-- The reversed incoming carry vector at the actual output width.
For a growing row this includes the final one. In a stable-width row the
omitted bit is zero. The last (most significant) bit is the initial zero. -/
def code (q : Nat → Nat) (L : Nat) : Nat :=
  value (reflected (carry q) (nextWidth q L)) (nextWidth q L)

/-- The multiplier selected by the single final carry. -/
def factor (q : Nat → Nat) (L : Nat) : Nat :=
  if carry q L = 0 then 2 else 11

private theorem rev_succ (d : Nat → Nat) (L : Nat) :
    value (reflected d (L+1)) (L+1) = d L + 10 * value (reflected d L) L := by
  rw [value_shift]
  have hv : value (fun i => reflected d (L+1) (i+1)) L = value (reflected d L) L := by
    apply value_congr
    intro i hi
    unfold reflected
    congr 1
    omega
  rw [hv]
  simp [reflected]

private theorem rev_normalization (q : Nat → Nat) (L : Nat)
    (hs : ∀ i, i < L → q i = q (L-1-i)) :
    value (reflected (output q) L) L + 99 * value (reflected (carry q) L) L +
      10 * carry q L = value q L := by
  let c := carry q
  let b := fun i => c (i+1)
  have hb : value (reflected b L) L = value (reflected c (L+1)) (L+1) := by
    rw [reflected_value_shift]
    have hz : c 0 = 0 := rfl
    rw [hz,Nat.zero_mul,Nat.add_zero]
  have he := value_congr
    (fun i => reflected (output q) L i + 10 * reflected b L i)
    (fun i => q i + reflected c L i) L (by
      intro i hi
      dsimp only [reflected,b,c]
      rw [column_equation, ← hs i hi])
  rw [value_add _ (fun i => 10 * reflected b L i), AstraModular.value_scale,
    value_add, hb, rev_succ] at he
  change value (reflected (output q) L) L + 99 * value (reflected c L) L +
    10 * c L = value q L
  omega

private theorem canon_rev (n L : Nat) (d : Nat → Nat) (hc : Canonical n d L) :
    reverse10 n = value (reflected d L) L := by
  rw [← hc.2.2.2, reverse10_value d L hc.2.1 (Or.inr hc.2.2.1)]

/-- A complete decimal row gives an exact two-step integer identity,
including the width-one and zero-units boundary cases. -/
theorem two_step (n : Nat) (d : Nat → Nat) (L : Nat) (hc : Canonical n d L) :
    step (step n) + 99 * code (columnSum d L) L =
      factor (columnSum d L) L * step n := by
  let q := columnSum d L
  have hv : step n = value q L := step_eq_word_value n d q L hc (fun _ _ => rfl)
  have h := rev_normalization q L (columnSum_symmetric d L)
  change step n + reverse10 (step n) + 99 * code q L = factor q L * step n
  rcases actual_overflow_cases d L hc.2.1 with ho | ho
  · have hc' : Canonical (step n) (output q) L := canonical_next_no_overflow n d L hc ho
    change carry q L = 0 at ho
    rw [canon_rev _ _ _ hc',code,nextWidth,if_pos ho,factor,if_pos ho]
    omega
  · have hc' : Canonical (step n) (extended q L) (L+1) :=
      canonical_next_overflow n d L hc ho
    change carry q L = 1 at ho
    have hn : carry q L ≠ 0 := by omega
    have he : value (reflected (extended q L) L) L = value (reflected (output q) L) L := by
      apply value_congr
      intro i hi
      simp only [reflected, extended, if_pos (show L-1-i < L by omega)]
    have hx : extended q L L = carry q L := by simp [extended]
    rw [canon_rev _ _ _ hc',rev_succ,he,hx,code,nextWidth,if_neg hn,rev_succ,
      factor,if_neg hn]
    omega

/-- Words outside their physical width need not be aligned. -/
theorem two_step_of_representation (n : Nat) (d q : Nat → Nat) (L : Nat)
    (hc : Canonical n d L) (hr : ∀ i, i < L → columnSum d L i = q i) :
    step (step n) + 99 * code q L = factor q L * step n := by
  have he := carry_congr_upto (columnSum d L) q L hr
  have hw : nextWidth (columnSum d L) L = nextWidth q L := by
    simp only [nextWidth, he L (by omega)]
  have hb : code (columnSum d L) L = code q L := by
    unfold code
    rw [hw]
    apply value_congr
    intro i hi
    apply he
    unfold nextWidth
    split <;> omega
  have h := two_step n d L hc
  rw [hb, factor, he L (by omega)] at h
  exact h

/-- At every clock this identifies the literal carry row supplying
the two-step recurrence, with both integers in the ordinary orbit. -/
theorem orbit_row (n : Nat) (d q : Nat → Nat) (L t : Nat)
    (hc : Canonical n d L) (hr : ∀ i, i < L → columnSum d L i = q i) :
    orbit n (t+2) + 99 * code (iterPairs q L t).2 (iterPairs q L t).1 =
      factor (iterPairs q L t).2 (iterPairs q L t).1 * orbit n (t+1) := by
  obtain ⟨e,he,hq⟩ := iterPairs_representation n d q L t hc hr
  exact two_step_of_representation _ e _ _ he hq

end P196.TemporalCarry
