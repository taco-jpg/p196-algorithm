import P196.OriginalCountObserver.HistoryTenBadSafeAncestry
import P196.OriginalCountObserver.HistoryTenBadSingleton

/-!
The fixed singleton-Bad class cannot be a first original Bad coefficient
word at literal stage k >= 10. The five predecessor words here belong to
one actual initialized trace. The accepted source clock supplies mod11
validity from stage5; the extra five stages are essential to this argument.

The reconstruction helpers below retain the accepted arithmetic owner's
private full-fold proof, which has no public importable declaration.
No new inverse search or full-observer evaluation occurs in this file.
-/
namespace P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit

open DecimalDigits FoldedDecimal OverflowCarryNormalization
open Agent107.FoldedTransducer
open Agent104.DFASafety.FinitePrefixCertificate
open Agent107.FoldedTransducer.FirstCountFourModEleven
open P196.OriginalArithmeticGuard
open P196.OriginalCountObserver.ThirdModElevenFibreThirtyNine
open P196.OriginalCountObserver.HistoryTenBadSafeAncestry
open P196.OriginalCountObserver.HistoryTenBadSingleton
open P196.OriginalCountObserver.FixedDepthTwoImageProjection

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 8000000

private theorem reconstructed_full {L : Nat} {q : Nat → Nat} (ha : Admissible L q) :
    fullCoefficients (foldPrefix L q) = List.ofFn fun i : Fin L => q i.val := by
  let xs := List.ofFn fun i : Fin (L / 2) => q i.val
  let ys := (inputCenter L q).toList
  have hx : xs.length = L / 2 := List.length_ofFn
  have hy : ys.length = L % 2 := by
    unfold ys inputCenter
    split
    · simp <;> omega
    · simp <;> omega
  change xs ++ ys ++ xs.reverse = _
  apply List.ext_getElem
  · rw [List.length_append, List.length_append, List.length_reverse, hx, hy,
      List.length_ofFn]
    omega
  · intro i hi hj
    have hiL : i < L := by simpa using hj
    rw [List.getElem_ofFn]
    by_cases hl : i < (xs ++ ys).length
    · rw [List.getElem_append_left hl]
      by_cases h : i < xs.length
      · rw [List.getElem_append_left h]
        unfold xs
        rw [List.getElem_ofFn]
      · rw [List.getElem_append_right (Nat.le_of_not_gt h)]
        rw [List.length_append] at hl
        have hi' : i = L / 2 := by omega
        have hm : L % 2 ≠ 0 := by omega
        simp [ys, inputCenter, hm, hx, hi']
    · rw [List.getElem_append_right (Nat.le_of_not_gt hl), List.getElem_reverse]
      rw [List.length_append] at hl
      unfold xs
      rw [List.getElem_ofFn]
      simp only [List.length_append, List.length_ofFn, hy]
      rw [show L / 2 - 1 - (i - (L / 2 + L % 2)) = L - 1 - i by omega]
      exact (ha.2.2.2.1 i hiL).symm

#check reconstructed_full

private theorem reconstructed_width {L : Nat} {q : Nat → Nat}
    (ha : Admissible L q) : width (foldPrefix L q) = L := by
  unfold width
  rw [reconstructed_full ha, List.length_ofFn]

#check reconstructed_width

private theorem reconstructed_columns {L : Nat} {q : Nat → Nat}
    (ha : Admissible L q) :
    ∀ i, i < L → columns (foldPrefix L q) i = q i := by
  intro i hi
  simp only [columns, reconstructed_full ha, List.getD_eq_getElem?_getD,
    List.getElem?_ofFn, dif_pos hi, Option.getD_some]

#check reconstructed_columns

private theorem folded_bad_is_original
    {L : Nat} {q : Nat → Nat} (ha : Admissible L q)
    (hb : BadWord (width (foldPrefix L q)) (columns (foldPrefix L q))) :
    BadWord L q := by
  rw [reconstructed_width ha] at hb
  have hc := reconstructed_columns ha
  rcases hb with h | ⟨hh, h⟩
  · left
    intro i hi
    rw [← hc i hi]
    exact h i hi
  · right
    refine ⟨?_, ?_⟩
    · rw [← hc 0 ha.1]
      exact hh
    · intro i hi
      rw [← hc i hi]
      exact h i hi

#check folded_bad_is_original

/-- The endpoint is the literal target. Only the actual last five original
coefficient words are assumed safe, and every edge is from the same trace. -/
theorem literal196_target_last_five_not_all_safe
    (k : Nat) (hk : 10 ≤ k)
    (he : foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 = target) :
    ¬ (∀ j : Nat, k - 5 ≤ j → j < k →
      ¬ BadWord (iterPairs seed196Columns 3 j).1
        (iterPairs seed196Columns 3 j).2) := by
  intro hprior
  have hseed : Admissible 3 seed196Columns :=
    NormalizationBridge.canonical_admissible 196
      DecimalWidthGrowth.digits196 3 seed196_canonical
  let w : Nat → Word := fun j =>
    foldPrefix (iterPairs seed196Columns 3 j).1
      (iterPairs seed196Columns 3 j).2
  have ha : ∀ j, Admissible (iterPairs seed196Columns 3 j).1
      (iterPairs seed196Columns 3 j).2 :=
    fun j => CarryHistory.iterPairs_admissible seed196Columns 3 j hseed
  have hr : ∀ j, Ready (w j) :=
    fun j => ready_foldPrefix (ha j)
  have hm : ∀ j, 5 ≤ j → ModElevenReady (w j) := by
    intro j hj
    refine ⟨hr j, ?_⟩
    change V (foldPrefix (iterPairs seed196Columns 3 j).1
      (iterPairs seed196Columns 3 j).2) % 11 = 0
    rw [V_foldPrefix (ha j)]
    exact original196_source_mod11_after_five
      DecimalWidthGrowth.digits196 seed196Columns 3 j
      seed196_canonical (fun _ _ => rfl) hj
  have hs : ∀ j, stepWord (w j) = w (j + 1) :=
    fun j => stepWord_foldPrefix (ha j)
  have hn : ∀ j, k - 5 ≤ j → j < k →
      ¬ BadWord (width (w j)) (columns (w j)) := by
    intro j hlo hhi hb
    exact hprior j hlo hhi (folded_bad_is_original (ha j) hb)
  have h0 : SafePredecessors 0 (w (k - 5)) := True.intro
  have h1 : SafePredecessors 1 (w (k - 4)) := by
    refine ⟨w (k - 5), hm _ (by omega), hn _ (by omega) (by omega), ?_, h0⟩
    simpa only [show (k - 5) + 1 = k - 4 by omega] using hs (k - 5)
  have h2 : SafePredecessors 2 (w (k - 3)) := by
    refine ⟨w (k - 4), hm _ (by omega), hn _ (by omega) (by omega), ?_, h1⟩
    simpa only [show (k - 4) + 1 = k - 3 by omega] using hs (k - 4)
  have h3 : SafePredecessors 3 (w (k - 2)) := by
    refine ⟨w (k - 3), hm _ (by omega), hn _ (by omega) (by omega), ?_, h2⟩
    simpa only [show (k - 3) + 1 = k - 2 by omega] using hs (k - 3)
  have h4 : SafePredecessors 4 (w (k - 1)) := by
    refine ⟨w (k - 2), hm _ (by omega), hn _ (by omega) (by omega), ?_, h3⟩
    simpa only [show (k - 2) + 1 = k - 1 by omega] using hs (k - 2)
  have h5 : SafePredecessors 5 (w k) := by
    refine ⟨w (k - 1), hm _ (by omega), hn _ (by omega) (by omega), ?_, h4⟩
    simpa only [show (k - 1) + 1 = k by omega] using hs (k - 1)
  have he' : w k = target := he
  rw [he'] at h5
  exact target_no_safe_five h5

#check literal196_target_last_five_not_all_safe

/-- This is an exclusion of one exact full-signature class at a late first
Bad stage. It neither proves safety of every class nor proves the conjecture. -/
theorem literal196_full_class_not_first_bad
    (k : Nat) (hk : 10 ≤ k)
    (he : fullRawSignature
      (foldPrefix (iterPairs seed196Columns 3 k).1
        (iterPairs seed196Columns 3 k).2) = fullRawSignature badTarget) :
    ¬ (BadWord (iterPairs seed196Columns 3 k).1
        (iterPairs seed196Columns 3 k).2 ∧
      ∀ j : Nat, j < k →
        ¬ BadWord (iterPairs seed196Columns 3 j).1
          (iterPairs seed196Columns 3 j).2) := by
  intro hfirst
  have hseed : Admissible 3 seed196Columns :=
    NormalizationBridge.canonical_admissible 196
      DecimalWidthGrowth.digits196 3 seed196_canonical
  have hr : Ready (foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2) :=
    ready_foldPrefix (CarryHistory.iterPairs_admissible seed196Columns 3 k hseed)
  have hw := bad_target_full_fibre_singleton
    (foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2) hr he
  have ht : foldPrefix (iterPairs seed196Columns 3 k).1
      (iterPairs seed196Columns 3 k).2 = target := by
    simpa only [target, badTarget] using hw
  apply literal196_target_last_five_not_all_safe k hk ht
  intro j _ hj
  exact hfirst.2 j hj

#check literal196_full_class_not_first_bad

#print axioms literal196_target_last_five_not_all_safe
#print axioms literal196_full_class_not_first_bad

end P196.OriginalCountObserver.HistoryTenBadSingletonFirstHit
