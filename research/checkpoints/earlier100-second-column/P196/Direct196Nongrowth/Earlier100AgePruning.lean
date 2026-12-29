import P196.Direct196Nongrowth.Earlier100Actual196

/-! Two-step physical ancestry removes the high source-second alternatives
from the earlier100 cover. All numeric endpoints retain actual orbit times,
canonical representatives, and full bounded normalized maps. -/
namespace P196.Direct196Nongrowth.Earlier100AgePruning

open Lychrel196 DecimalDigits FoldedDecimal OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier100SecondColumn
open P196.Direct196Nongrowth.Earlier100Actual196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 300000

private theorem growing_outer_le_ten (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q) (hc : carry q N = 1) :
    nextColumns q N 0 ≤ 10 := by
  have hBound := ha.2.2.1 0 ha.1
  have hLow : carry q 1 = q 0 / 10 := rfl
  have hEq := next_column_overflow_outer q N ha.1 hc
  omega

private theorem nongrowing_odd_boundary (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q) (hc : carry q N = 0)
    (hOdd : nextColumns q N 0 % 2 = 1) :
    carry q 1 = 0 ∧ carry q (N - 1) = 1 ∧
      nextColumns q N 0 = 2 * q 0 + 1 := by
  have hBack := carry_bounded q N ha.2.2.1 (N - 1) (Nat.sub_le N 1)
  have hHigh := (folded_carry_transition q N 0 ha.1 ha.2.2.2.1).2
  simp only [Nat.sub_zero, hc] at hHigh
  have hSmall : q 0 < 10 := by omega
  have hLow : carry q 1 = 0 := by simp only [carry, Nat.add_zero, Nat.div_eq_of_lt hSmall]
  have hEq := next_column_no_overflow q N 0 ha.1 ha.2.2.2.1 hc
  simp only [Nat.zero_add, Nat.sub_zero, hLow, hc,
    show carry q 0 = 0 from rfl] at hEq
  exact ⟨hLow, by omega, by omega⟩

private theorem nongrowing_odd_second_equation (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q) (hN : 2 ≤ N) (hc : carry q N = 0)
    (hOdd : nextColumns q N 0 % 2 = 1) :
    nextColumns q N 1 + 10 * (q 1 / 10 + 1) =
      2 * q 1 + carry q (N - 2) := by
  obtain ⟨hLow, hBack, _⟩ := nongrowing_odd_boundary q N ha hc hOdd
  have hLow2 : carry q 2 = q 1 / 10 := by rw [carry, hLow, Nat.add_zero]
  have hEq := next_column_no_overflow q N 1 (by omega) ha.2.2.2.1 hc
  simpa only [hLow2, hLow, hBack, Nat.add_zero,
    show N - 1 - 1 = N - 2 by omega] using hEq

private theorem scalar_second_le_seventeen (x y b : Nat)
    (hx : x ≤ 18) (hb : b ≤ 1)
    (he : y + 10 * (x / 10 + 1) = 2 * x + b) : y ≤ 17 := by omega

private theorem scalar_second_le_fifteen (x y b : Nat)
    (hx : x ≤ 17) (hb : b ≤ 1)
    (he : y + 10 * (x / 10 + 1) = 2 * x + b) : y ≤ 15 := by omega

/-- No one-step physical output with outer coefficient5 can have second18.
The source width is at least2; its whole admissibility is retained. -/
theorem physical_head_five_second_le_seventeen (q : Nat → Nat) (N : Nat)
    (ha : Admissible N q) (hN : 2 ≤ N)
    (hHead : nextColumns q N 0 = 5) : nextColumns q N 1 ≤ 17 := by
  have hBit := carry_bounded q N ha.2.2.1 N (Nat.le_refl N)
  by_cases hc : carry q N = 0
  · have hOdd : nextColumns q N 0 % 2 = 1 := by rw [hHead]
    have hEq := nongrowing_odd_second_equation q N ha hN hc hOdd
    exact scalar_second_le_seventeen (q 1) (nextColumns q N 1)
      (carry q (N - 2)) (ha.2.2.1 1 (by omega))
      (carry_bounded q N ha.2.2.1 (N - 2) (Nat.sub_le N 2)) hEq
  · have hc1 : carry q N = 1 := by omega
    have hEq := next_column_overflow_outer q N ha.1 hc1
    have hLow : carry q 1 = q 0 / 10 := rfl
    have hQ0Bound := ha.2.2.1 0 ha.1
    have hBack := carry_bounded q N ha.2.2.1 (N - 1) (Nat.sub_le N 1)
    have hHigh := (folded_carry_transition q N 0 ha.1 ha.2.2.2.1).2
    simp only [Nat.sub_zero, hc1] at hHigh
    have hQ0 : q 0 = 14 := by omega
    have hDelay := folded_delay_update q N 0 ha.1 ha.2.2.2.1
    simp only [Nat.zero_add, Nat.sub_zero, hQ0] at hDelay
    have hDelayBound : extended q N (N - 1) ≤ 5 := by omega
    have hEmission := folded_emission_overflow q N 1 (by omega) hc1
    have hMod : (q 1 + carry q 1) % 10 < 10 := Nat.mod_lt _ (by decide)
    omega

private theorem actual_predecessor (n t L : Nat) (d : Nat → Nat)
    (hn : 0 < n) (ht : 1 ≤ t) (hd : Canonical (orbit n t) d L) :
    ∃ e N, Canonical (orbit n (t - 1)) e N ∧
      nextWidth (columnSum e N) N = L ∧
      ∀ i, i < L → nextColumns (columnSum e N) N i = columnSum d L i := by
  obtain ⟨e, N, he⟩ := canonical_exists (orbit n (t - 1)) (orbit_positive n hn _)
  obtain ⟨f, hf, hrep⟩ := representation_next (orbit n (t - 1)) e
    (columnSum e N) N he (fun _ _ => rfl)
  have hTime : step (orbit n (t - 1)) = orbit n t := by
    change orbit n (t - 1 + 1) = orbit n t
    rw [show t - 1 + 1 = t by omega]
  rw [hTime] at hf
  obtain ⟨hWidth, hSame⟩ := DecimalPrefixObstruction.canonical_columns_agree
    (orbit n t) f d (nextWidth (columnSum e N) N) L hf hd
  refine ⟨e, N, he, hWidth, ?_⟩
  intro i hi
  exact (hrep i (by omega)).symm.trans (hSame i (by omega))

private theorem numeric_after_one_head_five_second_le_seventeen
    (n t L : Nat) (d : Nat → Nat)
    (hn : 0 < n) (ht : 1 ≤ t) (hL : 3 ≤ L)
    (hd : Canonical (orbit n t) d L) (hHead : columnSum d L 0 = 5) :
    columnSum d L 1 ≤ 17 := by
  obtain ⟨e, N, he, hWidth, hMap⟩ := actual_predecessor n t L d hn ht hd
  let q := columnSum e N
  have ha : Admissible N q := NormalizationBridge.canonical_admissible _ _ _ he
  have hN : 2 ≤ N := by
    unfold nextWidth at hWidth
    split at hWidth <;> omega
  have hRaw : nextColumns q N 0 = 5 := (hMap 0 (by omega)).trans hHead
  have hBound := physical_head_five_second_le_seventeen q N ha hN hRaw
  rw [hMap 1 (by omega)] at hBound
  exact hBound

/-- At actual age at least2, an outer11 word has second coefficient at
most15. This is a universal positive-input bound, not a first-hit claim. -/
theorem numeric_after_two_head_eleven_second_le_fifteen
    (n t L : Nat) (d : Nat → Nat)
    (hn : 0 < n) (ht : 2 ≤ t) (hL : 3 ≤ L)
    (hd : Canonical (orbit n t) d L) (hHead : columnSum d L 0 = 11) :
    columnSum d L 1 ≤ 15 := by
  obtain ⟨e, N, he, hWidth, hMap⟩ := actual_predecessor n t L d hn (by omega) hd
  let q := columnSum e N
  have ha : Admissible N q := NormalizationBridge.canonical_admissible _ _ _ he
  have hRaw : nextColumns q N 0 = 11 := (hMap 0 (by omega)).trans hHead
  have hBit := carry_bounded q N ha.2.2.1 N (Nat.le_refl N)
  have hc : carry q N = 0 := by
    by_cases hZero : carry q N = 0
    · exact hZero
    · have hOne : carry q N = 1 := by omega
      have hBound := growing_outer_le_ten q N ha hOne
      omega
  change nextWidth q N = L at hWidth
  have hNL : N = L := by simpa only [nextWidth, hc, if_true] using hWidth
  have hN : 3 ≤ N := by omega
  have hOdd : nextColumns q N 0 % 2 = 1 := by rw [hRaw]
  have hBoundary := nongrowing_odd_boundary q N ha hc hOdd
  have hQ0 : q 0 = 5 := by omega
  have hQ1 : q 1 ≤ 17 := numeric_after_one_head_five_second_le_seventeen
    n (t - 1) N e hn (by omega) hN he hQ0
  have hEq := nongrowing_odd_second_equation q N ha (by omega) hc hOdd
  have hBound := scalar_second_le_fifteen (q 1) (nextColumns q N 1)
    (carry q (N - 2)) hQ1
    (carry_bounded q N ha.2.2.1 (N - 2) (Nat.sub_le N 2)) hEq
  rw [hMap 1 (by omega)] at hBound
  exact hBound

/-- The literal196 earlier100 arm has only source seconds7 or8. The
complete previously checked map and correlated profile remain in the result. -/
theorem actual196100_source_second_seven_or_eight
    (T L W : Nat) (p g : Nat → Nat)
    (hT : 8 ≤ T)
    (hp : Canonical (orbit 196 (T - 6)) p L)
    (hg : Canonical (orbit 196 (T - 3)) g W)
    (hL : 3 ≤ L) (hu0 : columnSum p L 0 = 11)
    (hcU : carry (columnSum p L) L = 1)
    (hcV : carry (nextColumns (columnSum p L) L) (L + 1) = 0)
    (hcR : carry (nextColumns (nextColumns (columnSum p L) L) (L + 1)) (L + 1) = 0)
    (hG : columnSum g W 0 = 10 ∨ columnSum g W 0 = 11) :
    let u := columnSum p L
    let v := nextColumns u L
    let r := nextColumns v (L + 1)
    W = L + 1 ∧
    (∀ i, i < W → (iterPairs u L 3).2 i = columnSum g W i) ∧
    (u 1 = 7 ∨ u 1 = 8) ∧
    v 0 = 2 ∧ r 0 = 5 ∧ carry v L = 1 ∧
    SecondProfiles (u 1) (v 1) (r 1) (columnSum g W 0) (columnSum g W 1)
      (carry u (L - 1)) (carry v (L - 1)) (carry r (L - 1)) := by
  obtain ⟨hWidth, hMap, hv0, hr0, hBack, hProfile⟩ :=
    actual196100_second_profiles T L W p g (by omega) hp hg (by omega)
      hu0 hcU hcV hcR hG
  have hBound := numeric_after_two_head_eleven_second_le_fifteen
    196 (T - 6) L p (by decide) (by omega) hL hp hu0
  have hSecond : columnSum p L 1 = 7 ∨ columnSum p L 1 = 8 := by
    unfold SecondProfiles at hProfile
    omega
  exact ⟨hWidth, hMap, hSecond, hv0, hr0, hBack, hProfile⟩

#print axioms physical_head_five_second_le_seventeen
#print axioms numeric_after_two_head_eleven_second_le_fifteen
#print axioms actual196100_source_second_seven_or_eight

end P196.Direct196Nongrowth.Earlier100AgePruning
