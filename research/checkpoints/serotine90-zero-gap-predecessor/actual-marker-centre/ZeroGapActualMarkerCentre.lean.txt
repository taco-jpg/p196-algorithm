import P196.Actual196NongrowthAdjacency.ZeroGapMarkerCentre

/-! Actual first-marker centre transport using the previously accepted
generic mod-11 obstruction. Proposed reuse variant; no new modular or
absorption proof is included. -/
namespace P196.Actual196NongrowthAdjacency.ZeroGapActualMarkerCentre

open DecimalDigits FoldedDecimal Lychrel196

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

private theorem reflected_marker_before
    (L j : Nat) (hj : j < L) (hnot : ¬ 2*j+1 ≤ L) :
    L-1-j < j := by
  omega

private theorem prefix_digit_at_least_nine (i : Nat) :
    9 ≤ (if i = 2 then 10 else 9) := by
  by_cases hi : i = 2
  · simpa only [if_pos hi] using (by decide : (9 : Nat) ≤ 10)
  · simpa only [if_neg hi] using (Nat.le_refl 9)

private theorem small_below_nine (x : Nat) (hx : x ≤ 8) (h9 : 9 ≤ x) :
    False := by
  omega

private theorem first_small_marker_left
    (q : Nat → Nat) (L j : Nat)
    (hs : ∀ i, i < L → q i = q (L-1-i))
    (hj : j < L)
    (hp : ∀ i, i < j → q i = if i = 2 then 10 else 9)
    (hx : q j ≤ 8) :
    2*j+1 ≤ L := by
  by_cases hleft : 2*j+1 ≤ L
  · exact hleft
  · have hr : L-1-j < j := reflected_marker_before L j hj hleft
    have hsym := hs j hj
    have h9 : 9 ≤ q j := by
      rw [hsym, hp (L-1-j) hr]
      exact prefix_digit_at_least_nine _
    exact False.elim (small_below_nine (q j) hx h9)

private theorem marker_left_implies_old_width
    (L j : Nat) (hj : 4 ≤ j) (hleft : 2*j+1 ≤ L) :
    j < L-4 := by
  omega

private theorem prefix_heads
    (q : Nat → Nat) (j : Nat) (hj : 4 ≤ j)
    (hp : ∀ i, i < j → q i = if i = 2 then 10 else 9) :
    q 0 = 9 ∧ q 1 = 9 ∧ q 2 = 10 ∧ q 3 = 9 ∧
      ∀ i, 4 ≤ i → i < j → q i = 9 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simpa using hp 0 (Nat.lt_of_lt_of_le (by decide : (0 : Nat) < 4) hj)
  · simpa using hp 1 (Nat.lt_of_lt_of_le (by decide : (1 : Nat) < 4) hj)
  · simpa using hp 2 (Nat.lt_of_lt_of_le (by decide : (2 : Nat) < 4) hj)
  · simpa using hp 3 (Nat.lt_of_lt_of_le (by decide : (3 : Nat) < 4) hj)
  · intro i hi hij
    have hi2 : i ≠ 2 :=
      Nat.ne_of_gt (Nat.lt_of_lt_of_le (by decide : (2 : Nat) < 4) hi)
    simpa only [if_neg hi2] using hp i hij

private theorem five_next_six (t : Nat) (ht : 5 ≤ t) : 6 ≤ t+1 := by
  omega

/-- The finite paired value is the NEXT ordinary iterate. Consequently
the accepted six-step absorption applies already at source time t>=5. -/
theorem actual_first_marker_strict_centre
    (n t L j : Nat) (d q : Nat → Nat)
    (hn : 0 < n) (ht : 5 ≤ t)
    (hc : Canonical (orbit n t) d L)
    (hrep : ∀ i, i < L → columnSum d L i = q i)
    (hj : 4 ≤ j) (hjL : j < L)
    (hp : ∀ i, i < j → q i = if i = 2 then 10 else 9)
    (hx : q j ≤ 8) :
    2*j+2 ≤ L := by
  have ha : Admissible L q :=
    NormalizationBridge.admissible_congr L (columnSum d L) q
      (NormalizationBridge.canonical_admissible (orbit n t) d L hc) hrep
  have hleft : 2*j+1 ≤ L :=
    first_small_marker_left q L j ha.2.2.2.1 hjL hp hx
  have hfar : j < L-4 := marker_left_implies_old_width L j hj hleft
  have hzero : value q L%11 = 0 := by
    have hm := AstraModular.orbit_mod11_eq_zero_of_six_le n (t+1) hn
      (five_next_six t ht)
    change step (orbit n t)%11 = 0 at hm
    rw [step_eq_word_value (orbit n t) d q L hc hrep] at hm
    exact hm
  obtain ⟨h0, h1, h2, h3, hnines⟩ := prefix_heads q j hj hp
  exact ZeroGapMarkerCentre.first_low_marker_before_centre q L j ha hj hfar
    h0 h1 h2 h3 hx hnines (Nat.dvd_of_mod_eq_zero hzero)


#print axioms actual_first_marker_strict_centre

end P196.Actual196NongrowthAdjacency.ZeroGapActualMarkerCentre
