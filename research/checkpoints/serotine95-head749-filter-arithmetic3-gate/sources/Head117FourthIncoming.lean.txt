import P196.Foundations.LychrelDigitSums

namespace P196.Actual196NongrowthAdjacency.Head117FourthIncoming
open DecimalDigits FoldedDecimal
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

/-- The fixed three-target boundary calculation. k and h are the
reflected incoming carries at L-2 and L-1 respectively. -/
private theorem scalar_boundary
    (x y k a h c p r : Nat)
    (hx0 : 0 < x) (hx : x ≤ 18) (hy : y ≤ 18) (hk : k ≤ 1)
    (ha : a = x / 10) (hh : h = (y + k) / 10)
    (hc : c = (x + h) / 10)
    (he0 : p = if c = 0 then x % 10 + (x + h) % 10 else x % 10 + 1)
    (he1 : r = if c = 0 then (y + a) % 10 + (y + k) % 10
                  else (y + a) % 10 + (x + h) % 10)
    (ht : (p = 1 ∧ r = 8) ∨ (p = 7 ∧ r = 4) ∨ (p = 7 ∧ r = 8)) :
    ((p = 1 ∧ r = 8) ∧ c = 1 ∧ x = 10 ∧
      ((y = 7 ∧ h = 0) ∨ (y = 16 ∧ h = 1))) ∨
    ((p = 7 ∧ r = 4) ∧ c = 0 ∧ x = 3 ∧ y = 12 ∧ k = 0 ∧ h = 1) ∨
    ((p = 7 ∧ r = 8) ∧
      ((c = 0 ∧ x = 3 ∧ y = 14 ∧ k = 0 ∧ h = 1) ∨
       (c = 1 ∧ x = 16 ∧ ((y = 1 ∧ h = 0) ∨ (y = 10 ∧ h = 1))))) := by
  have hh1 : h ≤ 1 := by omega
  have hc1 : c ≤ 1 := by omega
  by_cases hz : c = 0
  · simp only [hz, if_true] at he0 he1
    have hx9 : x ≤ 9 := by omega
    have ha0 : a = 0 := by omega
    have hp : p = 2 * x + h := by omega
    have hr : r = y % 10 + (y + k) % 10 := by omega
    rcases ht with ht | ht | ht
    · omega
    · have hx3 : x = 3 := by omega
      have hh' : h = 1 := by omega
      have hy12 : y = 12 ∧ k = 0 := by omega
      exact Or.inr (Or.inl ⟨ht, hz, hx3, hy12.1, hy12.2, hh'⟩)
    · have hx3 : x = 3 := by omega
      have hh' : h = 1 := by omega
      have hy14 : y = 14 ∧ k = 0 := by omega
      exact Or.inr (Or.inr ⟨ht, Or.inl ⟨hz, hx3, hy14.1, hy14.2, hh'⟩⟩)
  · have hcg : c = 1 := by omega
    simp only [hz, if_false] at he0 he1
    rcases ht with ht | ht | ht
    · have hx10 : x = 10 := by omega
      have ha1 : a = 1 := by omega
      have hcases : (y = 7 ∧ h = 0) ∨ (y = 16 ∧ h = 1) := by
        by_cases hh0 : h = 0
        · left
          omega
        · right
          omega
      exact Or.inl ⟨ht, hcg, hx10, hcases⟩
    · have hx16 : x = 16 := by omega
      have ha1 : a = 1 := by omega
      omega
    · have hx16 : x = 16 := by omega
      have ha1 : a = 1 := by omega
      have hcases : (y = 1 ∧ h = 0) ∨ (y = 10 ∧ h = 1) := by
        by_cases hh0 : h = 0
        · left
          omega
        · right
          omega
      exact Or.inr (Or.inr ⟨ht, Or.inr ⟨hcg, hx16, hcases⟩⟩)

/-- One genuine earlier physical edge into any of the three head117
matrix start heads. The width hypothesis is already supplied by the matrix:
3 ≤ S.width, not an added lower bound on the earlier history. The endpoint
does not import the as-yet unaccepted matrix object. -/
theorem head117_fourth_incoming_boundary
    (q : Nat → Nat) (L : Nat)
    (ha : Admissible L q) (hw : 3 ≤ nextWidth q L)
    (ht :
      (nextColumns q L 0 = 1 ∧ nextColumns q L 1 = 8) ∨
      (nextColumns q L 0 = 7 ∧ nextColumns q L 1 = 4) ∨
      (nextColumns q L 0 = 7 ∧ nextColumns q L 1 = 8)) :
    ((nextColumns q L 0 = 1 ∧ nextColumns q L 1 = 8) ∧
      carry q L = 1 ∧ q 0 = 10 ∧
      ((q 1 = 7 ∧ carry q (L - 1) = 0) ∨
       (q 1 = 16 ∧ carry q (L - 1) = 1))) ∨
    ((nextColumns q L 0 = 7 ∧ nextColumns q L 1 = 4) ∧
      carry q L = 0 ∧ q 0 = 3 ∧ q 1 = 12 ∧
      carry q (L - 2) = 0 ∧ carry q (L - 1) = 1) ∨
    ((nextColumns q L 0 = 7 ∧ nextColumns q L 1 = 8) ∧
      ((carry q L = 0 ∧ q 0 = 3 ∧ q 1 = 14 ∧
          carry q (L - 2) = 0 ∧ carry q (L - 1) = 1) ∨
       (carry q L = 1 ∧ q 0 = 16 ∧
          ((q 1 = 1 ∧ carry q (L - 1) = 0) ∨
           (q 1 = 10 ∧ carry q (L - 1) = 1))))) := by
  have hL : 2 ≤ L := by
    unfold nextWidth at hw
    split at hw <;> omega
  have hs := ha.2.2.2.1
  have hx := ha.2.2.1 0 ha.1
  have hy := ha.2.2.1 1 (by omega)
  have hk := carry_bounded q L ha.2.2.1 (L - 2) (by omega)
  have hb := carry_bounded q L ha.2.2.1 L (Nat.le_refl L)
  have hzero : carry q 0 = 0 := rfl
  have ha1 : carry q 1 = q 0 / 10 := by simp [carry]
  have hh : carry q (L - 1) = (q 1 + carry q (L - 2)) / 10 := by
    have e := (folded_carry_transition q L 1 (by omega) hs).2
    rw [show L - 1 - 1 = L - 2 by omega] at e
    exact e
  have hc : carry q L = (q 0 + carry q (L - 1)) / 10 := by
    simpa only [Nat.sub_zero] using (folded_carry_transition q L 0 ha.1 hs).2
  have he0 : nextColumns q L 0 =
      if carry q L = 0 then q 0 % 10 + (q 0 + carry q (L - 1)) % 10
      else q 0 % 10 + 1 := by
    by_cases hz : carry q L = 0
    · rw [if_pos hz]
      simpa only [hzero, Nat.add_zero, Nat.sub_zero] using
        folded_emission_no_overflow q L 0 ha.1 hs hz
    · rw [if_neg hz]
      have hg : carry q L = 1 := by omega
      have e := next_column_overflow_outer q L ha.1 hg
      omega
  have he1 : nextColumns q L 1 =
      if carry q L = 0 then (q 1 + carry q 1) % 10 + (q 1 + carry q (L - 2)) % 10
      else (q 1 + carry q 1) % 10 + (q 0 + carry q (L - 1)) % 10 := by
    by_cases hz : carry q L = 0
    · rw [if_pos hz]
      have e := folded_emission_no_overflow q L 1 (by omega) hs hz
      rw [show L - 1 - 1 = L - 2 by omega] at e
      exact e
    · rw [if_neg hz]
      have hg : carry q L = 1 := by omega
      have e := folded_emission_overflow q L 1 (by omega) hg
      have d := folded_delay_update q L 0 ha.1 hs
      simp only [Nat.zero_add, Nat.sub_zero] at d
      rw [d] at e
      exact e
  exact scalar_boundary (q 0) (q 1) (carry q (L - 2)) (carry q 1)
    (carry q (L - 1)) (carry q L) (nextColumns q L 0) (nextColumns q L 1)
    ha.2.1 hx hy hk ha1 hh hc he0 he1 ht

#print axioms head117_fourth_incoming_boundary
end P196.Actual196NongrowthAdjacency.Head117FourthIncoming
