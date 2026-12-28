import P196.Direct196Nongrowth.TenNinePairInterruption

/-! SOURCE_ONLY_UNCOMPILED. Exclude the exceptional output-crop terminal carry at either retained return position using only the original E guard at j. -/
namespace P196.Direct196Nongrowth.TenSmallReturnClockSafe

open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization
open P196.Direct196Nongrowth.TenNinePairInterruption
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem ten_small_return_eight_reflection_zero
    (u : Nat → Nat) (L j z : Nat) (hu : Admissible L u)
    (hRoom : 0 < j ∧ j + 2 < L)
    (hcU : carry u L = 0) (hcV : carry (V u L) L = 0)
    (hcR : carry (R u L) L = 0) (hQGrow : carry (Q u L) L = 1)
    (hTen : u j = 10) (hULow : carry u j = 1)
    (hUAfter : backCarry u L (j + 1) = 0)
    (hVLow : carry (V u L) j = 0) (hRLow : carry (R u L) j = 0)
    (hQLow : carry (Q u L) j = 0)
    (hQPrevious : Q u L (j - 1) =
      2 * backCarry (V u L) L j + backCarry (R u L) L j)
    (hQPreviousBack : backCarry (Q u L) L (j - 1) = 0)
    (hSeven : E u L j = 7 → backCarry (E u L) (L + 1) (j + 1) = 0)
    (hChoice : z = j + 1 ∨ (z = j + 2 ∧ u (j + 1) = 9))
    (hEight : u z = 8) :
    backCarry u L (z + 1) = 0 := by
  let v := nextColumns u L
  let r := nextColumns v L
  let q := nextColumns r L
  let e := nextColumns q L
  change carry v L = 0 at hcV
  change carry r L = 0 at hcR
  change carry q L = 1 at hQGrow
  change carry v j = 0 at hVLow
  change carry r j = 0 at hRLow
  change carry q j = 0 at hQLow
  change q (j - 1) = 2 * backCarry v L j + backCarry r L j at hQPrevious
  change backCarry q L (j - 1) = 0 at hQPreviousBack
  change e j = 7 → backCarry e (L + 1) (j + 1) = 0 at hSeven
  have hv : Admissible L v := by
    simpa only [v, nextWidth, hcU, if_true] using
      NormalizationBridge.admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [r, nextWidth, hcV, if_true] using
      NormalizationBridge.admissible_next v L hv
  have hq : Admissible L q := by
    simpa only [q, nextWidth, hcR, if_true] using
      NormalizationBridge.admissible_next r L hr
  have he : Admissible (L + 1) e := by
    simpa only [e, nextWidth, hQGrow, Nat.one_ne_zero, if_false] using
      NormalizationBridge.admissible_next q L hq
  have hBit (x : Nat → Nat) (hx : Admissible L x) (k : Nat) :
      backCarry x L k ≤ 1 :=
    carry_bounded x L hx.2.2.1 (L - k) (Nat.sub_le _ _)
  have hNineBack (x : Nat → Nat) (hx : Admissible L x) (k : Nat)
      (hk : k < L) (hValue : x k = 9) :
      backCarry x L (k + 1) = backCarry x L k := by
    have hEq := back_column_equation x L k hx.2.2.2.1 hk
    have hOutput := output_bounded x (L - 1 - k)
    change backOutput x L k ≤ 9 at hOutput
    have hNextBit := hBit x hx (k + 1)
    rw [hValue] at hEq
    omega
  have hSmallBack (x : Nat → Nat) (hx : Admissible L x) (k : Nat)
      (hk : k < L) (hValue : x k ≤ 8) : backCarry x L k = 0 := by
    have hEq := back_column_equation x L k hx.2.2.2.1 hk
    have hNextBit := hBit x hx (k + 1)
    omega
  have hLargeBack (x : Nat → Nat) (hx : Admissible L x) (k : Nat)
      (hk : k < L) (hValue : 10 ≤ x k) : backCarry x L k = 1 := by
    have hEq := back_column_equation x L k hx.2.2.2.1 hk
    have hOutput := output_bounded x (L - 1 - k)
    change backOutput x L k ≤ 9 at hOutput
    have hCurrentBit := hBit x hx k
    omega
  have hEmit (x : Nat → Nat) (hx : Admissible L x) (hc : carry x L = 0)
      (k : Nat) (hk : k < L) :
      nextColumns x L k = (x k + carry x k) % 10 +
        (x k + backCarry x L (k + 1)) % 10 := by
    have h := folded_emission_no_overflow x L k hk hx.2.2.2.1 hc
    have hIndex : L - 1 - k = L - (k + 1) := by omega
    simpa only [backCarry, hIndex] using h
  have hGrowing (k : Nat) (hk0 : 0 < k) (hk : k < L) :
      e k + 10 * (carry q (k + 1) + backCarry q L (k - 1)) =
        q k + q (k - 1) + carry q k + backCarry q L k := by
    have h := next_column_overflow_interior q L k hk0 hk hq.2.2.2.1 hQGrow
    have hIndex : L - k + 1 = L - (k - 1) := by omega
    rw [hIndex] at h
    exact h
  have hULow1 : carry u (j + 1) = 1 := by
    change (u j + carry u j) / 10 = 1
    rw [hTen, hULow]
    rfl
  have hV0 : v j = 1 := by
    have h := hEmit u hu hcU j (by omega)
    rw [hTen, hULow, hUAfter] at h
    exact h
  have hVLow1 : carry v (j + 1) = 0 := by
    change (v j + carry v j) / 10 = 0
    rw [hV0, hVLow]
    rfl
  have hVB := hBit v hv (j + 1)
  have hRB := hBit r hr (j + 1)
  have hR0 : r j = 2 + backCarry v L (j + 1) := by
    have h := hEmit v hv hcV j (by omega)
    rw [hV0, hVLow] at h
    omega
  have hRLow1 : carry r (j + 1) = 0 := by
    change (r j + carry r j) / 10 = 0
    rw [hRLow]
    omega
  have hVBack0 : backCarry v L j = 0 :=
    hSmallBack v hv j (by omega) (by omega)
  have hRBack0 : backCarry r L j = 0 :=
    hSmallBack r hr j (by omega) (by omega)
  have hQPrev : q (j - 1) = 0 := by omega
  have hQ0 : q j = 4 + 2 * backCarry v L (j + 1) +
      backCarry r L (j + 1) := by
    have h := hEmit r hr hcR j (by omega)
    rw [hRLow] at h
    omega
  have hQBack0 : backCarry q L j = 0 :=
    hSmallBack q hq j (by omega) (by omega)
  have hQLow1 : carry q (j + 1) = 0 := by
    change (q j + carry q j) / 10 = 0
    rw [hQLow]
    omega
  have hE0 : e j = q j := by
    have h := hGrowing j hRoom.1 (by omega)
    rw [hQLow1, hQPreviousBack, hQPrev, hQLow, hQBack0] at h
    omega
  apply Classical.byContradiction
  intro hNotZero
  have hAfterBound := hBit u hu (z + 1)
  have hAfterOne : backCarry u L (z + 1) = 1 := by omega
  have hVCases : v (j + 1) = 18 ∨
      (v (j + 1) = 9 ∧ v (j + 2) = 18) := by
    rcases hChoice with hNow | ⟨hLater, hNine⟩
    · subst z
      have h := hEmit u hu hcU (j + 1) (by omega)
      change v (j + 1) = (u (j + 1) + carry u (j + 1)) % 10 +
        (u (j + 1) + backCarry u L (j + 2)) % 10 at h
      rw [hEight, hULow1, hAfterOne] at h
      exact Or.inl h
    · subst z
      have hULow2 : carry u (j + 2) = 1 := by
        change (u (j + 1) + carry u (j + 1)) / 10 = 1
        rw [hNine, hULow1]
        rfl
      have hUBack2 : backCarry u L (j + 2) = 0 :=
        (hNineBack u hu (j + 1) (by omega) hNine).trans hUAfter
      have hV1 : v (j + 1) = 9 := by
        have h := hEmit u hu hcU (j + 1) (by omega)
        change v (j + 1) = (u (j + 1) + carry u (j + 1)) % 10 +
          (u (j + 1) + backCarry u L (j + 2)) % 10 at h
        rw [hNine, hULow1, hUBack2] at h
        exact h
      have hV2 : v (j + 2) = 18 := by
        have h := hEmit u hu hcU (j + 2) (by omega)
        change v (j + 2) = (u (j + 2) + carry u (j + 2)) % 10 +
          (u (j + 2) + backCarry u L (j + 3)) % 10 at h
        rw [hEight, hULow2, hAfterOne] at h
        exact h
      exact Or.inr ⟨hV1, hV2⟩
  have hGuardContradiction (hESeven : e j = 7)
      (hELarge : 10 ≤ e (j + 1)) : False := by
    have hEBack := hSeven hESeven
    have hEReflect := back_column_equation e (L + 1) (j + 1)
      he.2.2.2.1 (by omega)
    have hOutput := output_bounded e (L + 1 - 1 - (j + 1))
    change backOutput e (L + 1) (j + 1) ≤ 9 at hOutput
    omega
  rcases hVCases with hV18 | ⟨hV9, hV18⟩
  · have hVBOne : backCarry v L (j + 1) = 1 :=
      hLargeBack v hv (j + 1) (by omega) (by omega)
    have hVAfter := hBit v hv (j + 2)
    have hR1 : r (j + 1) = 16 + backCarry v L (j + 2) := by
      have h := hEmit v hv hcV (j + 1) (by omega)
      change r (j + 1) = (v (j + 1) + carry v (j + 1)) % 10 +
        (v (j + 1) + backCarry v L (j + 2)) % 10 at h
      rw [hV18, hVLow1] at h
      omega
    have hRBOne : backCarry r L (j + 1) = 1 :=
      hLargeBack r hr (j + 1) (by omega) (by omega)
    have hQ7 : q j = 7 := by omega
    have hRAfter := hBit r hr (j + 2)
    have hQ1 : 12 ≤ q (j + 1) ∧ q (j + 1) ≤ 15 := by
      have h := hEmit r hr hcR (j + 1) (by omega)
      change q (j + 1) = (r (j + 1) + carry r (j + 1)) % 10 +
        (r (j + 1) + backCarry r L (j + 2)) % 10 at h
      rw [hR1, hRLow1] at h
      omega
    have hQBOne : backCarry q L (j + 1) = 1 :=
      hLargeBack q hq (j + 1) (by omega) (by omega)
    have hQLow2 : carry q (j + 2) = 1 := by
      change (q (j + 1) + carry q (j + 1)) / 10 = 1
      rw [hQLow1]
      omega
    have h := hGrowing (j + 1) (by omega) (by omega)
    change e (j + 1) + 10 * (carry q (j + 2) + backCarry q L j) =
      q (j + 1) + q j + carry q (j + 1) + backCarry q L (j + 1) at h
    have hELarge : 10 ≤ e (j + 1) := by omega
    exact hGuardContradiction (by omega) hELarge
  · have hVLow2 : carry v (j + 2) = 0 := by
      change (v (j + 1) + carry v (j + 1)) / 10 = 0
      rw [hV9, hVLow1]
      rfl
    have hVBTwo : backCarry v L (j + 2) = 1 :=
      hLargeBack v hv (j + 2) (by omega) (by omega)
    have hVBOne : backCarry v L (j + 1) = 1 :=
      (hNineBack v hv (j + 1) (by omega) hV9).symm.trans hVBTwo
    have hR9 : r (j + 1) = 9 := by
      have h := hEmit v hv hcV (j + 1) (by omega)
      change r (j + 1) = (v (j + 1) + carry v (j + 1)) % 10 +
        (v (j + 1) + backCarry v L (j + 2)) % 10 at h
      rw [hV9, hVLow1, hVBTwo] at h
      exact h
    have hVAfter := hBit v hv (j + 3)
    have hR2 : 16 ≤ r (j + 2) := by
      have h := hEmit v hv hcV (j + 2) (by omega)
      change r (j + 2) = (v (j + 2) + carry v (j + 2)) % 10 +
        (v (j + 2) + backCarry v L (j + 3)) % 10 at h
      rw [hV18, hVLow2] at h
      omega
    have hRBTwo : backCarry r L (j + 2) = 1 :=
      hLargeBack r hr (j + 2) (by omega) (by omega)
    have hRBOne : backCarry r L (j + 1) = 1 :=
      (hNineBack r hr (j + 1) (by omega) hR9).symm.trans hRBTwo
    have hQ7 : q j = 7 := by omega
    have hQ9 : q (j + 1) = 9 := by
      have h := hEmit r hr hcR (j + 1) (by omega)
      change q (j + 1) = (r (j + 1) + carry r (j + 1)) % 10 +
        (r (j + 1) + backCarry r L (j + 2)) % 10 at h
      rw [hR9, hRLow1, hRBTwo] at h
      exact h
    have hQLow2 : carry q (j + 2) = 0 := by
      change (q (j + 1) + carry q (j + 1)) / 10 = 0
      rw [hQ9, hQLow1]
      rfl
    have h := hGrowing (j + 1) (by omega) (by omega)
    change e (j + 1) + 10 * (carry q (j + 2) + backCarry q L j) =
      q (j + 1) + q j + carry q (j + 1) + backCarry q L (j + 1) at h
    have hELarge : 10 ≤ e (j + 1) := by omega
    exact hGuardContradiction (by omega) hELarge

#print axioms ten_small_return_eight_reflection_zero

end P196.Direct196Nongrowth.TenSmallReturnClockSafe
