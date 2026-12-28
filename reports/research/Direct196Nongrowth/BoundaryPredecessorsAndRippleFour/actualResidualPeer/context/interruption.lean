import P196.Foundations.LychrelDigitSums

/-! SOURCE_ONLY_UNCOMPILED. Uniform interruption of two consecutive nines after the retained output10 exit. Both reflected phases are split only inside the contradiction; the small-return endpoint retains both possible return positions. -/
namespace P196.Direct196Nongrowth.TenNinePairInterruption

open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev V (u : Nat → Nat) (L : Nat) : Nat → Nat := nextColumns u L
abbrev R (u : Nat → Nat) (L : Nat) : Nat → Nat := nextColumns (V u L) L
abbrev Q (u : Nat → Nat) (L : Nat) : Nat → Nat := nextColumns (R u L) L
abbrev E (u : Nat → Nat) (L : Nat) : Nat → Nat := nextColumns (Q u L) L

def SmallReturn (u : Nat → Nat) (L j : Nat) : Prop :=
  carry u (j + 1) = 1 ∧ backCarry u L (j + 1) = 0 ∧
  ((u (j + 1) ≤ 8 ∧ carry u (j + 2) = 0) ∨
    (u (j + 1) = 9 ∧ carry u (j + 2) = 1 ∧
      backCarry u L (j + 2) = 0 ∧ u (j + 2) ≤ 8 ∧
      carry u (j + 3) = 0))

theorem ten_two_nines_impossible
    (u : Nat → Nat) (L j : Nat) (hu : Admissible L u)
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
    (hNotThirteen : E u L (j + 1) ≠ 13)
    (hNotEighteen : E u L (j + 2) ≠ 18)
    (hNextNine : u (j + 1) = 9) (hAfterNine : u (j + 2) = 9) : False := by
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
  change e (j + 1) ≠ 13 at hNotThirteen
  change e (j + 2) ≠ 18 at hNotEighteen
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
  have hULow2 : carry u (j + 2) = 1 := by
    change (u (j + 1) + carry u (j + 1)) / 10 = 1
    rw [hNextNine, hULow1]
    rfl
  have hUBack2 : backCarry u L (j + 2) = 0 :=
    (hNineBack u hu (j + 1) (by omega) hNextNine).trans hUAfter
  have hUBack3 : backCarry u L (j + 3) = 0 :=
    (hNineBack u hu (j + 2) (by omega) hAfterNine).trans hUBack2
  have hV0 : v j = 1 := by
    have h := hEmit u hu hcU j (by omega)
    rw [hTen, hULow, hUAfter] at h
    exact h
  have hV1 : v (j + 1) = 9 := by
    have h := hEmit u hu hcU (j + 1) (by omega)
    change v (j + 1) = (u (j + 1) + carry u (j + 1)) % 10 +
      (u (j + 1) + backCarry u L (j + 2)) % 10 at h
    rw [hNextNine, hULow1, hUBack2] at h
    exact h
  have hV2 : v (j + 2) = 9 := by
    have h := hEmit u hu hcU (j + 2) (by omega)
    change v (j + 2) = (u (j + 2) + carry u (j + 2)) % 10 +
      (u (j + 2) + backCarry u L (j + 3)) % 10 at h
    rw [hAfterNine, hULow2, hUBack3] at h
    exact h
  have hVLow1 : carry v (j + 1) = 0 := by
    change (v j + carry v j) / 10 = 0
    rw [hV0, hVLow]
    rfl
  have hVLow2 : carry v (j + 2) = 0 := by
    change (v (j + 1) + carry v (j + 1)) / 10 = 0
    rw [hV1, hVLow1]
    rfl
  have hVB12 := hNineBack v hv (j + 1) (by omega) hV1
  have hVB23 := hNineBack v hv (j + 2) (by omega) hV2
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
  have hR1 : r (j + 1) + 9 * backCarry v L (j + 1) = 18 := by
    have h := hEmit v hv hcV (j + 1) (by omega)
    change r (j + 1) = (v (j + 1) + carry v (j + 1)) % 10 +
      (v (j + 1) + backCarry v L (j + 2)) % 10 at h
    rw [hV1, hVLow1, hVB12] at h
    omega
  have hR2 : r (j + 2) + 9 * backCarry v L (j + 1) = 18 := by
    have h := hEmit v hv hcV (j + 2) (by omega)
    change r (j + 2) = (v (j + 2) + carry v (j + 2)) % 10 +
      (v (j + 2) + backCarry v L (j + 3)) % 10 at h
    rw [hV2, hVLow2, hVB23, hVB12] at h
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
  by_cases hVBZero : backCarry v L (j + 1) = 0
  · have hR18a : r (j + 1) = 18 := by omega
    have hR18b : r (j + 2) = 18 := by omega
    have hRB1 : backCarry r L (j + 1) = 1 :=
      hLargeBack r hr (j + 1) (by omega) (by omega)
    have hRB2 : backCarry r L (j + 2) = 1 :=
      hLargeBack r hr (j + 2) (by omega) (by omega)
    have hQ5 : q j = 5 := by omega
    have hQ17 : q (j + 1) = 17 := by
      have h := hEmit r hr hcR (j + 1) (by omega)
      change q (j + 1) = (r (j + 1) + carry r (j + 1)) % 10 +
        (r (j + 1) + backCarry r L (j + 2)) % 10 at h
      rw [hR18a, hRLow1, hRB2] at h
      exact h
    have hQB1 : backCarry q L (j + 1) = 1 :=
      hLargeBack q hq (j + 1) (by omega) (by omega)
    have hQLow2 : carry q (j + 2) = 1 := by
      change (q (j + 1) + carry q (j + 1)) / 10 = 1
      rw [hQ17, hQLow1]
      rfl
    have h := hGrowing (j + 1) (by omega) (by omega)
    change e (j + 1) + 10 * (carry q (j + 2) + backCarry q L j) =
      q (j + 1) + q j + carry q (j + 1) + backCarry q L (j + 1) at h
    have hE13 : e (j + 1) = 13 := by omega
    exact hNotThirteen hE13
  · have hVBOne : backCarry v L (j + 1) = 1 := by omega
    have hR9a : r (j + 1) = 9 := by omega
    have hR9b : r (j + 2) = 9 := by omega
    have hRB12 := hNineBack r hr (j + 1) (by omega) hR9a
    have hRB23 := hNineBack r hr (j + 2) (by omega) hR9b
    have hRLow2 : carry r (j + 2) = 0 := by
      change (r (j + 1) + carry r (j + 1)) / 10 = 0
      rw [hR9a, hRLow1]
      rfl
    by_cases hRBZero : backCarry r L (j + 1) = 0
    · have hQ18a : q (j + 1) = 18 := by
        have h := hEmit r hr hcR (j + 1) (by omega)
        change q (j + 1) = (r (j + 1) + carry r (j + 1)) % 10 +
          (r (j + 1) + backCarry r L (j + 2)) % 10 at h
        rw [hR9a, hRLow1, hRB12, hRBZero] at h
        exact h
      have hQ18b : q (j + 2) = 18 := by
        have h := hEmit r hr hcR (j + 2) (by omega)
        change q (j + 2) = (r (j + 2) + carry r (j + 2)) % 10 +
          (r (j + 2) + backCarry r L (j + 3)) % 10 at h
        rw [hR9b, hRLow2, hRB23, hRB12, hRBZero] at h
        exact h
      have hQB1 : backCarry q L (j + 1) = 1 :=
        hLargeBack q hq (j + 1) (by omega) (by omega)
      have hQB2 : backCarry q L (j + 2) = 1 :=
        hLargeBack q hq (j + 2) (by omega) (by omega)
      have hQLow2 : carry q (j + 2) = 1 := by
        change (q (j + 1) + carry q (j + 1)) / 10 = 1
        rw [hQ18a, hQLow1]
        rfl
      have hQLow3 : carry q (j + 3) = 1 := by
        change (q (j + 2) + carry q (j + 2)) / 10 = 1
        rw [hQ18b, hQLow2]
        rfl
      have h := hGrowing (j + 2) (by omega) (by omega)
      change e (j + 2) + 10 * (carry q (j + 3) + backCarry q L (j + 1)) =
        q (j + 2) + q (j + 1) + carry q (j + 2) + backCarry q L (j + 2) at h
      have hE18 : e (j + 2) = 18 := by omega
      exact hNotEighteen hE18
    · have hRBOne : backCarry r L (j + 1) = 1 := by omega
      have hQ7 : q j = 7 := by omega
      have hQ9 : q (j + 1) = 9 := by
        have h := hEmit r hr hcR (j + 1) (by omega)
        change q (j + 1) = (r (j + 1) + carry r (j + 1)) % 10 +
          (r (j + 1) + backCarry r L (j + 2)) % 10 at h
        rw [hR9a, hRLow1, hRB12, hRBOne] at h
        exact h
      have hQLow2 : carry q (j + 2) = 0 := by
        change (q (j + 1) + carry q (j + 1)) / 10 = 0
        rw [hQ9, hQLow1]
        rfl
      have h := hGrowing (j + 1) (by omega) (by omega)
      change e (j + 1) + 10 * (carry q (j + 2) + backCarry q L j) =
        q (j + 1) + q j + carry q (j + 1) + backCarry q L (j + 1) at h
      have hELarge : 16 ≤ e (j + 1) := by omega
      have hESeven : e j = 7 := by omega
      have hEBack := hSeven hESeven
      have hEReflect := back_column_equation e (L + 1) (j + 1)
        he.2.2.2.1 (by omega)
      have hOutput := output_bounded e (L + 1 - 1 - (j + 1))
      change backOutput e (L + 1) (j + 1) ≤ 9 at hOutput
      omega

#print axioms ten_two_nines_impossible

theorem ten_first_exit_small_return
    (u : Nat → Nat) (L j : Nat) (hu : Admissible L u)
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
    (hNotThirteen : E u L (j + 1) ≠ 13)
    (hNotEighteen : E u L (j + 2) ≠ 18) :
    SmallReturn u L j := by
  have hLow1 : carry u (j + 1) = 1 := by
    change (u j + carry u j) / 10 = 1
    rw [hTen, hULow]
    rfl
  have hRef1 := back_column_equation u L (j + 1) hu.2.2.2.1 (by omega)
  have hOut1 := output_bounded u (L - 1 - (j + 1))
  change backOutput u L (j + 1) ≤ 9 at hOut1
  have hUpper1 : u (j + 1) ≤ 9 := by omega
  refine ⟨hLow1, hUAfter, ?_⟩
  by_cases hSmall : u (j + 1) ≤ 8
  · have hLow2 : carry u (j + 2) = 0 := by
      change (u (j + 1) + carry u (j + 1)) / 10 = 0
      rw [hLow1]
      omega
    exact Or.inl ⟨hSmall, hLow2⟩
  · have hNine : u (j + 1) = 9 := by omega
    have hBack2 : backCarry u L (j + 2) = 0 := by omega
    have hLow2 : carry u (j + 2) = 1 := by
      change (u (j + 1) + carry u (j + 1)) / 10 = 1
      rw [hNine, hLow1]
      rfl
    have hRef2 := back_column_equation u L (j + 2) hu.2.2.2.1 (by omega)
    have hOut2 := output_bounded u (L - 1 - (j + 2))
    change backOutput u L (j + 2) ≤ 9 at hOut2
    have hUpper2 : u (j + 2) ≤ 9 := by omega
    have hNotNine : u (j + 2) ≠ 9 := by
      intro hAfterNine
      exact ten_two_nines_impossible u L j hu hRoom hcU hcV hcR hQGrow
        hTen hULow hUAfter hVLow hRLow hQLow hQPrevious hQPreviousBack
        hSeven hNotThirteen hNotEighteen hNine hAfterNine
    have hSmall2 : u (j + 2) ≤ 8 := by omega
    have hLow3 : carry u (j + 3) = 0 := by
      change (u (j + 2) + carry u (j + 2)) / 10 = 0
      rw [hLow2]
      omega
    exact Or.inr ⟨hNine, hLow2, hBack2, hSmall2, hLow3⟩

#print axioms ten_first_exit_small_return

end P196.Direct196Nongrowth.TenNinePairInterruption
