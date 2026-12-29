import P196.Direct196Nongrowth.Earlier000NineFourthScalar

/-! SOURCE_ONLY_UNCOMPILED at first freeze.
Spatial transport on the SAME three flat rows U -> V -> R -> G.
The existing scalar classification is used at an arbitrary active index.
No clock, head, or actual predecessor is shifted. -/
namespace P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial
open DecimalDigits FoldedDecimal NormalizationBridge OverflowCarryNormalization
open P196.Direct196Nongrowth.Earlier000NineFourthScalar
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 400000

def NeutralFlatState (u : Nat → Nat) (L i : Nat) : Prop :=
  let v := nextColumns u L
  let r := nextColumns v L
  carry u i = 0 ∧ carry v i = 1 ∧ carry r i = 0 ∧
  carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 1

/-- The original fourth-profile equations hold at every active neutral-state index. -/
theorem neutral_flat_profile
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : NeutralFlatState u L i) :
    NeutralFlatState u L i ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     FourthNineProfiles (u i) (v i) (r i) (nextColumns r L i)
       (carry u (L - (i + 1))) (carry v (L - (i + 1)))
       (carry r (L - (i + 1)))) := by
  let v := nextColumns u L
  let r := nextColumns v L
  change carry v L = 0 at hcV
  change carry r L = 0 at hcR
  have hv : Admissible L v := by
    simpa only [nextWidth, hcU, if_true] using admissible_next u L hu
  have hr : Admissible L r := by
    simpa only [nextWidth, hcV, if_true] using admissible_next v L hv
  have hOld := hState
  change carry u i = 0 ∧ carry v i = 1 ∧ carry r i = 0 ∧
    carry u (L - i) = 1 ∧ carry v (L - i) = 0 ∧ carry r (L - i) = 1 at hState
  obtain ⟨hULow, hVLow, hRLow, hUBack, hVBack, hRBack⟩ := hState
  have hIndex : L - 1 - i = L - (i + 1) := by omega
  have hx := carry_bounded u L hu.2.2.1 (L - (i + 1)) (Nat.sub_le L (i + 1))
  have hy := carry_bounded v L hv.2.2.1 (L - (i + 1)) (Nat.sub_le L (i + 1))
  have hz := carry_bounded r L hr.2.2.1 (L - (i + 1)) (Nat.sub_le L (i + 1))
  have hU : 1 = (u i + carry u (L - (i + 1))) / 10 := by
    simpa only [hIndex, hUBack] using
      (folded_carry_transition u L i hi hu.2.2.2.1).2
  have hV : 0 = (v i + carry v (L - (i + 1))) / 10 := by
    simpa only [hIndex, hVBack] using
      (folded_carry_transition v L i hi hv.2.2.2.1).2
  have hR : 1 = (r i + carry r (L - (i + 1))) / 10 := by
    simpa only [hIndex, hRBack] using
      (folded_carry_transition r L i hi hr.2.2.2.1).2
  have hUNext : carry u (i + 1) = u i / 10 := by
    change (u i + carry u i) / 10 = u i / 10
    rw [hULow, Nat.add_zero]
  have hVNext : carry v (i + 1) = (v i + 1) / 10 := by
    change (v i + carry v i) / 10 = (v i + 1) / 10
    rw [hVLow]
  have hRNext : carry r (i + 1) = r i / 10 := by
    change (r i + carry r i) / 10 = r i / 10
    rw [hRLow, Nat.add_zero]
  have hEmitU := next_column_no_overflow u L i hi hu.2.2.2.1 hcU
  have hUV : v i + 10 * (u i / 10 + 1) =
      2 * u i + carry u (L - (i + 1)) := by
    change v i + 10 * (carry u (i + 1) + carry u (L - i)) =
      2 * u i + carry u i + carry u (L - 1 - i) at hEmitU
    simpa only [hUNext, hUBack, hULow, hIndex, Nat.add_zero] using hEmitU
  have hEmitV := next_column_no_overflow v L i hi hv.2.2.2.1 hcV
  have hVR : r i + 10 * ((v i + 1) / 10) =
      2 * v i + 1 + carry v (L - (i + 1)) := by
    change r i + 10 * (carry v (i + 1) + carry v (L - i)) =
      2 * v i + carry v i + carry v (L - 1 - i) at hEmitV
    simpa only [hVNext, hVBack, hVLow, hIndex, Nat.add_zero] using hEmitV
  have hEmitR := next_column_no_overflow r L i hi hr.2.2.2.1 hcR
  have hRG : nextColumns r L i + 10 * (r i / 10 + 1) =
      2 * r i + carry r (L - (i + 1)) := by
    simpa only [hRNext, hRBack, hRLow, hIndex, Nat.add_zero] using hEmitR
  exact ⟨hOld, hu.2.2.1 i hi, hx, hy, hz, hU, hV, hR, hUV, hVR, hRG⟩

/-- A source9 preserves the exact SAME-row state and emits9 in all three flat steps. -/
theorem neutral_flat_nine_step
    (u : Nat → Nat) (L i : Nat) (hu : Admissible L u) (hi : i < L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : NeutralFlatState u L i) (hNine : u i = 9) :
    NeutralFlatState u L i ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     v i = 9 ∧ r i = 9 ∧ nextColumns r L i = 9 ∧
       NeutralFlatState u L (i + 1)) := by
  let v := nextColumns u L
  let r := nextColumns v L
  have hP : FourthNineProfiles (u i) (v i) (r i) (nextColumns r L i)
      (carry u (L - (i + 1))) (carry v (L - (i + 1)))
      (carry r (L - (i + 1))) :=
    (neutral_flat_profile u L i hu hi hcU hcV hcR hState).2
  have hClass := fourth_nine_classification (u i) (v i) (r i)
    (nextColumns r L i) (carry u (L - (i + 1)))
    (carry v (L - (i + 1))) (carry r (L - (i + 1))) hP
  obtain ⟨hV9, hR9, hG9, hx, hy, hz⟩ := hClass.2.2 hNine
  have hULow : carry u i = 0 := hState.1
  have hVLow : carry v i = 1 := hState.2.1
  have hRLow : carry r i = 0 := hState.2.2.1
  have hUNext : carry u (i + 1) = 0 := by
    change (u i + carry u i) / 10 = 0
    rw [hNine, hULow]
  have hVNext : carry v (i + 1) = 1 := by
    change (v i + carry v i) / 10 = 1
    rw [hV9, hVLow]
  have hRNext : carry r (i + 1) = 0 := by
    change (r i + carry r i) / 10 = 0
    rw [hR9, hRLow]
  exact ⟨hState, hV9, hR9, hG9, hUNext, hVNext, hRNext, hx, hy, hz⟩

/-- An exact finite spatial9 interval retains the state at its right endpoint. -/
theorem neutral_flat_nine_run
    (u : Nat → Nat) (L start n : Nat) (hu : Admissible L u)
    (hEnd : start + n ≤ L)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : NeutralFlatState u L start)
    (hNine : ∀ i, start ≤ i → i < start + n → u i = 9) :
    NeutralFlatState u L (start + n) ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     ∀ i, start ≤ i → i < start + n →
       v i = 9 ∧ r i = 9 ∧ nextColumns r L i = 9) := by
  let v := nextColumns u L
  let r := nextColumns v L
  change NeutralFlatState u L (start + n) ∧
    ∀ i, start ≤ i → i < start + n →
      v i = 9 ∧ r i = 9 ∧ nextColumns r L i = 9
  revert hEnd hNine
  induction n with
  | zero =>
    intro _hEnd _hNine
    refine ⟨?_, ?_⟩
    · simpa only [Nat.add_zero] using hState
    · intro i hStart hBefore
      omega
  | succ n ih =>
    intro hEnd hNine
    have hBefore := ih (by omega) (by
      intro i hStart hi
      exact hNine i hStart (by omega))
    have hi : start + n < L := by omega
    have hAt : u (start + n) = 9 := hNine (start + n) (by omega) (by omega)
    have hStep := neutral_flat_nine_step u L (start + n)
      hu hi hcU hcV hcR hBefore.1 hAt
    refine ⟨?_, ?_⟩
    · simpa only [Nat.add_succ, Nat.add_zero] using hStep.2.2.2.2
    · intro i hStart hiEnd
      by_cases hiBefore : i < start + n
      · exact hBefore.2 i hStart hiBefore
      · have hiEq : i = start + n := by omega
        subst i
        exact ⟨hStep.2.1, hStep.2.2.1, hStep.2.2.2.1⟩

private theorem first_non_nine_or_all
    (u : Nat → Nat) (start n : Nat) :
    (∀ i, start ≤ i → i < start + n → u i = 9) ∨
    (∃ j, start ≤ j ∧ j < start + n ∧ u j ≠ 9 ∧
      ∀ i, start ≤ i → i < j → u i = 9) := by
  induction n with
  | zero =>
    left
    intro i hStart hEnd
    omega
  | succ n ih =>
    rcases ih with hAll | hFound
    · by_cases hAt : u (start + n) = 9
      · left
        intro i hStart hEnd
        by_cases hi : i < start + n
        · exact hAll i hStart hi
        · have hiEq : i = start + n := by omega
          simpa only [hiEq] using hAt
      · right
        exact ⟨start + n, by omega, by omega, hAt, hAll⟩
    · right
      obtain ⟨j, hjStart, hjEnd, hNon, hPrefix⟩ := hFound
      exact ⟨j, hjStart, by omega, hNon, hPrefix⟩

/-- A finite admissible SAME row with head not9 reaches a genuine first nonnine
column; all earlier columns of all four rows are9 and the original profile is retained. -/
theorem neutral_flat_first_non_nine
    (u : Nat → Nat) (L start : Nat) (hu : Admissible L u)
    (hStart : start < L) (hHead : u 0 ≠ 9)
    (hcU : carry u L = 0)
    (hcV : carry (nextColumns u L) L = 0)
    (hcR : carry (nextColumns (nextColumns u L) L) L = 0)
    (hState : NeutralFlatState u L start) :
    NeutralFlatState u L start ∧
    (let v := nextColumns u L
     let r := nextColumns v L
     ∃ j, start ≤ j ∧ j < L ∧ u j ≠ 9 ∧
       (∀ i, start ≤ i → i < j →
         u i = 9 ∧ v i = 9 ∧ r i = 9 ∧ nextColumns r L i = 9) ∧
       NeutralFlatState u L j ∧
       FourthNineProfiles (u j) (v j) (r j) (nextColumns r L j)
         (carry u (L - (j + 1))) (carry v (L - (j + 1)))
         (carry r (L - (j + 1))) ∧
       (u j = 12 ∨ u j = 13 ∨ u j = 14)) := by
  let v := nextColumns u L
  let r := nextColumns v L
  have hWhole : start + (L - start) = L := by omega
  obtain ⟨j, hjStart, hjL, hNon, hPrefix⟩ :
      ∃ j, start ≤ j ∧ j < L ∧ u j ≠ 9 ∧
        ∀ i, start ≤ i → i < j → u i = 9 := by
    rcases first_non_nine_or_all u start (L - start) with hAll | hFound
    · have hLast := hu.2.2.2.1 (L - 1) (by omega)
      have hLastValue : u (L - 1) = u 0 := by
        simpa only [Nat.sub_self] using hLast
      have hLastNine : u (L - 1) = 9 := hAll (L - 1) (by omega) (by omega)
      exact False.elim (hHead (hLastValue.symm.trans hLastNine))
    · obtain ⟨j, hjStart, hjEnd, hNon, hPrefix⟩ := hFound
      exact ⟨j, hjStart, by omega, hNon, hPrefix⟩
  have hSum : start + (j - start) = j := by omega
  have hRun := neutral_flat_nine_run u L start (j - start) hu (by omega)
    hcU hcV hcR hState (by
      intro i hiStart hiEnd
      exact hPrefix i hiStart (by omega))
  have hStateJ : NeutralFlatState u L j := by
    simpa only [hSum] using hRun.1
  have hPrefixRows : ∀ i, start ≤ i → i < j →
      v i = 9 ∧ r i = 9 ∧ nextColumns r L i = 9 := by
    simpa only [hSum] using hRun.2
  have hP : FourthNineProfiles (u j) (v j) (r j) (nextColumns r L j)
      (carry u (L - (j + 1))) (carry v (L - (j + 1)))
      (carry r (L - (j + 1))) :=
    (neutral_flat_profile u L j hu hjL hcU hcV hcR hStateJ).2
  have hClass := fourth_nine_classification (u j) (v j) (r j)
    (nextColumns r L j) (carry u (L - (j + 1)))
    (carry v (L - (j + 1))) (carry r (L - (j + 1))) hP
  have hCases : u j = 12 ∨ u j = 13 ∨ u j = 14 := by
    rcases hClass.1 with h9 | h12 | h13 | h14
    · exact False.elim (hNon h9)
    · exact Or.inl h12
    · exact Or.inr (Or.inl h13)
    · exact Or.inr (Or.inr h14)
  refine ⟨hState, j, hjStart, hjL, hNon, ?_, hStateJ, hP, hCases⟩
  intro i hiStart hiEnd
  exact ⟨hPrefix i hiStart hiEnd, hPrefixRows i hiStart hiEnd⟩

#print axioms neutral_flat_profile
#print axioms neutral_flat_nine_step
#print axioms neutral_flat_nine_run
#print axioms neutral_flat_first_non_nine
end P196.Direct196Nongrowth.Earlier000NeutralFlatSpatial
