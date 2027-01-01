import P196.Boundaries.Seam152.CarrySeparation.CarrySeparation

namespace N152CarrySeparation.CarrySwitchDifferencePropagation
set_option Elab.async false

/-- The difference at the cut between columns i-1 and i. -/
def adjacentDifference (q : Nat → Nat) (i : Nat) : Int :=
  (q i : Int) - (q (i-1) : Int)

/-- Both carry arrays are indexed in the same outward half-word coordinate. -/
def switchAt (low high : Nat → Nat) (j : Nat) : Prop :=
  low j ≠ low (j+1) ∨ high j ≠ high (j+1)

/-- Exact conditional folded-column equations. The G equation is interior only. -/
structure RowStep (q next low high : Nat → Nat)
    (m nextM : Nat) (isF : Bool) : Prop where
  f_width : isF = true → nextM = m
  g_width : isF = false → m ≤ nextM ∧ nextM ≤ m+1
  f_column : isF = true → ∀ i, i < m →
    next i + 10*(low (i+1)+high i) =
      2*q i + low i + high (i+1)
  g_column : isF = false → ∀ i, 0 < i → i < m →
    next i + 10*(low (i+1)+high (i-1)) =
      q i + q (i-1) + low i + high i

/-- The row, modulus, and seed hypotheses are explicit caller data.
No bound on seed cardinality or physical-orbit realization is assumed here. -/
structure Evolution (rows low high : Nat → Nat → Nat)
    (width : Nat → Nat) (isF : Nat → Bool) (modulus : Nat → Int)
    (seeds : Nat → List Nat) (K : Nat) : Prop where
  row_step : ∀ t, t < K →
    RowStep (rows t) (rows (t+1)) (low t) (high t)
      (width t) (width (t+1)) (isF t)
  modulus_zero : modulus 0 = 1
  modulus_f : ∀ t, t < K → isF t = true →
    modulus (t+1) = 2*modulus t
  modulus_g : ∀ t, t < K → isF t = false →
    modulus (t+1) = modulus t
  switch_seeds : ∀ t, t < K → ∀ j, j < width t →
    switchAt (low t) (high t) j →
      j ∈ seeds t ∧ j+1 ∈ seeds t ∧ j+2 ∈ seeds t
  g_births : ∀ t, t < K → isF t = false →
    1 ∈ seeds t ∧ width t ∈ seeds t

/-- Only differences with two valid half-word columns are classified as bad. -/
def badDivisibility (rows : Nat → Nat → Nat)
    (width : Nat → Nat) (modulus : Nat → Int) (t i : Nat) : Prop :=
  1 ≤ i ∧ i < width t ∧ ¬ (modulus t ∣ adjacentDifference (rows t) i)

private theorem non_switch_equalities (low high : Nat → Nat) (j : Nat)
    (h : ¬ switchAt low high j) :
    low j = low (j+1) ∧ high j = high (j+1) := by
  constructor
  · by_cases he : low j = low (j+1)
    · exact he
    · exact False.elim (h (Or.inl he))
  · by_cases he : high j = high (j+1)
    · exact he
    · exact False.elim (h (Or.inr he))

/-- A clean F step doubles the adjacent difference, using two actual columns. -/
theorem f_adjacent_difference (q next low high : Nat → Nat)
    (m nextM i : Nat) (isF : Bool)
    (hRow : RowStep q next low high m nextM isF)
    (hF : isF = true) (hi : 1 ≤ i) (hiM : i < m)
    (hPrev : ¬ switchAt low high (i-1))
    (hHere : ¬ switchAt low high i) :
    adjacentDifference next i =
      adjacentDifference q i + adjacentDifference q i := by
  obtain ⟨hlPrev, hhPrev⟩ := non_switch_equalities low high (i-1) hPrev
  obtain ⟨hlHere, hhHere⟩ := non_switch_equalities low high i hHere
  have hPred : i-1+1 = i := by omega
  rw [hPred] at hlPrev hhPrev
  have hCurrent := hRow.f_column hF i hiM
  have hPrevious := hRow.f_column hF (i-1) (by omega)
  rw [hPred] at hPrevious
  unfold adjacentDifference
  omega

/-- A clean G interior step adds the two valid predecessor differences. -/
theorem g_adjacent_difference (q next low high : Nat → Nat)
    (m nextM i : Nat) (isF : Bool)
    (hRow : RowStep q next low high m nextM isF)
    (hG : isF = false) (hi : 2 ≤ i) (hiM : i < m)
    (hPrevPrev : ¬ switchAt low high (i-2))
    (hPrev : ¬ switchAt low high (i-1))
    (hHere : ¬ switchAt low high i) :
    adjacentDifference next i =
      adjacentDifference q i + adjacentDifference q (i-1) := by
  obtain ⟨hlPrevPrev, hhPrevPrev⟩ :=
    non_switch_equalities low high (i-2) hPrevPrev
  obtain ⟨hlPrev, hhPrev⟩ := non_switch_equalities low high (i-1) hPrev
  obtain ⟨hlHere, hhHere⟩ := non_switch_equalities low high i hHere
  have hPred : i-1+1 = i := by omega
  have hPredPrev : i-2+1 = i-1 := by omega
  have hSub : i-1-1 = i-2 := by omega
  rw [hPred] at hlPrev hhPrev
  rw [hPredPrev] at hlPrevPrev hhPrevPrev
  have hCurrent := hRow.g_column hG i (by omega) hiM
  have hPrevious := hRow.g_column hG (i-1) (by omega) (by omega)
  rw [hPred, hSub] at hPrevious
  unfold adjacentDifference
  rw [hSub]
  omega

private theorem bad_zero (rows low high : Nat → Nat → Nat)
    (width : Nat → Nat) (isF : Nat → Bool) (modulus : Nat → Int)
    (seeds : Nat → List Nat) (K : Nat)
    (hData : Evolution rows low high width isF modulus seeds K) :
    ∀ i, ¬ badDivisibility rows width modulus 0 i := by
  intro i hi
  apply hi.2.2
  rw [hData.modulus_zero]
  exact Int.one_dvd _

private theorem bad_step (rows low high : Nat → Nat → Nat)
    (width : Nat → Nat) (isF : Nat → Bool) (modulus : Nat → Int)
    (seeds : Nat → List Nat) (K : Nat)
    (hData : Evolution rows low high width isF modulus seeds K)
    (t : Nat) (ht : t < K) (i : Nat)
    (hNext : badDivisibility rows width modulus (t+1) i) :
    i ∈ seeds t ∨ badDivisibility rows width modulus t i ∨
      ∃ j, badDivisibility rows width modulus t j ∧ i = j+1 := by
  classical
  rcases hNext with ⟨hi, hiWidth, hNotNext⟩
  by_cases hSeed : i ∈ seeds t
  · exact Or.inl hSeed
  · have hClean : ∀ j, j < width t →
        (i = j ∨ i = j+1 ∨ i = j+2) →
        ¬ switchAt (low t) (high t) j := by
      intro j hj hOffset hSwitch
      obtain ⟨h0, h1, h2⟩ := hData.switch_seeds t ht j hj hSwitch
      rcases hOffset with he | he | he
      · apply hSeed
        rw [he]
        exact h0
      · apply hSeed
        rw [he]
        exact h1
      · apply hSeed
        rw [he]
        exact h2
    have hRow := hData.row_step t ht
    have hCases : isF t = true ∨ isF t = false := by
      cases isF t with
      | false => exact Or.inr rfl
      | true => exact Or.inl rfl
    rcases hCases with hF | hG
    · have hWidth := hRow.f_width hF
      have hiOld : i < width t := by omega
      have hsPrev : ¬ switchAt (low t) (high t) (i-1) :=
        hClean (i-1) (by omega) (Or.inr (Or.inl (by omega)))
      have hsHere : ¬ switchAt (low t) (high t) i :=
        hClean i hiOld (Or.inl rfl)
      have hDifference := f_adjacent_difference
        (rows t) (rows (t+1)) (low t) (high t)
        (width t) (width (t+1)) i (isF t)
        hRow hF hi hiOld hsPrev hsHere
      by_cases hDiv : modulus t ∣ adjacentDifference (rows t) i
      · have hNextDiv : modulus (t+1) ∣
            adjacentDifference (rows (t+1)) i := by
          rw [hData.modulus_f t ht hF, hDifference]
          exact N152CarrySeparation.double_dvd
            (modulus t) (adjacentDifference (rows t) i) hDiv
        exact False.elim (hNotNext hNextDiv)
      · exact Or.inr (Or.inl ⟨hi, hiOld, hDiv⟩)
    · obtain ⟨hWidthLow, hWidthHigh⟩ := hRow.g_width hG
      obtain ⟨hBirthOne, hBirthOld⟩ := hData.g_births t ht hG
      have hiNotOne : i ≠ 1 := by
        intro he
        apply hSeed
        rw [he]
        exact hBirthOne
      have hiNotOld : i ≠ width t := by
        intro he
        apply hSeed
        rw [he]
        exact hBirthOld
      have hiTwo : 2 ≤ i := by omega
      have hiOld : i < width t := by omega
      have hsPrevPrev : ¬ switchAt (low t) (high t) (i-2) :=
        hClean (i-2) (by omega) (Or.inr (Or.inr (by omega)))
      have hsPrev : ¬ switchAt (low t) (high t) (i-1) :=
        hClean (i-1) (by omega) (Or.inr (Or.inl (by omega)))
      have hsHere : ¬ switchAt (low t) (high t) i :=
        hClean i hiOld (Or.inl rfl)
      have hDifference := g_adjacent_difference
        (rows t) (rows (t+1)) (low t) (high t)
        (width t) (width (t+1)) i (isF t)
        hRow hG hiTwo hiOld hsPrevPrev hsPrev hsHere
      by_cases hDiv : modulus t ∣ adjacentDifference (rows t) i
      · by_cases hPrevDiv : modulus t ∣ adjacentDifference (rows t) (i-1)
        · have hNextDiv : modulus (t+1) ∣
              adjacentDifference (rows (t+1)) i := by
            rw [hData.modulus_g t ht hG, hDifference]
            exact Int.dvd_add hDiv hPrevDiv
          exact False.elim (hNotNext hNextDiv)
        · exact Or.inr (Or.inr
            ⟨i-1, ⟨by omega, by omega, hPrevDiv⟩, by omega⟩)
      · exact Or.inr (Or.inl ⟨hi, hiOld, hDiv⟩)

/-- This is exactly the zero-time and seed/stay/right interface consumed by
CarrySwitchForwardCones.propagation_cover_and_length. -/
theorem bad_divisibility_support (rows low high : Nat → Nat → Nat)
    (width : Nat → Nat) (isF : Nat → Bool) (modulus : Nat → Int)
    (seeds : Nat → List Nat) (K : Nat)
    (hData : Evolution rows low high width isF modulus seeds K) :
    (∀ i, ¬ badDivisibility rows width modulus 0 i) ∧
    (∀ t, t < K → ∀ i, badDivisibility rows width modulus (t+1) i →
      i ∈ seeds t ∨ badDivisibility rows width modulus t i ∨
        ∃ j, badDivisibility rows width modulus t j ∧ i = j+1) := by
  constructor
  · exact bad_zero rows low high width isF modulus seeds K hData
  · intro t ht i hi
    exact bad_step rows low high width isF modulus seeds K hData t ht i hi

private theorem bounded_pair_eq_of_32 (a b : Nat)
    (ha : a ≤ 18) (hb : b ≤ 18)
    (hd : (32 : Int) ∣ (a : Int) - (b : Int)) : a = b := by
  have hA : ∀ x ∈ [a], x ≤ 18 := by
    intro x hx
    have he := List.mem_singleton.mp hx
    rw [he]
    exact ha
  have hB : ∀ x ∈ [b], x ≤ 18 := by
    intro x hx
    have he := List.mem_singleton.mp hx
    rw [he]
    exact hb
  have hD : N152CarrySeparation.divisible 32
      (N152CarrySeparation.delta [a] [b]) := by
    intro d hmem
    change d ∈ [(a : Int) - (b : Int)] at hmem
    have he := List.mem_singleton.mp hmem
    rw [he]
    exact hd
  have he := N152CarrySeparation.collapse32 [a] [b] rfl hA hB hD
  have hh := congrArg (fun xs : List Nat => xs.headD 0) he
  simpa only [List.headD_cons] using hh

/-- Once 32 divides the current modulus, a valid good cut in the bounded
alphabet is an equality. This statement does not count runs. -/
theorem adjacent_equal_of_not_bad (rows : Nat → Nat → Nat)
    (width : Nat → Nat) (modulus : Nat → Int) (t i : Nat)
    (hi : 1 ≤ i) (hiWidth : i < width t)
    (hBound : ∀ j, j < width t → rows t j ≤ 18)
    (h32 : (32 : Int) ∣ modulus t)
    (hGood : ¬ badDivisibility rows width modulus t i) :
    rows t i = rows t (i-1) := by
  classical
  have hDiv : modulus t ∣ adjacentDifference (rows t) i := by
    by_cases h : modulus t ∣ adjacentDifference (rows t) i
    · exact h
    · exact False.elim (hGood ⟨hi, hiWidth, h⟩)
  apply bounded_pair_eq_of_32
    (rows t i) (rows t (i-1)) (hBound i hiWidth) (hBound (i-1) (by omega))
  exact Int.dvd_trans h32 hDiv

#print axioms f_adjacent_difference
#print axioms g_adjacent_difference
#print axioms bad_divisibility_support
#print axioms adjacent_equal_of_not_bad
end N152CarrySeparation.CarrySwitchDifferencePropagation
