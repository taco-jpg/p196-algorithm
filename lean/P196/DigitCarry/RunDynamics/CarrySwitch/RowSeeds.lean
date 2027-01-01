import P196.Foundations.LychrelDigitSums
import P196.DigitCarry.RunDynamics.CarrySwitch.SeedBounds

namespace N152CarrySeparation.CarrySwitchPhysicalSeeds
open N152CarrySeparation.NeutralRunInverse
open N152CarrySeparation.CarrySwitchBalance
open N152CarrySeparation.CarrySwitchPrefixSum
open N152CarrySeparation.CarrySwitchSeedBound
set_option autoImplicit false
set_option Elab.async false

/-- The literal first n coefficients of the original full row. -/
def coefficientWord (q : Nat → Nat) (n : Nat) : List Nat :=
  List.ofFn (fun i : Fin n => q i.val)

def halfWord (q : Nat → Nat) (L : Nat) : List Nat :=
  coefficientWord q (L / 2)

/-- The actual center is retained, including the odd-width coefficient. -/
def centerWord (q : Nat → Nat) (L : Nat) : List Nat :=
  if L % 2 = 0 then [] else [q (L / 2)]

private theorem coefficientWord_take (q : Nat → Nat) (L n : Nat)
    (hn : n ≤ L) :
    (coefficientWord q L).take n = coefficientWord q n := by
  apply List.ext_getElem
    (by simp only [List.length_take, coefficientWord, List.length_ofFn,
      Nat.min_eq_left hn])
  intro i hi hj
  simp only [List.getElem_take, coefficientWord, List.getElem_ofFn]

private theorem coefficientWord_succ (q : Nat → Nat) (n : Nat) :
    coefficientWord q (n + 1) = coefficientWord q n ++ [q n] := by
  let W := coefficientWord q (n + 1)
  have hn : n < W.length := by
    simp only [W, coefficientWord, List.length_ofFn]
    omega
  have hTake : W.take (n + 1) = W :=
    List.take_of_length_le
      (by simpa only [W, coefficientWord, List.length_ofFn] using
        (Nat.le_refl (n + 1)))
  have hPrefix : W.take n = coefficientWord q n :=
    coefficientWord_take q (n + 1) n (by omega)
  calc
    coefficientWord q (n + 1) = W.take (n + 1) := hTake.symm
    _ = W.take n ++ [W[n]] := List.take_succ_eq_append_getElem hn
    _ = coefficientWord q n ++ [q n] := by
      rw [hPrefix]
      simp only [W, coefficientWord, List.getElem_ofFn]

/-- The missing cross-namespace identification, with no coefficient bound
and no altered incoming carry on an interior interval. -/
theorem exitCarry_coefficientWord (q : Nat → Nat) (n : Nat) :
    exitCarry (coefficientWord q n) 0 = DecimalDigits.carry q n := by
  induction n with
  | zero =>
      simp only [coefficientWord, List.ofFn_zero, exitCarry, DecimalDigits.carry]
  | succ n ih =>
      rw [coefficientWord_succ, exit_append]
      change (q n + exitCarry (coefficientWord q n) 0) / 10 =
        (q n + DecimalDigits.carry q n) / 10
      rw [ih]

private theorem coefficientWord_reverse (q : Nat → Nat) (L : Nat)
    (hSym : ∀ i, i < L → q i = q (L - 1 - i)) :
    (coefficientWord q L).reverse = coefficientWord q L := by
  apply List.ext_getElem
    (by simp only [List.length_reverse])
  intro i hi hj
  have hiL : i < L := by
    simpa only [coefficientWord, List.length_ofFn] using hj
  rw [List.getElem_reverse]
  simpa only [coefficientWord, List.length_ofFn, List.getElem_ofFn] using
    (hSym i hiL).symm

private theorem half_center_prefix (q : Nat → Nat) (L : Nat) :
    halfWord q L ++ centerWord q L = coefficientWord q (L - L / 2) := by
  by_cases hEven : L % 2 = 0
  · have hIndex : L - L / 2 = L / 2 := by omega
    simp only [halfWord, centerWord, if_pos hEven, List.append_nil, hIndex]
  · have hIndex : L - L / 2 = L / 2 + 1 := by omega
    simpa only [halfWord, centerWord, if_neg hEven, hIndex] using
      (coefficientWord_succ q (L / 2)).symm

/-- Prefix identifications are restricted to the physical half-row.
No equality of irrelevant infinite carry tracks is asserted. -/
structure PhysicalCarryData (q : Nat → Nat) (L : Nat) : Prop where
  half_length : (halfWord q L).length = L / 2
  center_length : (centerWord q L).length = L % 2
  whole_word : coefficientWord q L =
    (halfWord q L ++ centerWord q L) ++ (halfWord q L).reverse
  center_inlet : exitCarry (halfWord q L ++ centerWord q L) 0 =
    DecimalDigits.carry q (L - L / 2)
  low_prefix : ∀ i, i ≤ L / 2 →
    exitCarry ((halfWord q L).take i) 0 = DecimalDigits.carry q i
  high_prefix : ∀ i, i ≤ L / 2 →
    exitCarry ((halfWord q L).reverse.take (L / 2 - i))
      (exitCarry (halfWord q L ++ centerWord q L) 0) =
      DecimalDigits.carry q (L - i)
  whole_exit : exitCarry (coefficientWord q L) 0 = DecimalDigits.carry q L

theorem physical_carry_tracks (q : Nat → Nat) (L : Nat)
    (hSym : ∀ i, i < L → q i = q (L - 1 - i)) :
    PhysicalCarryData q L := by
  let m := L / 2
  let W := coefficientWord q L
  let A := halfWord q L
  let C := centerWord q L
  have hm : m ≤ L := by dsimp [m]; omega
  have hWLength : W.length = L := by
    simp only [W, coefficientWord, List.length_ofFn]
  have hALength : A.length = m := by
    simp only [A, halfWord, coefficientWord, List.length_ofFn, m]
  have hCLength : C.length = L % 2 := by
    by_cases hEven : L % 2 = 0
    · simpa only [C, centerWord, if_pos hEven, List.length_nil] using hEven.symm
    · have hRem : L % 2 = 1 := by omega
      simpa only [C, centerWord, if_neg hEven, List.length_cons,
        List.length_nil] using hRem.symm
  have hAPrefix : A = W.take m := by
    change coefficientWord q m = (coefficientWord q L).take m
    exact (coefficientWord_take q L m hm).symm
  have hWReverse : W.reverse = W := coefficientWord_reverse q L hSym
  have hAReverse : A.reverse = W.drop (L - m) := by
    rw [hAPrefix, List.reverse_take, hWReverse, hWLength]
  have hAC : A ++ C = coefficientWord q (L - m) :=
    half_center_prefix q L
  have hCenter : exitCarry (A ++ C) 0 = DecimalDigits.carry q (L - m) := by
    rw [hAC]
    exact exitCarry_coefficientWord q (L - m)
  have hBase : exitCarry (W.take (L - m)) 0 = exitCarry (A ++ C) 0 := by
    change exitCarry ((coefficientWord q L).take (L - m)) 0 =
      exitCarry (A ++ C) 0
    rw [coefficientWord_take q L (L - m) (by omega), hAC]
  have hWhole : W = (A ++ C) ++ A.reverse := by
    calc
      W = W.take (L - m) ++ W.drop (L - m) :=
        (List.take_append_drop (L - m) W).symm
      _ = (A ++ C) ++ A.reverse := by
        rw [← hAReverse]
        change (coefficientWord q L).take (L - m) ++ A.reverse =
          (A ++ C) ++ A.reverse
        rw [coefficientWord_take q L (L - m) (by omega), hAC]
  have hLow : ∀ i, i ≤ m →
      exitCarry (A.take i) 0 = DecimalDigits.carry q i := by
    intro i hi
    change exitCarry ((coefficientWord q m).take i) 0 =
      DecimalDigits.carry q i
    rw [coefficientWord_take q m i hi]
    exact exitCarry_coefficientWord q i
  have hHigh : ∀ i, i ≤ m →
      exitCarry (A.reverse.take (m - i)) (exitCarry (A ++ C) 0) =
        DecimalDigits.carry q (L - i) := by
    intro i hi
    have hIndex : (L - m) + (m - i) = L - i := by omega
    have hCut : W.take (L - i) =
        W.take (L - m) ++ (W.drop (L - m)).take (m - i) := by
      simpa only [hIndex] using
        (List.take_add (l := W) (i := L - m) (j := m - i))
    calc
      exitCarry (A.reverse.take (m - i)) (exitCarry (A ++ C) 0) =
          exitCarry ((W.drop (L - m)).take (m - i))
            (exitCarry (W.take (L - m)) 0) := by
        rw [hAReverse, hBase]
      _ = exitCarry (W.take (L - i)) 0 := by
        rw [hCut, exit_append]
      _ = DecimalDigits.carry q (L - i) := by
        change exitCarry ((coefficientWord q L).take (L - i)) 0 =
          DecimalDigits.carry q (L - i)
        rw [coefficientWord_take q L (L - i) (by omega)]
        exact exitCarry_coefficientWord q (L - i)
  exact
    { half_length := hALength
      center_length := hCLength
      whole_word := hWhole
      center_inlet := hCenter
      low_prefix := hLow
      high_prefix := hHigh
      whole_exit := exitCarry_coefficientWord q L }

private theorem support_congr_upto (m : Nat) (f g : Nat → Nat)
    (h : ∀ i, i ≤ m → f i = g i) :
    transitionSupport m f = transitionSupport m g := by
  unfold transitionSupport
  apply List.filter_congr
  intro j hj
  have hjm : j < m := List.mem_range.mp hj
  rw [h j (by omega), h (j + 1) (by omega)]

def physicalSeeds (q : Nat → Nat) (L : Nat) (growth : Bool) : List Nat :=
  differenceSeeds
    (transitionSupport (L / 2) (DecimalDigits.carry q))
    (transitionSupport (L / 2) (fun i => DecimalDigits.carry q (L - i)))
    (L / 2) growth

structure PhysicalSeedData (q : Nat → Nat) (L B : Nat)
    (growth : Bool) : Prop where
  physical : PhysicalCarryData q L
  half_bounded : ∀ a ∈ halfWord q L, a ≤ 18
  center_bounded : ∀ a ∈ centerWord q L, a ≤ 18
  low_count :
    (transitionSupport (L / 2) (DecimalDigits.carry q)).length =
      carrySwitches (halfWord q L) 0
  high_count :
    (transitionSupport (L / 2) (fun i => DecimalDigits.carry q (L - i))).length =
      carrySwitches (halfWord q L).reverse
        (exitCarry (halfWord q L ++ centerWord q L) 0)
  low_budget : (transitionSupport (L / 2) (DecimalDigits.carry q)).length ≤ B
  high_budget :
    (transitionSupport (L / 2) (fun i => DecimalDigits.carry q (L - i))).length ≤ B + 1
  seed_budget : (physicalSeeds q L growth).length ≤ 6 * B + 5
  switch_cover : ∀ j, j < L / 2 →
    (DecimalDigits.carry q j ≠ DecimalDigits.carry q (j + 1) ∨
      DecimalDigits.carry q (L - j) ≠ DecimalDigits.carry q (L - (j + 1))) →
    j ∈ physicalSeeds q L growth ∧ j + 1 ∈ physicalSeeds q L growth ∧
      j + 2 ∈ physicalSeeds q L growth
  growth_births : growth = true →
    1 ∈ physicalSeeds q L growth ∧ L / 2 ∈ physicalSeeds q L growth

/-- The only switch-budget hypothesis concerns the actual low carry.
The reflected budget follows through the true center inlet. -/
theorem physical_symmetric_seed_bound (q : Nat → Nat) (L B : Nat)
    (growth : Bool)
    (hBound : ∀ i, i < L → q i ≤ 18)
    (hSym : ∀ i, i < L → q i = q (L - 1 - i))
    (hLow : (transitionSupport (L / 2) (DecimalDigits.carry q)).length ≤ B) :
    PhysicalSeedData q L B growth := by
  let m := L / 2
  let A := halfWord q L
  let C := centerWord q L
  let h := exitCarry (A ++ C) 0
  have hm : m ≤ L := by dsimp [m]; omega
  have hPhysical := physical_carry_tracks q L hSym
  have hALength : A.length = m := hPhysical.half_length
  have hA : ∀ a ∈ A, a ≤ 18 := by
    intro a ha
    change a ∈ List.ofFn (fun i : Fin m => q i.val) at ha
    obtain ⟨i, hi⟩ := List.mem_ofFn.mp ha
    rw [← hi]
    exact hBound i.val (Nat.lt_of_lt_of_le i.isLt hm)
  have hC : ∀ a ∈ C, a ≤ 18 := by
    intro a ha
    by_cases hEven : L % 2 = 0
    · have hFalse : a ∈ ([] : List Nat) := by
        simpa only [C, centerWord, if_pos hEven] using ha
      cases hFalse
    · have hEq : a = q m := List.mem_singleton.mp
        (by simpa only [C, centerWord, if_neg hEven] using ha)
      rw [hEq]
      exact hBound m (by dsimp [m]; omega)
  have hLowSupport :
      transitionSupport m (fun i => exitCarry (A.take i) 0) =
        transitionSupport m (DecimalDigits.carry q) :=
    support_congr_upto m _ _ hPhysical.low_prefix
  have hHighSupport :
      transitionSupport m (fun i => exitCarry (A.reverse.take (m - i)) h) =
        transitionSupport m (fun i => DecimalDigits.carry q (L - i)) :=
    support_congr_upto m _ _ hPhysical.high_prefix
  have hListLowCount :
      (transitionSupport m (fun i => exitCarry (A.take i) 0)).length =
        carrySwitches A 0 := by
    rw [transitionSupport_length_eq_sum]
    simpa only [hALength] using (carrySwitches_eq_prefix_sum A 0).symm
  have hListLow : carrySwitches A 0 ≤ B := by
    rw [← hListLowCount, hLowSupport]
    exact hLow
  obtain ⟨_, hLowCount, hHighCount, _, hHighBudget, hSeedBudget, _, _⟩ :=
    symmetric_word_difference_seed_bound A C B growth hA hC hListLow
  change (transitionSupport A.length (fun j => exitCarry (A.take j) 0)).length =
    carrySwitches A 0 at hLowCount
  rw [hALength, hLowSupport] at hLowCount
  change (transitionSupport A.length
    (fun j => exitCarry (A.reverse.take (A.length - j)) h)).length =
      carrySwitches A.reverse h at hHighCount
  rw [hALength, hHighSupport] at hHighCount
  change (transitionSupport A.length
    (fun j => exitCarry (A.reverse.take (A.length - j)) h)).length ≤ B + 1
      at hHighBudget
  rw [hALength, hHighSupport] at hHighBudget
  change (differenceSeeds
    (transitionSupport A.length (fun j => exitCarry (A.take j) 0))
    (transitionSupport A.length
      (fun j => exitCarry (A.reverse.take (A.length - j)) h))
    A.length growth).length ≤ 6 * B + 5 at hSeedBudget
  rw [hALength, hLowSupport, hHighSupport] at hSeedBudget
  have hCover := differenceSeeds_cover m (DecimalDigits.carry q)
    (fun i => DecimalDigits.carry q (L - i)) growth
  exact
    { physical := hPhysical
      half_bounded := hA
      center_bounded := hC
      low_count := hLowCount
      high_count := hHighCount
      low_budget := hLow
      high_budget := hHighBudget
      seed_budget := hSeedBudget
      switch_cover := hCover.1
      growth_births := hCover.2 }

/-- Original admissibility supplies the coefficient bounds and symmetry.
The remaining premise is exactly the indexed low-switch sum at this row. -/
theorem physical_admissible_seed_bound (q : Nat → Nat) (L B : Nat)
    (growth : Bool) (h : FoldedDecimal.Admissible L q)
    (hLow : ((List.range (L / 2)).map (fun j =>
      changeBit (DecimalDigits.carry q j)
        (DecimalDigits.carry q (j + 1)))).sum ≤ B) :
    PhysicalSeedData q L B growth := by
  apply physical_symmetric_seed_bound q L B growth h.2.2.1 h.2.2.2.1
  rw [transitionSupport_length_eq_sum]
  exact hLow

#print axioms exitCarry_coefficientWord
#print axioms physical_carry_tracks
#print axioms physical_symmetric_seed_bound
#print axioms physical_admissible_seed_bound
end N152CarrySeparation.CarrySwitchPhysicalSeeds
