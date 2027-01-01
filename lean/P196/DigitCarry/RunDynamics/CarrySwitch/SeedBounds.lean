import P196.DigitCarry.RunDynamics.CarrySwitch.PrefixSums

/-!
Exact switch supports and the finite seed budget for adjacent differences.
Both tracks use the outward index j, with transitions j to j+1.
The reflected track keeps the actual inlet after the same low half and center.
The G-only births are 1 and the old half-width; F adds no birth entries.
Duplicate list entries are retained. The original F/G recurrence attachment
and a uniform orbit switch bound remain separate obligations.
SOURCE_ONLY_NOT_COMPILED.
-/
namespace N152CarrySeparation.CarrySwitchSeedBound
open N152CarrySeparation
open N152CarrySeparation.CarrySwitchBalance
open N152CarrySeparation.CarrySwitchPrefixSum

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def transitionSupport (m : Nat) (track : Nat → Nat) : List Nat :=
  (List.range m).filter (fun j => decide (track j ≠ track (j + 1)))

def differenceSeeds (low high : List Nat) (m : Nat)
    (growth : Bool) : List Nat :=
  let S := low ++ high
  S ++ S.map (fun j => j + 1) ++ S.map (fun j => j + 2) ++
    (if growth then [1,m] else [])

private theorem countP_switch_eq_sum (I : List Nat) (track : Nat → Nat) :
    I.countP (fun j => decide (track j ≠ track (j + 1))) =
      (I.map (fun j => changeBit (track j) (track (j + 1)))).sum := by
  induction I with
  | nil => rfl
  | cons j I ih =>
      rw [List.countP_cons, List.map_cons, List.sum_cons, ih]
      by_cases h : track j = track (j + 1)
      · simp [changeBit, h]
      · simp [changeBit, h, Nat.add_comm]

/-- The support records exactly the outward adjacent carry changes. -/
theorem transitionSupport_mem_iff (m : Nat) (track : Nat → Nat) (j : Nat) :
    j ∈ transitionSupport m track ↔
      j < m ∧ track j ≠ track (j + 1) := by
  constructor
  · intro hj
    rcases List.mem_filter.mp hj with ⟨hRange,hChange⟩
    exact ⟨List.mem_range.mp hRange,of_decide_eq_true hChange⟩
  · rintro ⟨hRange,hChange⟩
    exact List.mem_filter.mpr
      ⟨List.mem_range.mpr hRange,decide_eq_true hChange⟩

/-- Std's filtered-list count gives the exact indexed changeBit sum. -/
theorem transitionSupport_length_eq_sum (m : Nat) (track : Nat → Nat) :
    (transitionSupport m track).length =
      ((List.range m).map (fun j =>
        changeBit (track j) (track (j + 1)))).sum := by
  unfold transitionSupport
  rw [← List.countP_eq_length_filter]
  exact countP_switch_eq_sum (List.range m) track

private theorem differenceSeeds_contains (low high : List Nat) (m : Nat)
    (growth : Bool) (j : Nat) (hj : j ∈ low ++ high) :
    j ∈ differenceSeeds low high m growth ∧
    j + 1 ∈ differenceSeeds low high m growth ∧
    j + 2 ∈ differenceSeeds low high m growth := by
  dsimp only [differenceSeeds]
  refine ⟨?_,?_,?_⟩
  · exact List.mem_append.mpr (Or.inl
      (List.mem_append.mpr (Or.inl
        (List.mem_append.mpr (Or.inl hj)))))
  · exact List.mem_append.mpr (Or.inl
      (List.mem_append.mpr (Or.inl
        (List.mem_append.mpr (Or.inr
          (List.mem_map.mpr ⟨j,hj,rfl⟩))))))
  · exact List.mem_append.mpr (Or.inl
      (List.mem_append.mpr (Or.inr
        (List.mem_map.mpr ⟨j,hj,rfl⟩))))

/-- The chosen list supplies all switch translates and exactly the G-birth
entries needed by the separate adjacent-difference propagation theorem. -/
theorem differenceSeeds_cover (m : Nat) (low high : Nat → Nat)
    (growth : Bool) :
    let seeds := differenceSeeds
      (transitionSupport m low) (transitionSupport m high) m growth
    (∀ j, j < m →
      (low j ≠ low (j + 1) ∨ high j ≠ high (j + 1)) →
      j ∈ seeds ∧ j + 1 ∈ seeds ∧ j + 2 ∈ seeds) ∧
    (growth = true → 1 ∈ seeds ∧ m ∈ seeds) := by
  dsimp only
  constructor
  · intro j hj hSwitch
    have hUnion : j ∈ transitionSupport m low ++
        transitionSupport m high := by
      rcases hSwitch with hLow | hHigh
      · exact List.mem_append.mpr (Or.inl
          ((transitionSupport_mem_iff m low j).mpr ⟨hj,hLow⟩))
      · exact List.mem_append.mpr (Or.inr
          ((transitionSupport_mem_iff m high j).mpr ⟨hj,hHigh⟩))
    exact differenceSeeds_contains
      (transitionSupport m low) (transitionSupport m high) m growth j hUnion
  · intro hGrowth
    simp [differenceSeeds,hGrowth]

private theorem differenceSeeds_length (low high : List Nat) (m : Nat)
    (growth : Bool) :
    (differenceSeeds low high m growth).length =
      3 * (low.length + high.length) + (if growth then 2 else 0) := by
  cases growth <;> simp [differenceSeeds] <;> omega

/-- A list-length bound permits duplicates, including coincident birth sites. -/
theorem differenceSeeds_length_le (low high : List Nat) (m B : Nat)
    (growth : Bool) (hLow : low.length ≤ B) (hHigh : high.length ≤ B + 1) :
    (differenceSeeds low high m growth).length ≤ 6 * B + 5 := by
  have hLength := differenceSeeds_length low high m growth
  have hBirth : (if growth then 2 else 0) ≤ 2 := by
    cases growth <;> decide
  omega

/-- Concrete list-scan attachment. The high track is already in outward
coordinates; no second reversal is applied to its seed indices.
The only switch-budget premise is the explicit low count bound. -/
theorem symmetric_word_difference_seed_bound
    (A center : List Nat) (B : Nat) (growth : Bool)
    (hA : ∀ x ∈ A, x ≤ 18) (hCenter : ∀ x ∈ center, x ≤ 18)
    (hLow : carrySwitches A 0 ≤ B) :
    let h := exitCarry (A ++ center) 0
    let low := fun j => exitCarry (A.take j) 0
    let high := fun j => exitCarry (A.reverse.take (A.length - j)) h
    let L := transitionSupport A.length low
    let H := transitionSupport A.length high
    let seeds := differenceSeeds L H A.length growth
    exitCarry (A ++ center ++ A.reverse) 0 = exitCarry A.reverse h ∧
    L.length = carrySwitches A 0 ∧
    H.length = carrySwitches A.reverse h ∧
    L.length ≤ B ∧ H.length ≤ B + 1 ∧ seeds.length ≤ 6 * B + 5 ∧
    (∀ j, j < A.length →
      (low j ≠ low (j + 1) ∨ high j ≠ high (j + 1)) →
      j ∈ seeds ∧ j + 1 ∈ seeds ∧ j + 2 ∈ seeds) ∧
    (growth = true → 1 ∈ seeds ∧ A.length ∈ seeds) := by
  have hBudget := symmetric_word_switch_budget A center B hA hCenter hLow
  dsimp only at hBudget ⊢
  have hLowLength :
      (transitionSupport A.length (fun j => exitCarry (A.take j) 0)).length =
        carrySwitches A 0 := by
    rw [transitionSupport_length_eq_sum]
    exact (carrySwitches_eq_prefix_sum A 0).symm
  have hHighLength :
      (transitionSupport A.length (fun j =>
        exitCarry (A.reverse.take (A.length - j))
          (exitCarry (A ++ center) 0))).length =
        carrySwitches A.reverse (exitCarry (A ++ center) 0) := by
    rw [transitionSupport_length_eq_sum]
    exact (carrySwitches_reverse_eq_outward_sum A
      (exitCarry (A ++ center) 0)).symm
  have hLowBound :
      (transitionSupport A.length (fun j => exitCarry (A.take j) 0)).length ≤ B := by
    rw [hLowLength]
    exact hLow
  have hHighBound :
      (transitionSupport A.length (fun j =>
        exitCarry (A.reverse.take (A.length - j))
          (exitCarry (A ++ center) 0))).length ≤ B + 1 := by
    rw [hHighLength]
    exact hBudget.2.2.1
  have hCover := differenceSeeds_cover A.length
    (fun j => exitCarry (A.take j) 0)
    (fun j => exitCarry (A.reverse.take (A.length - j))
      (exitCarry (A ++ center) 0)) growth
  refine ⟨hBudget.1,hLowLength,hHighLength,hLowBound,hHighBound,?_,
    hCover.1,hCover.2⟩
  exact differenceSeeds_length_le _ _ A.length B growth hLowBound hHighBound

end N152CarrySeparation.CarrySwitchSeedBound

#print axioms N152CarrySeparation.CarrySwitchSeedBound.transitionSupport_mem_iff
#print axioms N152CarrySeparation.CarrySwitchSeedBound.transitionSupport_length_eq_sum
#print axioms N152CarrySeparation.CarrySwitchSeedBound.differenceSeeds_cover
#print axioms N152CarrySeparation.CarrySwitchSeedBound.differenceSeeds_length_le
#print axioms N152CarrySeparation.CarrySwitchSeedBound.symmetric_word_difference_seed_bound
