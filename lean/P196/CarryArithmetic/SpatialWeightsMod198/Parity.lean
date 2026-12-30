import P196.CarryArithmetic.SpatialWeightsMod198.Semantics

/-! The source's mod2 solution on all2252 tests. This proof uses the
actual carry equations and four local input bounds, so no replay of
the2252 output rows is needed for sufficiency. -/

namespace PaperSpatialWeightsMod198

open PaperBulkLinearCharges MovingCorridorFlux PaperAffineRuns

def parityWeights (i : Nat) : Int := if i = 0 ∨ i = 1 ∨ i = 49 then 1 else 0

theorem parity_charge (t : Nat) (ht : t < 8) (P d : Nat → Int) :
    charge parityWeights t P d = if t = 0 then P 0 + P 1 else if t = 1 then P 1 else 0 := by
  have hh : t = 0 ∨ t = 1 ∨ t = 2 ∨ t = 3 ∨ t = 4 ∨ t = 5 ∨ t = 6 ∨ t = 7 := by omega
  rcases hh with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [charge, prefixSum, parityWeights]

theorem input_close (tag i : Nat) (ht : tag < 2312) :
    reference (phase tag) i - 1 ≤ input tag i ∧ input tag i ≤ reference (phase tag) i + 1 := by
  obtain ⟨t, _, hb | hs | hp⟩ := tag_shape tag ht
  · subst tag
    rw [(baseTag_data t).1, input_base]
    omega
  · obtain ⟨j, hj, positive, rfl⟩ := hs
    rw [(singleTag_data t j positive hj).1, input_single t j i positive hj]
    cases positive <;> simp only [sign, Bool.false_eq_true, if_false, if_true] <;> split <;> omega
  · obtain ⟨j, hj, first, second, rfl⟩ := hp
    rw [(pairTag_data t j first second hj).1, input_pair t j i first second hj]
    have hn : j ≠ (j + 1) % 48 := by omega
    by_cases hi : i = j
    · have hi' : i ≠ (j + 1) % 48 := by omega
      simp only [hi, hi', if_true, if_false, Int.add_zero]
      cases first <;> simp only [sign, Bool.false_eq_true, if_false, if_true] <;> omega
    · by_cases hi' : i = (j + 1) % 48
      · simp only [hi, hi', if_true, if_false, Int.add_zero]
        cases second <;> simp only [sign, Bool.false_eq_true, if_false, if_true] <;> omega
      · simp only [hi, hi', if_false, Int.add_zero]
        omega

theorem phase_zero_bounds (tag : Nat) (ht : tag < 2312) (hp : phase tag = 0) :
    0 ≤ input tag 0 ∧ input tag 0 ≤ 5 ∧ 0 ≤ input tag 1 ∧ input tag 1 ≤ 5 := by
  have h0 := input_close tag 0 ht
  have h1 := input_close tag 1 ht
  rw [hp] at h0 h1
  change (4 : Int) - 1 ≤ input tag 0 ∧ input tag 0 ≤ 4 + 1 at h0
  change (4 : Int) - 1 ≤ input tag 1 ∧ input tag 1 ≤ 4 + 1 at h1
  omega

theorem phase_seven_bounds (tag : Nat) (ht : tag < 2312) (hp : phase tag = 7) :
    10 ≤ input tag 47 ∧ 10 ≤ input tag 0 ∧ 10 ≤ input tag 1 ∧ 10 ≤ input tag 2 := by
  have h47 := input_close tag 47 ht
  have h0 := input_close tag 0 ht
  have h1 := input_close tag 1 ht
  have h2 := input_close tag 2 ht
  rw [hp] at h47 h0 h1 h2
  change (11 : Int) - 1 ≤ input tag 47 ∧ input tag 47 ≤ 11 + 1 at h47
  change (11 : Int) - 1 ≤ input tag 0 ∧ input tag 0 ≤ 11 + 1 at h0
  change (11 : Int) - 1 ≤ input tag 1 ∧ input tag 1 ≤ 11 + 1 at h1
  change (16 : Int) - 1 ≤ input tag 2 ∧ input tag 2 ≤ 16 + 1 at h2
  omega

theorem parity_residual (tag : Nat) (hp : phase tag < 8) (P d V e : Nat → Int) :
    charge parityWeights (nextPhase tag) V e - multiplier tag * charge parityWeights (phase tag) P d =
      if phase tag = 0 then V 1 - 11 * (P 0 + P 1) else
      if phase tag = 1 then -(2 * P 1) else if phase tag = 7 then V 0 + V 1 else 0 := by
  rw [parity_charge (nextPhase tag) (show nextPhase tag < 8 from Nat.mod_lt _ (by decide)) V e,
    parity_charge (phase tag) hp P d]
  have hh : phase tag = 0 ∨ phase tag = 1 ∨ phase tag = 2 ∨ phase tag = 3 ∨
      phase tag = 4 ∨ phase tag = 5 ∨ phase tag = 6 ∨ phase tag = 7 := by omega
  rcases hh with hh | hh | hh | hh | hh | hh | hh | hh <;>
    simp [nextPhase, multiplier, clock, hh]

theorem parity_actual_covariance : ActualCovariance 2 parityWeights := by
  intro tag hv a d ha hd e _
  have hb := (validTag_bounds tag hv).1
  have hp : phase tag < 8 := by unfold phase; omega
  apply (cong_zero_iff 2 _).mp
  change Cong 2 (_ - _) 0
  rw [parity_residual tag hp]
  apply (cong_iff_emod 2 _ 0).mpr
  by_cases h0 : phase tag = 0
  · simp only [h0, if_true]
    have hb0 := phase_zero_bounds tag hb h0
    have hab := ha.1 0 (by decide)
    have hdb := hd.1 1 (by decide)
    have haa := ha.2 0 (by decide)
    have hdd := hd.2 1 (by decide)
    change a 1 = if input tag 0 + a 0 ≥ 10 then 1 else 0 at haa
    change d 0 = if input tag 1 + d 1 ≥ 10 then 1 else 0 at hdd
    have hal : ¬ input tag 0 + a 0 ≥ 10 := by omega
    have hdl : ¬ input tag 1 + d 1 ≥ 10 := by omega
    rw [if_neg hal] at haa
    rw [if_neg hdl] at hdd
    have hstep : actualStep (clock tag) (input tag) a d 1 = input tag 1 + input tag 0 := by
      simp only [actualStep, clock, h0, next48, if_true]
      change (input tag 1 + a 1) % 10 + (input tag 0 + d 0) % 10 = _
      rw [haa, hdd, Int.add_zero, Int.add_zero]
      rw [Int.emod_eq_of_lt (by omega) (by omega), Int.emod_eq_of_lt (by omega) (by omega)]
    rw [hstep]
    omega
  · simp only [h0, if_false]
    by_cases h1 : phase tag = 1
    · simp only [h1, if_true]
      omega
    · simp only [h1, if_false]
      by_cases h7 : phase tag = 7
      · simp only [h7, if_true]
        have hbounds := phase_seven_bounds tag hb h7
        have aa0 := ha.2 47 (by decide)
        have aa1 := ha.2 0 (by decide)
        have dd0 := hd.2 1 (by decide)
        have dd1 := hd.2 2 (by decide)
        have ab47 := ha.1 47 (by decide)
        have ab0 := ha.1 0 (by decide)
        have db1 := hd.1 1 (by decide)
        have db2 := hd.1 2 (by decide)
        change a 0 = if input tag 47 + a 47 ≥ 10 then 1 else 0 at aa0
        change a 1 = if input tag 0 + a 0 ≥ 10 then 1 else 0 at aa1
        change d 0 = if input tag 1 + d 1 ≥ 10 then 1 else 0 at dd0
        change d 1 = if input tag 2 + d 2 ≥ 10 then 1 else 0 at dd1
        have haa0 : a 0 = 1 := by rw [aa0, if_pos (by omega)]
        have haa1 : a 1 = 1 := by rw [aa1, if_pos (by omega)]
        have hdd0 : d 0 = 1 := by rw [dd0, if_pos (by omega)]
        have hdd1 : d 1 = 1 := by rw [dd1, if_pos (by omega)]
        simp only [actualStep, clock, h7, haa0, haa1, hdd0, hdd1]
        change (((input tag 0 + 1) % 10 + (input tag 0 + 1) % 10) +
          ((input tag 1 + 1) % 10 + (input tag 1 + 1) % 10)) % 2 = 0
        omega
      · simp only [h7, if_false]

end PaperSpatialWeightsMod198
