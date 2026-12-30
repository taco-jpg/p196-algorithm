import P196.CarryArithmetic.SpatialWeightsMod198.Semantics
import P196.BulkCarryArithmetic.LinearCharges.Iteration

/-! The phase-independent10^j solution modulo99 follows from the full
cyclic carry telescope, for arbitrary actual test rows and carries. -/

namespace PaperSpatialWeightsMod198

open PaperBulkLinearCharges MovingCorridorFlux PaperAffineRuns

def standardWeights (i : Nat) : Int := if i < 384 then (10 : Int) ^ (i % 48) else 0

theorem standard_charge (t : Nat) (ht : t < 8) (P d : Nat → Int) :
    charge standardWeights t P d = dot 48 (fun i => (10 : Int) ^ i) P := by
  unfold charge dot
  apply sum_congr
  intro j hj
  have hl : 48 * t + j < 384 := by omega
  have hr : ¬384 + 48 * t + j < 384 := by omega
  have hi : (48 * t + j) % 48 = j := by omega
  simp only [standardWeights, hl, hr, hi, if_true, if_false, Int.mul_zero, Int.add_zero]
  exact Int.mul_comm _ _

theorem previous_index_eq (j : Nat) : PaperBulkLinearCharges.prev 48 j = next48 false j := by
  unfold PaperBulkLinearCharges.prev next48
  simp only [Bool.false_eq_true, if_false]
  omega

theorem next_index_eq (j : Nat) : PaperBulkLinearCharges.next 48 j = next48 true j := rfl

theorem int_digit_balance (up : Bool) (P c : Nat → Int)
    (hP : ∀ i, i < 48 → 0 ≤ P i ∧ P i ≤ 18) (hc : CyclicCarry up P c)
    (j : Nat) (hj : j < 48) :
    (P j + c j) % 10 = P j + c j - 10 * c (next48 up j) := by
  have hh := Int.emod_add_ediv (P j + c j) 10
  rw [cyclicCarry_quotient up P c hP hc j hj] at hh
  omega

theorem actualStep_bulk (g : Bool) (P a d : Nat → Int)
    (hP : ∀ i, i < 48 → 0 ≤ P i ∧ P i ≤ 18)
    (ha : CyclicCarry true P a) (hd : CyclicCarry false P d)
    (j : Nat) (hj : j < 48) : actualStep g P a d j = bulk 10 48 g P a d j := by
  have hl := int_digit_balance true P a hP ha j hj
  have hr := int_digit_balance false P d hP hd j hj
  have hp := int_digit_balance false P d hP hd (next48 false j) (next48_bound false j)
  cases g <;>
    simp only [actualStep, bulk, bulk0, bulk1, Bool.false_eq_true, if_false, if_true,
      previous_index_eq, next_index_eq, hl, hr, hp, Int.mul_add] <;> omega

theorem standard_actual_covariance : ActualCovariance 99 standardWeights := by
  intro tag hv a d ha hd e _
  have hb := validTag_bounds tag hv
  have ht : phase tag < 8 := by unfold phase; omega
  rw [standard_charge (nextPhase tag) (show nextPhase tag < 8 from Nat.mod_lt _ (by decide)),
    standard_charge (phase tag) ht]
  have hrow : dot 48 (fun i => (10 : Int) ^ i) (actualStep (clock tag) (input tag) a d) =
      dot 48 (fun i => (10 : Int) ^ i) (bulk 10 48 (clock tag) (input tag) a d) := by
    apply sum_congr
    intro j hj
    rw [actualStep_bulk (clock tag) (input tag) a d hb.2 ha hd j hj]
  rw [hrow]
  cases hg : clock tag with
  | false =>
    simpa only [multiplier, hg, bulk, Bool.false_eq_true, if_false] using
      multiplier_zero (by decide : 0 < 48) decimal48_standard_weights (input tag) a d
  | true =>
    simpa only [multiplier, hg, bulk, if_true] using
      multiplier_one (by decide : 0 < 48) decimal48_standard_weights (input tag) a d

end PaperSpatialWeightsMod198
