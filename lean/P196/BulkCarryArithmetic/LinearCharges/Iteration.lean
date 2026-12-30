import P196.BulkCarryArithmetic.LinearCharges.Actual
import P196.BulkCarryArithmetic.LinearCharges.Decimal

/-! Arbitrary-length actual cyclic itineraries, and the source's exact
192-step rec2-clock charge-return constraint. -/

namespace PaperBulkLinearCharges

open MovingCorridorFlux PaperAffineRuns MultiCounterJunction

def itineraryFactor (b : Nat) (g : Nat → Bool) : Nat → Int
  | 0 => 1
  | n + 1 => (if g n then (b : Int) + 1 else 2) * itineraryFactor b g n

theorem actual_charge_iterate (b m n : Nat) (hm : 0 < m) (g : Nat → Bool)
    (M : Int) (q : Nat → Int) (hq : Cancellation b M m q)
    (P : Nat → Nat → Nat) (s : Nat → Nat → TState)
    (hs : ∀ t, t < n → ∀ i, i < m →
      TStep b (if g t then 1 else 0) (P t i) (P (t + 1) i) (s t i) (s t (next m i))) :
    Cong M (dot m q (fun i => (P n i : Int)))
      (itineraryFactor b g n * dot m q (fun i => (P 0 i : Int))) := by
  induction n with
  | zero => simpa only [itineraryFactor, Int.one_mul] using
      Cong.refl M (dot m q (fun i => (P 0 i : Int)))
  | succ n ih =>
    have hp := ih (fun t ht => hs t (by omega))
    have hn := cyclic_tstep_multiplier b m hm (g n) M q hq
      (P n) (P (n + 1)) (s n) (hs n (by omega))
    have hh := hn.trans (hp.mul_left (if g n then (b : Int) + 1 else 2))
    simpa only [itineraryFactor, Int.mul_assoc] using hh

def alternatingClock (t : Nat) : Bool := t % 2 == 0

theorem alternating_factor (n : Nat) : itineraryFactor 10 alternatingClock (2 * n) = (22 : Int) ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hlen : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
    rw [hlen, itineraryFactor, itineraryFactor, ih]
    have he : alternatingClock (2 * n) = true := by simp [alternatingClock]
    have ho : alternatingClock (2 * n + 1) = false := by simp [alternatingClock, Nat.add_mod]
    rw [he, ho]
    simp only [Bool.false_eq_true, Bool.true_eq, if_false, if_true, Int.pow_succ]
    rw [← Int.mul_assoc]
    change 22 * (22 ^ n) = 22 ^ n * 22
    exact Int.mul_comm _ _

theorem alternating_factor192 : Cong 99 (itineraryFactor 10 alternatingClock 192) 55 := by
  have he : 192 = 2 * 96 := by decide
  rw [he, alternating_factor, cong_iff_emod]
  have hh := congrArg (fun n : Nat => (n : Int)) K1Charges.mult_192_steps.2
  dsimp only at hh
  simpa only [Int.ofNat_emod, Int.natCast_pow] using hh

theorem decimal48_standard_weights : Cancellation 10 99 48 (fun i => (10 : Int) ^ i) := by
  apply cancellation_of_geometric (by decide)
  refine ⟨?_, decimal48_seed 1⟩
  intro i _
  simpa only [Int.mul_one] using Cong.refl 99 ((10 : Int) ^ i)

/-- The paper's cyclic-bulk return implication, derived from all actual
192 schoolbook transitions with the alternating clock. Only charge return
is required; coefficient-row return is a sufficient stronger condition. -/
theorem alternating_192_charge_constraint (P : Nat → Nat → Nat) (s : Nat → Nat → TState)
    (hs : ∀ t, t < 192 → ∀ i, i < 48 →
      TStep 10 (if alternatingClock t then 1 else 0) (P t i) (P (t + 1) i)
        (s t i) (s t (next 48 i)))
    (hc : Cong 99 (dot 48 (fun i => (10 : Int) ^ i) (fun i => (P 192 i : Int)))
      (dot 48 (fun i => (10 : Int) ^ i) (fun i => (P 0 i : Int)))) :
    (99 : Int) ∣ 54 * dot 48 (fun i => (10 : Int) ^ i) (fun i => (P 0 i : Int)) ∧
      Cong 11 (dot 48 (fun i => (10 : Int) ^ i) (fun i => (P 0 i : Int))) 0 := by
  let Q := dot 48 (fun i => (10 : Int) ^ i) (fun i => (P 0 i : Int))
  have hh := actual_charge_iterate 10 48 192 (by decide) alternatingClock 99
    (fun i => (10 : Int) ^ i) decimal48_standard_weights P s hs
  have h55 : Cong 99 Q (55 * Q) := (hc.symm.trans hh).trans (alternating_factor192.mul_right Q)
  refine ⟨?_, ?_⟩
  · have he : Q - 55 * Q = -(54 * Q) := by omega
    unfold Cong at h55
    rw [he] at h55
    exact Int.dvd_neg.mp h55
  · have h11 := ((congruence99_iff Q (55 * Q)).mp h55).2
    have hz : Cong 11 (55 * Q) 0 := by
      apply (cong_zero_iff 11 (55 * Q)).mpr
      exact Int.dvd_trans (by decide : (11 : Int) ∣ 55) (Int.dvd_mul_right 55 Q)
    exact h11.trans hz

#print axioms actual_charge_iterate
#print axioms alternating_factor
#print axioms alternating_factor192
#print axioms decimal48_standard_weights
#print axioms alternating_192_charge_constraint

end PaperBulkLinearCharges
