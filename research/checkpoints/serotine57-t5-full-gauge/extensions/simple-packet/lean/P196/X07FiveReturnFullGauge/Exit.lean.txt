import P196.X07FiveReturnFullGauge.Main

/-!
Exact first-exit arithmetic for the complete T5 signed-word fibre.
The uniform first-sum identity derives from the existing canonical phase.
Its fixed-exponent threshold comparison applies to every literal realization.
-/

namespace X07FiveReturnFullGauge

open Agent120.Neutral MultiCounterJunction LatticeBand

/-- The accepted canonical first phase, expanded without a new trajectory
calculation or a finite-width search. -/
theorem reference_first_sum_formula (n : Nat) :
    X07FiveReturn.phase 0 n =
      (10^(n+5)-1) * (115*10^(n+3)-50) := by
  have hv := X07FiveReturn.value_nines n
  unfold X07FiveReturn.phase evalTmpl evalHalf evalSegs
  simp [X07FiveReturn.row, evalSegs, optList, X07FiveReturn.rp_singleton,
    List.reverse_append, val_append, Nat.pow_add]
  have hA : 10^n * 100000 - 1 =
      val 10 (List.replicate n 9) * 100000 + 99999 := by omega
  have hB : 115 * (10^n * 1000) - 50 =
      val 10 (List.replicate n 9) * 115000 + 114950 := by omega
  rw [hA, hB, ← hv]
  simp only [Nat.mul_add, Nat.add_mul]
  simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
  omega

/-- Every literal realization has the same exact first ordinary sum. -/
theorem realization_first_sum_formula (n : Nat) (A : List Nat)
    (hA : Realizes n A) :
    step 10 ((10^(n+5)-1)*gaugeQuotient n A) =
      (10^(n+5)-1)*(115*10^(n+3)-50) := by
  rw [realization_first_sum n A hA, X07FiveReturn.first_step,
    reference_first_sum_formula]

/-- The first addition really leaves the original fixed-exponent guard.
The conclusion applies before any identification at a later exponent. -/
theorem realization_exits_guard (n : Nat) (A : List Nat)
    (hA : Realizes n A) :
    (10^(n+5)-1)*10^(n+5) <
      step 10 ((10^(n+5)-1)*gaugeQuotient n A) := by
  rw [realization_first_sum_formula n A hA]
  have hp : 1000 ≤ 10^(n+3) :=
    Nat.pow_le_pow_right (by decide : 0 < 10) (by omega : 3 ≤ n+3)
  have hw : 10^(n+5) = 10^(n+3)*100 := by
    rw [show n+5 = (n+3)+2 by omega, Nat.pow_add]
    rfl
  apply Nat.mul_lt_mul_of_pos_left _
    (X07GuardBridge.repunit_pos (n+5) (by omega))
  omega

/-- Report-level full T5 sources begin with an actual ordinary guard exit. -/
theorem familySource_exits_guard (h q : Nat) (hs : FamilySource h q) :
    (10^h-1)*10^h < Lychrel196.step ((10^h-1)*q) := by
  obtain ⟨hh, _, A, hA, hq⟩ := hs
  have hw : h-5+5 = h := by omega
  rw [PaperX07Predecessors.decimal_step_eq]
  simpa only [hw, hq] using realization_exits_guard (h-5) A hA

end X07FiveReturnFullGauge

#print axioms X07FiveReturnFullGauge.reference_first_sum_formula
#print axioms X07FiveReturnFullGauge.realization_first_sum_formula
#print axioms X07FiveReturnFullGauge.realization_exits_guard
#print axioms X07FiveReturnFullGauge.familySource_exits_guard
