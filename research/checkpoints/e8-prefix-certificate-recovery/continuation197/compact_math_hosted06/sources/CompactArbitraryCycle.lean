import CompactCompatibility

/-! A finite cycle of any positive number of original compact laps.
The all-time conclusion reuses the existing reference-return theorem.
No concrete cycle or literal196 entry is asserted. -/
namespace Rec0Rotation.CompactArbitraryCycle
open Agent120.Neutral LatticeBand P8UniversalPump

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def compactCycleCheck (u k : Nat) (F : Nat → List Nat) : Bool :=
  decide (0 < k) && decide (F k = F 0) &&
    (List.range k).all (fun j =>
      let r := compactRun u (F j) 80
      r.2 && decide (r.1 = F (j+1)))

theorem compactCycleCheck_iff (u k : Nat) (F : Nat → List Nat) :
    compactCycleCheck u k F = true ↔
      0 < k ∧ F k = F 0 ∧
        ∀ j, j < k →
          (compactRun u (F j) 80).2 = true ∧
          (compactRun u (F j) 80).1 = F (j+1) := by
  simp only [compactCycleCheck, Bool.and_eq_true, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, and_assoc]

private theorem checked_laps {u k : Nat} {F : Nat → List Nat}
    (hu : u ≤ 19) (h : compactCycleCheck u k F = true) :
    0 < k ∧ F k = F 0 ∧
      ∀ j, j < k →
        Lap (replaceCore u periodicDonor (F j))
          (replaceCore u periodicDonor (F (j+1))) := by
  obtain ⟨hk,hclose,hedge⟩ := (compactCycleCheck_iff u k F).mp h
  refine ⟨hk,hclose,?_⟩
  intro j hj
  have hh := hedge j hj
  have hl := compactRun_compatible_lap hu hh.1
  rw [hh.2] at hl
  exact hl

private theorem lap_cycle_bounded {k : Nat} {F : Nat → List Nat}
    (hk : 0 < k) (hclose : F k = F 0)
    (hedge : ∀ j, j < k → Lap (F j) (F (j+1)))
    (j : Nat) (hj : j ≤ k) : Bounded (F j) := by
  cases j with
  | zero =>
    have hb := (lap_target (hedge (k-1) (by omega))).1
    rw [show k-1+1 = k by omega,hclose] at hb
    exact hb
  | succ j =>
    exact (lap_target (hedge j (by omega))).1

private theorem lap_cycle_return {k : Nat} {F : Nat → List Nat}
    (hk : 0 < k) (hclose : F k = F 0)
    (hedge : ∀ j, j < k → Lap (F j) (F (j+1)))
    (q : Nat) (hq : 1 ≤ q) :
    wordIter (80*k) (template 0 q (F 0)) =
      template 0 (q+k) (F 0) := by
  have step (j : Nat) (hj : j ≤ k) :
      wordIter (80*j) (template 0 q (F 0)) =
        template 0 (q+j) (F j) := by
    induction j with
    | zero => simp only [Nat.mul_zero,wordIter,Nat.add_zero]
    | succ j ih =>
      rw [Nat.mul_succ,wordIter_add,ih (by omega)]
      exact lap_actual (hedge j (by omega))
        (lap_cycle_bounded hk hclose hedge j (by omega)) (q+j) (by omega)
  have hret := step k (by omega)
  rw [hclose] at hret
  exact hret

/-- Exact ordinary return at every positive reserve, for any lap count. -/
theorem compactCycleCheck_return {u k : Nat} {F : Nat → List Nat}
    (hu : u ≤ 19) (h : compactCycleCheck u k F = true)
    (q : Nat) (hq : 1 ≤ q) :
    wordIter (80*k) (template 0 q (replaceCore u periodicDonor (F 0))) =
      template 0 (q+k) (replaceCore u periodicDonor (F 0)) := by
  obtain ⟨hk,hclose,hedge⟩ := checked_laps hu h
  exact lap_cycle_return hk
    (congrArg (fun C => replaceCore u periodicDonor C) hclose) hedge q hq

/-- The existing reference theorem protects every intermediate step.
Its explicit reserve requirement is80*k. -/
theorem compactCycleCheck_seed {u k : Nat} {F : Nat → List Nat}
    (hu : u ≤ 19) (h : compactCycleCheck u k F = true)
    (q : Nat) (hq : 80*k ≤ q) :
    0 < val 10 (template 0 q (replaceCore u periodicDonor (F 0))) ∧
      Lychrel 10 (val 10 (template 0 q (replaceCore u periodicDonor (F 0)))) ∧
      wordIter (80*k) (template 0 q (replaceCore u periodicDonor (F 0))) =
        template 0 (q+k) (replaceCore u periodicDonor (F 0)) := by
  obtain ⟨hk,hclose,hedge⟩ := checked_laps hu h
  have hc := congrArg (fun C => replaceCore u periodicDonor C) hclose
  have hb := lap_cycle_bounded hk hc hedge 0 (by omega)
  have hret := compactCycleCheck_return hu h q (by omega)
  have hperiod : 8 ∣ 80*k := ⟨10*k,by omega⟩
  have hs := reference_return_lychrel_of_dvd 0 (80*k) q k
    (replaceCore u periodicDonor (F 0)) hb (by omega) hperiod hq hret
  exact ⟨hs.1,hs.2,hret⟩

/-- The missing input remains an actual checker-passing coefficient table. -/
theorem compactCycleCheck_exists_lychrel {u k : Nat} {F : Nat → List Nat}
    (hu : u ≤ 19) (h : compactCycleCheck u k F = true) :
    ∃ N, 0 < N ∧ Lychrel 10 N := by
  have hs := compactCycleCheck_seed hu h (80*k) (by omega)
  exact ⟨val 10 (template 0 (80*k) (replaceCore u periodicDonor (F 0))),
    hs.1,hs.2.1⟩

#print axioms compactCycleCheck_iff
#print axioms compactCycleCheck_return
#print axioms compactCycleCheck_seed
#print axioms compactCycleCheck_exists_lychrel
end Rec0Rotation.CompactArbitraryCycle
