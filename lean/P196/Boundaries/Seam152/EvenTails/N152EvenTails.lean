import P196.Boundaries.Seam76.MovingCutPorts.PhysicalEven
import P196.Boundaries.Seam152.CycleLift.Lift

/-! Direct N152 terminal bounds from the existing even moving-cut theorem.
The arithmetic obstruction is imported; this file supplies genuine two-lap
seam coordinates. It is separate from the frozen 64-row numerical input. -/
namespace N152EvenTails

open MovingWall N76CycleLift N152Audit N76MovingCutPorts N76MovingCutPhysical

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem fin_two_cases (j : Fin 2) : j.val = 0 ∨ j.val = 1 := by omega

private theorem terminal_form (S : List Nat) (h : S.length = 18) :
    S = S.take 17 ++ [S.getD 17 0] := by
  have hi : 17 < S.length := by omega
  have hf : S.take 18 = S.take 17 ++ [S.getD 17 0] := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] using List.take_succ_eq_append_getElem hi
  rw [List.take_of_length_le (by omega)] at hf
  exact hf

private theorem local_all456 (Q : Nat → List Nat)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t : Nat) (ht : t < 456) :
    mwedgeOK 10 (localEdge t (Q (t % 152)) (Q ((t + 1) % 152))) = true :=
  all456_from_first152 Q hE t ht

private theorem lap_edge (Q : Nat → List Nat)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t : Nat) (ht : t < 75) (j : Fin 2) :
    mwedgeOK 10 (localEdge t (Q (t + 76 * j.val))
      (Q (t + 76 * j.val + 1))) = true := by
  have hj : j.val = 0 ∨ j.val = 1 := by omega
  rcases hj with hj | hj
  · have he := local_all456 Q hE t (by omega)
    simpa only [hj, Nat.mul_zero, Nat.add_zero,
      Nat.mod_eq_of_lt (by omega : t < 152),
      Nat.mod_eq_of_lt (by omega : t + 1 < 152)] using he
  · have he := local_all456 Q hE (t + 76) (by omega)
    have hb := first152_seams_bounded Q hE (t + 76) (by omega)
    have hs := localEdge_shift76_variable t (by omega)
      (Q (t + 76)) (Q (t + 76 + 1)) hb
    have hh : mwedgeOK 10
        (localEdge (t + 76) (Q (t + 76)) (Q (t + 76 + 1))) = true := by
      simpa only [Nat.mod_eq_of_lt (by omega : t + 76 < 152),
        Nat.mod_eq_of_lt (by omega : t + 76 + 1 < 152)] using he
    simpa only [hj, Nat.mul_one] using hs.mp hh

/-- Both genuine laps satisfy the imported even-cut terminal obstruction.
The source is at the actual phase t+76*j and the successor at that phase+1. -/
theorem even_tail_all_laps (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (i : Fin 4) (j : Fin 2) :
    (Q (evenPhases i + 76 * j.val)).getD 17 0 ≤ 17 ∧
    (Q (evenPhases i + 76 * j.val + 1)).getD 17 0 ≤ 9 ∧
    (seamLow (evenPhases i + 76 * j.val + 1)
      (Q (evenPhases i + 76 * j.val + 1))).2 = 0 := by
  let t := evenPhases i
  let n := t + 76 * j.val
  have ht : t + 1 < 75 := by
    have hf : ∀ i : Fin 4, evenPhases i + 1 < 75 := by decide +kernel
    exact hf i
  have hj : j.val < 2 := j.isLt
  have hn : n < 152 := by dsimp [n]; omega
  have hn1 : n + 1 < 152 := by dsimp [n]; omega
  have hform := terminal_form (Q n) (hQ n hn)
  have hnext := terminal_form (Q (n + 1)) (hQ (n + 1) hn1)
  have he0 := lap_edge Q hE t (by omega) j
  have he1 := lap_edge Q hE (t + 1) ht j
  have hind : t + 1 + 76 * j.val = n + 1 := by dsimp [n]; omega
  rw [hind] at he1
  change mwedgeOK 10 (localEdge t (Q n) (Q (n + 1))) = true at he0
  change mwedgeOK 10 (localEdge (t + 1) (Q (n + 1)) (Q (n + 1 + 1))) = true at he1
  have hb : (Q n).getD 17 0 ≤ 18 := by
    have hi : 17 < (Q n).length := by rw [hQ n hn]; decide
    have hm : (Q n).getD 17 0 ∈ Q n := by
      simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
        Option.getD_some] using List.getElem_mem hi
    exact first152_seams_bounded Q hE n hn _ hm
  rw [hform, hnext] at he0
  rw [hnext] at he1
  have hp := accepted_even_cut i ((Q n).take 17) ((Q (n + 1)).take 17)
    (Q (n + 1 + 1)) ((Q n).getD 17 0) ((Q (n + 1)).getD 17 0) he0 he1
  have hlo : (seamLow (t + 1) (Q (n + 1))).2 = 0 := by
    rw [hnext]
    exact hp.2.2
  have hshift : seamLow (n + 1) (Q (n + 1)) =
      seamLow (t + 1) (Q (n + 1)) := by
    rcases fin_two_cases j with hj | hj
    · simp only [n, hj, Nat.mul_zero, Nat.add_zero]
    · have hi : n + 1 = t + 1 + 76 := by
        dsimp only [n]
        rw [hj, Nat.mul_one, Nat.add_right_comm]
      rw [hi]
      exact seamLow_shift76 (t + 1) _
  refine ⟨Nat.le_of_lt_succ (Nat.lt_of_le_of_ne hb hp.1), hp.2.1, ?_⟩
  change (seamLow (n + 1) (Q (n + 1))).2 = 0
  rw [hshift]
  exact hlo

def evenBoundTable152 : List (Nat × Nat) :=
  (List.ofFn (fun i : Fin 4 => (evenPhases i, 17)) ++
   List.ofFn (fun i : Fin 4 => (evenPhases i + 1, 9))) ++
  (List.ofFn (fun i : Fin 4 => (evenPhases i + 76, 17)) ++
   List.ofFn (fun i : Fin 4 => (evenPhases i + 76 + 1, 9)))

def exportedEvenBounds152 : List (Nat × Nat) :=
  [(22,17), (30,17), (60,17), (68,17), (23,9), (31,9), (61,9), (69,9),
   (98,17), (106,17), (136,17), (144,17), (99,9), (107,9), (137,9), (145,9)]

theorem exported_even_bounds_eq : exportedEvenBounds152 = evenBoundTable152 := by
  decide +kernel

theorem exported_even_bounds_length : exportedEvenBounds152.length = 16 := by
  decide +kernel

theorem first152_even_terminal_bounds (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t u : Nat) (hm : (t,u) ∈ exportedEvenBounds152) :
    (Q t).getD 17 0 ≤ u := by
  rw [exported_even_bounds_eq] at hm
  rcases List.mem_append.mp hm with hm | hm
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
      have ht : evenPhases i = t := congrArg Prod.fst hi
      have hu : 17 = u := congrArg Prod.snd hi
      simpa only [Nat.mul_zero, Nat.add_zero, ht, hu] using
        (even_tail_all_laps Q hQ hE i ⟨0, by decide⟩).1
    · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
      have ht : evenPhases i + 1 = t := congrArg Prod.fst hi
      have hu : 9 = u := congrArg Prod.snd hi
      simpa only [Nat.mul_zero, Nat.add_zero, ht, hu] using
        (even_tail_all_laps Q hQ hE i ⟨0, by decide⟩).2.1
  · rcases List.mem_append.mp hm with hm | hm
    · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
      have ht : evenPhases i + 76 = t := congrArg Prod.fst hi
      have hu : 17 = u := congrArg Prod.snd hi
      simpa only [Nat.mul_one, ht, hu] using
        (even_tail_all_laps Q hQ hE i ⟨1, by decide⟩).1
    · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
      have ht : evenPhases i + 76 + 1 = t := congrArg Prod.fst hi
      have hu : 9 = u := congrArg Prod.snd hi
      simpa only [Nat.mul_one, ht, hu] using
        (even_tail_all_laps Q hQ hE i ⟨1, by decide⟩).2.1

theorem first152_even_low_exits (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (i : Fin 4) (j : Fin 2) :
    (seamLow (evenPhases i + 76 * j.val + 1)
      (Q (evenPhases i + 76 * j.val + 1))).2 = 0 :=
  (even_tail_all_laps Q hQ hE i j).2.2

#print axioms even_tail_all_laps
#print axioms exported_even_bounds_eq
#print axioms exported_even_bounds_length
#print axioms first152_even_terminal_bounds
#print axioms first152_even_low_exits
end N152EvenTails
