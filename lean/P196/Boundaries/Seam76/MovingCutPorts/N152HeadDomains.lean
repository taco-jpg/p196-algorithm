import P196.Boundaries.Seam76.MovingCutPorts.PhysicalLeft
import P196.Boundaries.Seam152.CycleLift.Lift

/-! Actual moving-cut head restrictions for both genuine N152 laps.
The existing physical triple theorem is imported. The second lap uses
original checker transport on the same source and target lists. -/
namespace N152HeadDomains

open MovingWall N76CycleLift N152Audit N76MovingCutPorts N76MovingCutPhysical

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def headRows : Fin 10 → Nat × List Nat := fun i =>
  #[(7, [8]), (15, [11]), (22, [6, 15]), (30, [0, 9]), (37, [8]),
    (45, [8]), (53, [9]), (60, [9]), (68, [7]), (75, [6])][i]

theorem head_rows_checked : ∀ i : Fin 10,
    (headRows i).1 = (leftCuts i).phase ∧
    (leftCuts i).allowed.all (fun p => decide (p.1 ∈ (headRows i).2)) = true := by
  decide +kernel

private theorem head_from_actual (i : Fin 10) (S Z : List Nat)
    (hne : S ≠ [])
    (hE : mwedgeOK 10 (localEdge (leftCuts i).phase S Z) = true) :
    S.getD 0 0 ∈ (headRows i).2 := by
  cases S with
  | nil => exact False.elim (hne rfl)
  | cons a A =>
    have ht := accepted_left_cut i a A Z hE
    have hm := List.all_eq_true.mp (head_rows_checked i).2 _ ht
    exact of_decide_eq_true hm

private theorem nonempty (Q : Nat → List Nat) (hQ : Width18 Q)
    (t : Nat) (ht : t < 152) : Q t ≠ [] := by
  intro h
  have hw := hQ t ht
  simp only [h, List.length_nil] at hw
  omega

private theorem actual_local (Q : Nat → List Nat)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t : Nat) (ht : t < 152) :
    mwedgeOK 10 (localEdge t (Q t) (Q ((t + 1) % 152))) = true := by
  simpa only [edge152, localEdge, Nat.mod_eq_of_lt ht] using hE t ht

theorem first_lap_head (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (i : Fin 10) : (Q (leftCuts i).phase).getD 0 0 ∈ (headRows i).2 := by
  have ht := left_phases_lt i
  exact head_from_actual i _ _ (nonempty Q hQ _ (by omega))
    (actual_local Q hE _ (by omega))

theorem second_lap_head (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (i : Fin 10) : (Q ((leftCuts i).phase + 76)).getD 0 0 ∈ (headRows i).2 := by
  let t := (leftCuts i).phase
  have ht : t < 76 := left_phases_lt i
  have hnext : t + 76 < 152 := by omega
  have he := actual_local Q hE (t + 76) hnext
  have hb := first152_seams_bounded Q hE (t + 76) hnext
  have hs := localEdge_shift76_variable t (by omega)
    (Q (t + 76)) (Q ((t + 76 + 1) % 152)) hb
  exact head_from_actual i _ _ (nonempty Q hQ _ hnext) (hs.mp he)

def headTable152 : List (Nat × List Nat) :=
  List.ofFn headRows ++ List.ofFn (fun i : Fin 10 => ((headRows i).1 + 76, (headRows i).2))

def exportedHeadTable152 : List (Nat × List Nat) :=
  [(7, [8]), (15, [11]), (22, [6, 15]), (30, [0, 9]), (37, [8]),
   (45, [8]), (53, [9]), (60, [9]), (68, [7]), (75, [6]),
   (83, [8]), (91, [11]), (98, [6, 15]), (106, [0, 9]), (113, [8]),
   (121, [8]), (129, [9]), (136, [9]), (144, [7]), (151, [6])]

theorem exported_head_table_eq : exportedHeadTable152 = headTable152 := by
  decide +kernel

theorem exported_head_table_length : exportedHeadTable152.length = 20 := by
  decide +kernel

theorem exported_head_row_valid (t : Nat) (D : List Nat)
    (hm : (t, D) ∈ exportedHeadTable152) :
    t < 152 ∧ D ≠ [] ∧ ∀ x ∈ D, x ≤ 18 := by
  have hc : exportedHeadTable152.all (fun p => decide
      (p.1 < 152 ∧ p.2 ≠ [] ∧ ∀ x ∈ p.2, x ≤ 18)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc (t, D) hm)

/-- All20 literal head domains follow from the actual N152 checks.
The last row uses the genuine phase151 edge into Q0; Q76 is never equated toQ0. -/
theorem first152_head_domains (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t : Nat) (D : List Nat) (hm : (t, D) ∈ exportedHeadTable152) :
    (Q t).getD 0 0 ∈ D := by
  rw [exported_head_table_eq] at hm
  rcases List.mem_append.mp hm with h | h
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    have ht : (headRows i).1 = t := congrArg Prod.fst hi
    have hd : (headRows i).2 = D := congrArg Prod.snd hi
    have hp : (leftCuts i).phase = t := (head_rows_checked i).1.symm.trans ht
    simpa only [hp, hd] using first_lap_head Q hQ hE i
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
    have ht : (headRows i).1 + 76 = t := congrArg Prod.fst hi
    have hd : (headRows i).2 = D := congrArg Prod.snd hi
    have hp : (leftCuts i).phase + 76 = t := by
      rw [← (head_rows_checked i).1]
      exact ht
    simpa only [hp, hd] using second_lap_head Q hQ hE i

#print axioms head_rows_checked
#print axioms first_lap_head
#print axioms second_lap_head
#print axioms exported_head_table_eq
#print axioms exported_head_table_length
#print axioms exported_head_row_valid
#print axioms first152_head_domains

end N152HeadDomains
