import P196.Boundaries.Seam76.MovingCutPorts.PhysicalOdd
import P196.Boundaries.Seam152.CycleLift.Lift

/-! Exact last-coefficient exports from the proved odd moving cuts in both
genuine N152 laps. The phase151 return is kept distinct from the phase75
interface, and the next absolute152 edge comes from the original lift. -/
namespace N152OddTails

open MovingWall N76CycleLift N152Audit N76MovingCutPorts N76MovingCutPhysical

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem local_all456 (Q : Nat → List Nat)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t : Nat) (ht : t < 456) :
    mwedgeOK 10 (localEdge t (Q (t % 152)) (Q ((t + 1) % 152))) = true :=
  all456_from_first152 Q hE t ht

private theorem lap_edge (Q : Nat → List Nat)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t : Nat) (ht : t ≤ 76) (j : Fin 2) :
    mwedgeOK 10 (localEdge t (Q ((t + 76 * j.val) % 152))
      (Q ((t + 76 * j.val + 1) % 152))) = true := by
  have hj : j.val = 0 ∨ j.val = 1 := by omega
  rcases hj with hj | hj
  · simpa only [hj, Nat.mul_zero, Nat.add_zero] using
      local_all456 Q hE t (by omega)
  · have he := local_all456 Q hE (t + 76) (by omega)
    have hb := first152_seams_bounded Q hE ((t + 76) % 152)
      (Nat.mod_lt _ (by decide))
    have hs := localEdge_shift76_variable t (by omega)
      (Q ((t + 76) % 152)) (Q ((t + 76 + 1) % 152)) hb
    simpa only [hj, Nat.mul_one] using hs.mp he

private theorem terminal_form (S : List Nat) (h : S.length = 18) :
    S = S.take 17 ++ [S.getD 17 0] := by
  have hi : 17 < S.length := by omega
  have hf : S.take 18 = S.take 17 ++ [S.getD 17 0] := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] using List.take_succ_eq_append_getElem hi
  rw [List.take_of_length_le (by omega)] at hf
  exact hf

/-- Each odd moving cut fixes the actual next seam's last coefficient in
either lap. The final case obtains Q0 from the actual phase151 edge and
uses the lifted phase152 edge on Q0, without equating Q76 to Q0. -/
theorem odd_tail_all_laps (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (i : Fin 6) (j : Fin 2) :
    (Q (((oddCuts i).phase + 76 * j.val + 1) % 152)).getD 17 0 =
      (oddCuts i).forcedTail := by
  let t := (oddCuts i).phase
  let n := (t + 76 * j.val + 1) % 152
  have ht : t < 76 := odd_phases_lt i
  have hn : n < 152 := Nat.mod_lt _ (by decide)
  have hform := terminal_form (Q n) (hQ n hn)
  have he0 := lap_edge Q hE t (by omega) j
  have he1 := lap_edge Q hE (t + 1) (by omega) j
  have hind : t + 1 + 76 * j.val = t + 76 * j.val + 1 := by omega
  rw [hind] at he1
  change mwedgeOK 10 (localEdge t (Q ((t + 76 * j.val) % 152)) (Q n)) = true at he0
  change mwedgeOK 10 (localEdge (t + 1) (Q n)
    (Q ((t + 76 * j.val + 1 + 1) % 152))) = true at he1
  rw [hform] at he0 he1
  have hp := accepted_odd_cut i (Q ((t + 76 * j.val) % 152))
    ((Q n).take 17) (Q ((t + 76 * j.val + 1 + 1) % 152))
    ((Q n).getD 17 0) he0 he1
  exact hp.2.1

def tailTable152 : List (Nat × Nat) :=
  List.ofFn (fun i : Fin 6 => (((oddCuts i).phase + 1) % 152, (oddCuts i).forcedTail)) ++
  List.ofFn (fun i : Fin 6 => (((oddCuts i).phase + 76 + 1) % 152, (oddCuts i).forcedTail))

def exportedTailTable152 : List (Nat × Nat) :=
  [(8,10), (16,10), (38,4), (46,10), (54,10), (76,4),
   (84,10), (92,10), (114,4), (122,10), (130,10), (0,4)]

theorem exported_tail_table_eq : exportedTailTable152 = tailTable152 := by decide +kernel

theorem exported_tail_table_length : exportedTailTable152.length = 12 := by decide +kernel

theorem exported_tail_row_bounds (t y : Nat) (hm : (t,y) ∈ exportedTailTable152) :
    t < 152 ∧ y ≤ 18 := by
  have hc : exportedTailTable152.all (fun p => decide (p.1 < 152 ∧ p.2 ≤ 18)) = true :=
    by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hc (t,y) hm)

theorem first152_terminal_equalities (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t y : Nat) (hm : (t,y) ∈ exportedTailTable152) : (Q t).getD 17 0 = y := by
  rw [exported_tail_table_eq] at hm
  rcases List.mem_append.mp hm with hm | hm
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
    have ht : ((oddCuts i).phase + 1) % 152 = t := congrArg Prod.fst hi
    have hy : (oddCuts i).forcedTail = y := congrArg Prod.snd hi
    simpa only [Nat.mul_zero, Nat.add_zero, ht, hy] using
      odd_tail_all_laps Q hQ hE i ⟨0, by decide⟩
  · obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
    have ht : ((oddCuts i).phase + 76 + 1) % 152 = t := congrArg Prod.fst hi
    have hy : (oddCuts i).forcedTail = y := congrArg Prod.snd hi
    simpa only [Nat.mul_one, ht, hy] using
      odd_tail_all_laps Q hQ hE i ⟨1, by decide⟩

theorem initial_tail_four (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true) :
    (Q 0).getD 17 0 = 4 :=
  first152_terminal_equalities Q hQ hE 0 4 (by decide +kernel)

#print axioms odd_tail_all_laps
#print axioms exported_tail_table_eq
#print axioms exported_tail_table_length
#print axioms exported_tail_row_bounds
#print axioms first152_terminal_equalities
#print axioms initial_tail_four
end N152OddTails
