import P196.Boundaries.Seam152.CarryCoordinates.CarryCoordinates
import P196.Boundaries.Seam76.MovingCutPorts.PhysicalLeft

/-! Exact original high-carry columns at both laps of the moving cuts.
The previously proved physical triple table is reused without new arithmetic. -/
namespace N152CarryCoordinates

open Agent120.Neutral MovingWall N76CycleLift N152Audit
open N76MovingCutPorts N76MovingCutPhysical

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem high_inlet_lap (t : Nat) (j : Fin 2) :
    highInlet (t + 76 * j.val) 0 = highInlet t 0 := by
  have hj : j.val = 0 ∨ j.val = 1 := by omega
  rcases hj with hj | hj
  · simp only [hj, Nat.mul_zero, Nat.add_zero]
  · simpa only [hj, Nat.mul_one] using highInlet_shift76 t 0 0 (by decide) (by decide)

theorem high_triple_all_laps (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (i : Fin 10) (j : Fin 2) :
    let t := (leftCuts i).phase + 76 * j.val
    (coefficientAt Q t (leftColumn t), highAt Q t (leftColumn t + 1),
      highAt Q t (leftColumn t)) ∈ (leftCuts i).allowed := by
  let t := (leftCuts i).phase + 76 * j.val
  have ht0 := left_phases_lt i
  have hj := j.isLt
  have ht : t < 152 := by dsimp [t]; omega
  have hw := hQ t ht
  have he := accepted_lap_edge Q hE (leftCuts i).phase (by omega) j
  have hm : ((leftCuts i).phase + 76 * j.val) % 152 = t := Nat.mod_eq_of_lt ht
  rw [hm] at he
  have hi := high_inlet_lap (leftCuts i).phase j
  change highInlet t 0 = highInlet (leftCuts i).phase 0 at hi
  cases hs : Q t with
  | nil => simp only [hs, List.length_nil] at hw; omega
  | cons a A =>
    have hp := accepted_left_cut i a A (Q ((t + 1) % 152)) (by simpa only [hs] using he)
    have hc := coefficient_at_left Q t ht (by rw [hs]; simp)
    have h0 := high_at_left Q t ht (hE t ht)
    have h1 := high_at_offset Q t ht 1 (by omega) (hE t ht)
    dsimp only
    change (coefficientAt Q t (leftColumn t), highAt Q t (leftColumn t + 1),
      highAt Q t (leftColumn t)) ∈ _
    rw [hc, h0, h1]
    simpa only [hs, List.getD_cons_zero, List.drop_succ_cons, List.drop_zero,
      seamHigh, hi] using hp

/-- Offset0 is the whole-source high exit; offset1 is the inward carry of
the reversed remainder. Empty rows retain the non-singleton triple domain. -/
def fixedHighPorts : Fin 10 → List (Nat × Nat) := fun i =>
  #[[(0,0),(1,1)], [(0,1),(1,1)], [], [], [(0,0),(1,0)],
    [(0,0),(1,0)], [(0,0),(1,0)], [(0,0),(1,0)], [(0,0)],
    [(0,0),(1,0)]][i]

theorem fixed_high_ports_checked : ∀ i : Fin 10,
    (fixedHighPorts i).all (fun p => decide (p.1 ≤ 1) &&
      (leftCuts i).allowed.all (fun x => decide
        ((if p.1 = 0 then x.2.2 else x.2.1) = p.2))) = true := by
  decide +kernel

theorem high_fixed_all_laps (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (i : Fin 10) (j : Fin 2) (k v : Nat) (hp : (k,v) ∈ fixedHighPorts i) :
    let t := (leftCuts i).phase + 76 * j.val
    highAt Q t (leftColumn t + k) = v := by
  have ht := high_triple_all_laps Q hQ hE i j
  have hc := List.all_eq_true.mp (fixed_high_ports_checked i) (k,v) hp
  simp only [Bool.and_eq_true] at hc
  have hk : k ≤ 1 := of_decide_eq_true hc.1
  have hf := of_decide_eq_true
    (List.all_eq_true.mp hc.2 _ ht)
  dsimp only at hf ⊢
  have hcase : k = 0 ∨ k = 1 := by omega
  rcases hcase with h | h
  · simpa only [h, ite_true, Nat.add_zero] using hf
  · simpa only [h, Nat.one_ne_zero, ite_false] using hf

def highTriples (j : Fin 2) : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  List.ofFn (fun i : Fin 10 =>
    let t := (leftCuts i).phase + 76 * j.val
    (t, leftColumn t, (leftCuts i).allowed))

def exportedHighTriples : List (Nat × Nat × List (Nat × Nat × Nat)) :=
  [(7,22,[(8,1,0)]), (15,23,[(11,1,1)]),
   (22,24,[(6,0,0),(6,1,0),(15,0,1),(15,1,1)]),
   (30,25,[(0,0,0),(0,1,0),(9,1,1)]),
   (37,26,[(8,0,0)]), (45,27,[(8,0,0)]), (53,28,[(9,0,0)]),
   (60,29,[(9,0,0)]), (68,30,[(7,0,0),(7,1,0)]), (75,31,[(6,0,0)]),
   (83,32,[(8,1,0)]), (91,33,[(11,1,1)]),
   (98,34,[(6,0,0),(6,1,0),(15,0,1),(15,1,1)]),
   (106,35,[(0,0,0),(0,1,0),(9,1,1)]),
   (113,36,[(8,0,0)]), (121,37,[(8,0,0)]), (129,38,[(9,0,0)]),
   (136,39,[(9,0,0)]), (144,40,[(7,0,0),(7,1,0)]), (151,41,[(6,0,0)])]

theorem exported_high_triples_eq :
    exportedHighTriples = highTriples ⟨0, by decide⟩ ++ highTriples ⟨1, by decide⟩ := by
  decide +kernel

private theorem high_triple_from_table (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (j : Fin 2) (t c : Nat) (D : List (Nat × Nat × Nat))
    (hm : (t,c,D) ∈ highTriples j) :
    (coefficientAt Q t c, highAt Q t (c+1), highAt Q t c) ∈ D := by
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
  have ht : (leftCuts i).phase + 76 * j.val = t := congrArg Prod.fst hi
  have hc : leftColumn ((leftCuts i).phase + 76 * j.val) = c :=
    congrArg (fun p : Nat × Nat × List (Nat × Nat × Nat) => p.2.1) hi
  have hd : (leftCuts i).allowed = D :=
    congrArg (fun p : Nat × Nat × List (Nat × Nat × Nat) => p.2.2) hi
  have hp := high_triple_all_laps Q hQ hE i j
  dsimp only at hp
  rw [hd, hc, ht] at hp
  exact hp

theorem first152_high_triples (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t c : Nat) (D : List (Nat × Nat × Nat))
    (hm : (t,c,D) ∈ exportedHighTriples) :
    (coefficientAt Q t c, highAt Q t (c+1), highAt Q t c) ∈ D := by
  rw [exported_high_triples_eq] at hm
  rcases List.mem_append.mp hm with h | h
  · exact high_triple_from_table Q hQ hE ⟨0, by decide⟩ t c D h
  · exact high_triple_from_table Q hQ hE ⟨1, by decide⟩ t c D h

def highFixedRows (j : Fin 2) : List (Nat × Nat × Nat) :=
  (List.ofFn (fun i : Fin 10 =>
    let t := (leftCuts i).phase + 76 * j.val
    (fixedHighPorts i).map (fun p => (t, leftColumn t + p.1, p.2)))).flatten

def exportedHighFixedRows : List (Nat × Nat × Nat) :=
  [(7,22,0), (7,23,1), (15,23,1), (15,24,1), (37,26,0), (37,27,0),
   (45,27,0), (45,28,0), (53,28,0), (53,29,0), (60,29,0), (60,30,0),
   (68,30,0), (75,31,0), (75,32,0),
   (83,32,0), (83,33,1), (91,33,1), (91,34,1), (113,36,0), (113,37,0),
   (121,37,0), (121,38,0), (129,38,0), (129,39,0), (136,39,0), (136,40,0),
   (144,40,0), (151,41,0), (151,42,0)]

theorem exported_high_fixed_eq :
    exportedHighFixedRows = highFixedRows ⟨0, by decide⟩ ++ highFixedRows ⟨1, by decide⟩ := by
  decide +kernel

private theorem high_fixed_from_table (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (j : Fin 2) (t c v : Nat) (hm : (t,c,v) ∈ highFixedRows j) :
    highAt Q t c = v := by
  obtain ⟨row, hr, hm⟩ := List.mem_flatten.mp hm
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hr
  rw [← hi] at hm
  obtain ⟨p, hp, he⟩ := List.mem_map.mp hm
  have ht : (leftCuts i).phase + 76 * j.val = t := congrArg Prod.fst he
  have hc : leftColumn ((leftCuts i).phase + 76 * j.val) + p.1 = c :=
    congrArg (fun r : Nat × Nat × Nat => r.2.1) he
  have hv : p.2 = v := congrArg (fun r : Nat × Nat × Nat => r.2.2) he
  have hf := high_fixed_all_laps Q hQ hE i j p.1 p.2 hp
  dsimp only at hf
  rw [hc, ht, hv] at hf
  exact hf

theorem first152_high_fixed (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t c v : Nat) (hm : (t,c,v) ∈ exportedHighFixedRows) :
    highAt Q t c = v := by
  rw [exported_high_fixed_eq] at hm
  rcases List.mem_append.mp hm with h | h
  · exact high_fixed_from_table Q hQ hE ⟨0, by decide⟩ t c v h
  · exact high_fixed_from_table Q hQ hE ⟨1, by decide⟩ t c v h

theorem exported_high_sizes :
    exportedHighTriples.length = 20 ∧ exportedHighFixedRows.length = 30 := by
  decide +kernel

#print axioms high_triple_all_laps
#print axioms fixed_high_ports_checked
#print axioms high_fixed_all_laps
#print axioms exported_high_triples_eq
#print axioms first152_high_triples
#print axioms exported_high_fixed_eq
#print axioms first152_high_fixed
#print axioms exported_high_sizes
end N152CarryCoordinates
