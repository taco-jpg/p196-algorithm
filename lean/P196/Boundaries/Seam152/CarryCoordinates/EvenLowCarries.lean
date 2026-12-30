import P196.Boundaries.Seam152.CarryCoordinates.CarryCoordinates
import P196.Boundaries.Seam152.EvenTails.N152EvenTails

/-! Numerical coordinates for the separately proved even successor low exits.
The parent result supplies the genuine two-lap transport; it is not repeated. -/
namespace N152CarryCoordinates

open MovingWall N152Audit N76MovingCutPhysical

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem even_low_all_laps (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (i : Fin 4) (j : Fin 2) :
    let n := evenPhases i + 76 * j.val + 1
    lowAt Q n (rightColumn n) = 0 := by
  let n := evenPhases i + 76 * j.val + 1
  have hi := even_next_phases_lt i
  have hj := j.isLt
  have hn : n < 152 := by dsimp [n]; omega
  change lowAt Q n (rightColumn n) = 0
  rw [low_at_right Q n hn (hQ n hn)]
  exact N152EvenTails.first152_even_low_exits Q hQ hE i j

def evenLowRows (j : Fin 2) : List (Nat × Nat × Nat) :=
  List.ofFn (fun i : Fin 4 =>
    let n := evenPhases i + 76 * j.val + 1
    (n, rightColumn n, 0))

def exportedEvenLowRows : List (Nat × Nat × Nat) :=
  [(23,43,0), (31,44,0), (61,48,0), (69,49,0),
   (99,53,0), (107,54,0), (137,58,0), (145,59,0)]

theorem exported_even_low_eq :
    exportedEvenLowRows = evenLowRows ⟨0, by decide⟩ ++ evenLowRows ⟨1, by decide⟩ := by
  decide +kernel

theorem exported_even_low_length : exportedEvenLowRows.length = 8 := by decide +kernel

private theorem even_low_from_table (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (j : Fin 2) (t c v : Nat) (hm : (t,c,v) ∈ evenLowRows j) :
    lowAt Q t c = v := by
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hm
  have ht : evenPhases i + 76 * j.val + 1 = t := congrArg Prod.fst hi
  have hc : rightColumn (evenPhases i + 76 * j.val + 1) = c :=
    congrArg (fun r : Nat × Nat × Nat => r.2.1) hi
  have hv : 0 = v := congrArg (fun r : Nat × Nat × Nat => r.2.2) hi
  have hp := even_low_all_laps Q hQ hE i j
  dsimp only at hp
  rw [hc, ht, hv] at hp
  exact hp

theorem first152_even_low (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t c v : Nat) (hm : (t,c,v) ∈ exportedEvenLowRows) : lowAt Q t c = v := by
  rw [exported_even_low_eq] at hm
  rcases List.mem_append.mp hm with h | h
  · exact even_low_from_table Q hQ hE ⟨0, by decide⟩ t c v h
  · exact even_low_from_table Q hQ hE ⟨1, by decide⟩ t c v h

#print axioms even_low_all_laps
#print axioms exported_even_low_eq
#print axioms exported_even_low_length
#print axioms first152_even_low
end N152CarryCoordinates
