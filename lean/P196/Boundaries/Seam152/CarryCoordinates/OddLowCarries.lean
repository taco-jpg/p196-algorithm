import P196.Boundaries.Seam152.CarryCoordinates.CarryCoordinates
import P196.Boundaries.Seam76.MovingCutPorts.PhysicalOdd

/-! Actual low-carry columns from the existing odd two-window theorem.
The absolute152 successor is normalized at phase0 only after proved transport. -/
namespace N152CarryCoordinates

open MovingWall N76CycleLift N152Audit N76MovingCutPorts N76MovingCutPhysical

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem terminal_form (S : List Nat) (h : S.length = 18) :
    S = S.take 17 ++ [S.getD 17 0] := by
  have hi : 17 < S.length := by omega
  have hf : S.take 18 = S.take 17 ++ [S.getD 17 0] := by
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi,
      Option.getD_some] using List.take_succ_eq_append_getElem hi
  rw [List.take_of_length_le (by omega)] at hf
  exact hf

/-- Both carries are actual full-source normalizations at their own original
numerical cuts. At the last odd cut they are a_151_59 and a_0_40. -/
theorem odd_low_all_laps (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (i : Fin 6) (j : Fin 2) :
    let s := ((oddCuts i).phase + 76 * j.val) % 152
    let n := ((oddCuts i).phase + 76 * j.val + 1) % 152
    lowAt Q s (rightColumn s) = 0 ∧
      lowAt Q n (rightColumn n) = (oddCuts i).forcedNextExit := by
  let t := (oddCuts i).phase
  let s := (t + 76 * j.val) % 152
  let n := (t + 76 * j.val + 1) % 152
  have ht : t < 76 := odd_phases_lt i
  have hs : s < 152 := Nat.mod_lt _ (by decide)
  have hn : n < 152 := Nat.mod_lt _ (by decide)
  have hform := terminal_form (Q n) (hQ n hn)
  have he0 := accepted_lap_edge Q hE t (by omega) j
  have he1 := accepted_lap_edge Q hE (t + 1) (by omega) j
  have hind : t + 1 + 76 * j.val = t + 76 * j.val + 1 := by omega
  rw [hind] at he1
  change mwedgeOK 10 (localEdge t (Q s) (Q n)) = true at he0
  change mwedgeOK 10 (localEdge (t + 1) (Q n)
    (Q ((t + 76 * j.val + 1 + 1) % 152))) = true at he1
  rw [hform] at he0 he1
  have hp := accepted_odd_cut i (Q s) ((Q n).take 17)
    (Q ((t + 76 * j.val + 1 + 1) % 152)) ((Q n).getD 17 0) he0 he1
  have hsource : (seamLow t (Q s)).2 = 0 := hp.1
  have hnext : (seamLow (t + 1) (Q n)).2 = (oddCuts i).forcedNextExit := by
    rw [hform]
    exact hp.2.2
  have hsl := low_phase_lap t (by omega) j (Q s)
  have hnl := low_phase_lap (t + 1) (by omega) j (Q n)
  rw [hind] at hnl
  change seamLow s (Q s) = seamLow t (Q s) at hsl
  change seamLow n (Q n) = seamLow (t + 1) (Q n) at hnl
  change lowAt Q s (rightColumn s) = 0 ∧
    lowAt Q n (rightColumn n) = (oddCuts i).forcedNextExit
  rw [low_at_right Q s hs (hQ s hs), low_at_right Q n hn (hQ n hn), hsl, hnl]
  exact ⟨hsource, hnext⟩

def oddLowRows (j : Fin 2) : List (Nat × Nat × Nat) :=
  (List.ofFn (fun i : Fin 6 =>
    let s := ((oddCuts i).phase + 76 * j.val) % 152
    let n := ((oddCuts i).phase + 76 * j.val + 1) % 152
    [(s, rightColumn s, 0), (n, rightColumn n, (oddCuts i).forcedNextExit)])).flatten

def exportedOddLowRows : List (Nat × Nat × Nat) :=
  [(7,40,0), (8,41,1), (15,41,0), (16,42,1), (37,44,0), (38,45,0),
   (45,45,0), (46,46,1), (53,46,0), (54,47,1), (75,49,0), (76,50,0),
   (83,50,0), (84,51,1), (91,51,0), (92,52,1), (113,54,0), (114,55,0),
   (121,55,0), (122,56,1), (129,56,0), (130,57,1), (151,59,0), (0,40,0)]

theorem exported_odd_low_eq :
    exportedOddLowRows = oddLowRows ⟨0, by decide⟩ ++ oddLowRows ⟨1, by decide⟩ := by
  decide +kernel

theorem exported_odd_low_length : exportedOddLowRows.length = 24 := by decide +kernel

private theorem odd_low_from_table (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (j : Fin 2) (t c v : Nat) (hm : (t,c,v) ∈ oddLowRows j) :
    lowAt Q t c = v := by
  obtain ⟨row, hr, hm⟩ := List.mem_flatten.mp hm
  obtain ⟨i, hi⟩ := List.mem_ofFn.mp hr
  rw [← hi] at hm
  simp only [List.mem_cons, List.mem_nil_iff, or_false] at hm
  have hp := odd_low_all_laps Q hQ hE i j
  dsimp only at hp
  rcases hm with h | h
  · have ht : t = ((oddCuts i).phase + 76 * j.val) % 152 := congrArg Prod.fst h
    have hc : c = rightColumn (((oddCuts i).phase + 76 * j.val) % 152) :=
      congrArg (fun r : Nat × Nat × Nat => r.2.1) h
    have hv : v = 0 := congrArg (fun r : Nat × Nat × Nat => r.2.2) h
    simpa only [ht, hc, hv] using hp.1
  · have ht : t = ((oddCuts i).phase + 76 * j.val + 1) % 152 := congrArg Prod.fst h
    have hc : c = rightColumn (((oddCuts i).phase + 76 * j.val + 1) % 152) :=
      congrArg (fun r : Nat × Nat × Nat => r.2.1) h
    have hv : v = (oddCuts i).forcedNextExit :=
      congrArg (fun r : Nat × Nat × Nat => r.2.2) h
    simpa only [ht, hc, hv] using hp.2

theorem first152_odd_low (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true)
    (t c v : Nat) (hm : (t,c,v) ∈ exportedOddLowRows) : lowAt Q t c = v := by
  rw [exported_odd_low_eq] at hm
  rcases List.mem_append.mp hm with h | h
  · exact odd_low_from_table Q hQ hE ⟨0, by decide⟩ t c v h
  · exact odd_low_from_table Q hQ hE ⟨1, by decide⟩ t c v h

theorem actual_return_low (Q : Nat → List Nat) (hQ : Width18 Q)
    (hE : ∀ t, t < 152 → mwedgeOK 10 (edge152 Q t) = true) :
    lowAt Q 151 59 = 0 ∧ lowAt Q 0 40 = 0 := by
  exact ⟨first152_odd_low Q hQ hE 151 59 0 (by decide +kernel),
    first152_odd_low Q hQ hE 0 40 0 (by decide +kernel)⟩

#print axioms odd_low_all_laps
#print axioms exported_odd_low_eq
#print axioms exported_odd_low_length
#print axioms first152_odd_low
#print axioms actual_return_low
end N152CarryCoordinates
