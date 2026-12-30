import P196.Boundaries.Seam76.MovingCutPorts.OddGeometry

namespace N76MovingCutPhysical
open MovingWall N76AssemblyMod11 N76CycleLift N76Construction N76MovingCutPorts

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem accepted_odd_cut_canonical (i : Fin 6) (Q A W : List Nat) (y : Nat)
    (hE : mwedgeOK 10 (localEdge (oddCuts i).phase Q (A ++ [y])) = true)
    (hN : mwedgeOK 10 (localEdge (oddNextPhase i) (A ++ [y]) W) = true) :
    (seamLow (oddCuts i).phase Q).2 = 0 ∧ y = (oddCuts i).forcedTail ∧
      (seamLow (oddNextPhase i) (A ++ [y])).2 = (oddCuts i).forcedNextExit := by
  let t := (oddCuts i).phase
  let u := oddNextPhase i
  have ht : t < 456 := by have h := odd_phases_lt i; dsimp [t]; omega
  have hu : u < 456 := by have h := Nat.mod_lt ((oddCuts i).phase + 1) (by decide : 0 < 76); dsimp [u, oddNextPhase]; omega
  have hQ := ((accepted_iff_nextSeam t ht Q (A ++ [y])).mp hE).1.1
  have hZ := ((accepted_iff_nextSeam u hu (A ++ [y]) W).mp hN).1.1
  have hA : ∀ x ∈ A, x ≤ 18 := by
    intro x hx; exact hZ x (by simp [hx])
  have hlo := seamLow_exit_le t Q hQ
  have hhi := seamHigh_exit_le t Q hQ
  have hnlo := seamLow_exit_le u (A ++ [y]) hZ
  have hnhi := seamHigh_exit_le u (A ++ [y]) hZ
  obtain ⟨hfr, hgl, hgr, hgi, hports⟩ := actual_odd_frames i
  change targetRight t = [] at hfr
  change targetLeft u = [] at hgl
  change targetRight u = [(oddCuts i).nextTarget] at hgr
  change highInlet u 0 = (oddCuts i).nextHighIn at hgi
  obtain ⟨hfleft, hflow, hfright, hadd, _, _, _⟩ :=
    hports ⟨(seamLow t Q).2, by omega⟩ ⟨(seamHigh t Q).2, by omega⟩
  rw [portLeft_actual (oddCuts i).phase _ hhi] at hfleft
  simp only [portLow_actual (oddCuts i).phase _ hlo] at hflow
  simp only [portRight_actual (oddCuts i).phase _ hlo] at hfright
  simp only [portLow_actual (oddCuts i).phase _ hlo, portRight_actual (oddCuts i).phase _ hlo] at hadd
  obtain ⟨_, _, _, _, hglow, hgleft, hgright⟩ :=
    hports ⟨(seamLow u (A ++ [y])).2, by omega⟩
      ⟨(seamHigh u (A ++ [y])).2, by omega⟩
  simp only [portLow_actual (oddNextPhase i) _ hnlo] at hglow
  simp only [portLeft_actual (oddNextPhase i) _ hnhi] at hgleft
  simp only [portRight_actual (oddNextPhase i) _ hnlo] at hgright
  have hw0 := ((localEdge_iff_window_variable t ht Q (A ++ [y]) hQ).mp hE).2.1
  have hw1 := ((localEdge_iff_window_variable u hu (A ++ [y]) W hZ).mp hN).2.1
  unfold middleOut targetMiddle at hw0 hw1
  rw [hflow, hfleft, hfright, hfr] at hw0
  simp only [List.nil_append, List.append_nil] at hw0
  rw [hglow, hgleft, hgright, hgl, hgr] at hw1
  simp only [List.nil_append, List.append_nil, List.singleton_append] at hw1
  have hlast := congrArg List.getLast? hw1
  simp only [List.getLast?_append, List.getLast?_singleton, Option.or_some] at hlast
  have hproj := odd_two_window_projection i Q A y (lowInlet t) (highInlet t 0)
    (lowInlet u) ((lowHead t (seamLow t Q).2).headD 0)
    ((highRight t (seamLow t Q).2).headD 0)
    ((highLeft u (seamHigh u (A ++ [y])).2).headD 0)
    (targetLeft t) hQ hA (lowInlet_le t) (lowInlet_le u)
    (by simpa only [norm_eq_actual, seamLow] using hadd)
    (by simpa only [norm_eq_actual, seamLow, seamHigh] using hw0)
    (by simpa only [norm_eq_actual, seamLow, seamHigh, hgi] using hlast)
  simpa only [norm_eq_actual, seamLow] using hproj

/-- Two consecutive actual original edges suffice, including the75-to76
boundary. No equality between a phase76 seam and phase0 seam is assumed. -/
theorem accepted_odd_cut (i : Fin 6) (Q A W : List Nat) (y : Nat)
    (hE : mwedgeOK 10 (localEdge (oddCuts i).phase Q (A ++ [y])) = true)
    (hN : mwedgeOK 10 (localEdge ((oddCuts i).phase + 1) (A ++ [y]) W) = true) :
    (seamLow (oddCuts i).phase Q).2 = 0 ∧ y = (oddCuts i).forcedTail ∧
      (seamLow ((oddCuts i).phase + 1) (A ++ [y])).2 = (oddCuts i).forcedNextExit := by
  have hn := next_phase_mod76 (oddCuts i).phase (odd_phases_lt i) (A ++ [y]) W hN
  have hp := accepted_odd_cut_canonical i Q A W y hE hn
  simpa only [oddNextPhase, next_low_mod76 _ (odd_phases_lt i)] using hp

#print axioms accepted_odd_cut_canonical
#print axioms accepted_odd_cut
end N76MovingCutPhysical
