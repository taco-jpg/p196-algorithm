import P196.Boundaries.Seam76.MovingCutPorts.EvenGeometry

namespace N76MovingCutPhysical
open MovingWall N76AssemblyMod11 N76CycleLift N76Construction N76MovingCutPorts

set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- The actual stationary odd edge immediately after an even moving cut
forces its source's entire low normalization to exit at zero. -/
theorem even_next_low_zero (i : Fin 4) (Q Z : List Nat)
    (hE : mwedgeOK 10 (localEdge (evenPhases i + 1) Q Z) = true) :
    (seamLow (evenPhases i + 1) Q).2 = 0 := by
  let u := evenPhases i + 1
  have hu : u < 456 := by have h := even_next_phases_lt i; dsimp [u]; omega
  have hQ := ((accepted_iff_nextSeam u hu Q Z).mp hE).1.1
  have hlo := seamLow_exit_le u Q hQ
  have hhi := seamHigh_exit_le u Q hQ
  obtain ⟨_, _, hleft, hright, hports⟩ := actual_even_frames i
  change targetLeft u = [] at hleft
  change targetRight u = [(targetRight u).headD 0] at hright
  obtain ⟨_, _, _, hpLeft, hpLow, hpRight, hpSum⟩ :=
    hports ⟨(seamLow u Q).2, by omega⟩ ⟨(seamHigh u Q).2, by omega⟩
  simp only [portLeft_actual (evenPhases i + 1) _ hhi] at hpLeft
  simp only [portLow_actual (evenPhases i + 1) _ hlo] at hpLow
  simp only [portRight_actual (evenPhases i + 1) _ hlo] at hpRight
  simp only [portLow_actual (evenPhases i + 1) _ hlo,
    portRight_actual (evenPhases i + 1) _ hlo] at hpSum
  have hw := ((localEdge_iff_window_variable u hu Q Z hQ).mp hE).2.1
  unfold middleOut targetMiddle at hw
  rw [hpLow, hpLeft, hpRight, hleft, hright] at hw
  simp only [List.nil_append] at hw
  have hlen : (seamLow u Q).1.length = (seamHigh u Q).1.reverse.length := by
    simp only [seamLow_length, List.length_reverse, seamHigh_length]
  rw [List.zipWith_append hlen] at hw
  have hlast := congrArg List.getLast? hw
  simp [List.getLast?_append] at hlast
  apply hpSum.mp
  simpa [WidthFour.actualFrame] using hlast

/-- The complete original even window gives its successor's exact terminal
coefficient, with the actual low exit of the entire source. -/
theorem accepted_even_tail (i : Fin 4) (A D : List Nat) (b z : Nat)
    (hE : mwedgeOK 10 (localEdge (evenPhases i) (A ++ [b]) (D ++ [z])) = true) :
    z = (seamLow (evenPhases i) (A ++ [b])).2 + digit b 1 := by
  let t := evenPhases i
  have ht : t < 456 := by have h := even_next_phases_lt i; dsimp [t]; omega
  have hQ := ((accepted_iff_nextSeam t ht (A ++ [b]) (D ++ [z])).mp hE).1.1
  have hlo := seamLow_exit_le t (A ++ [b]) hQ
  have hhi := seamHigh_exit_le t (A ++ [b]) hQ
  obtain ⟨hin, hright, _, _, hports⟩ := actual_even_frames i
  change highInlet t 0 = 1 at hin
  change targetRight t = [] at hright
  obtain ⟨hpLow, hpLeft, hpRight, _, _, _, _⟩ :=
    hports ⟨(seamLow t (A ++ [b])).2, by omega⟩
      ⟨(seamHigh t (A ++ [b])).2, by omega⟩
  simp only [portLow_actual (evenPhases i) _ hlo] at hpLow
  simp only [portLeft_actual (evenPhases i) _ hhi] at hpLeft
  simp only [portRight_actual (evenPhases i) _ hlo] at hpRight
  have hh : (seamHigh t (A ++ [b])).1.reverse =
      (Agent120.Neutral.norm 10 A.reverse (carry b 1)).1.reverse ++ [digit b 1] := by
    simp only [seamHigh, hin, List.reverse_append, List.reverse_cons,
      List.reverse_nil, List.nil_append, List.singleton_append,
      Agent120.Neutral.norm, carry, digit]
  have hw := ((localEdge_iff_window_variable t ht (A ++ [b]) (D ++ [z]) hQ).mp hE).2.1
  unfold middleOut targetMiddle at hw
  rw [hpLow, hpLeft, hpRight, hright, hh] at hw
  simp only [List.append_nil, List.singleton_append, ← List.cons_append] at hw
  have hlen : (seamLow t (A ++ [b])).1.length =
      (((highLeft t (seamHigh t (A ++ [b])).2).headD 0) ::
        (Agent120.Neutral.norm 10 A.reverse (carry b 1)).1.reverse).length := by
    simp only [seamLow_length, List.length_append, List.length_singleton,
      List.length_cons, List.length_nil, List.length_reverse, Agent120.Neutral.norm_length]
  rw [List.zipWith_append hlen] at hw
  have hlast := congrArg List.getLast? hw
  simp [List.getLast?_append] at hlast
  exact hlast.symm

/-- Genuine consecutive original edges at22,30,60,68 exclude terminal18
in the source and force the successor terminal at most9. Both incoming
prefix carries are derived from the corresponding whole source rows. -/
theorem accepted_even_cut (i : Fin 4) (A D W : List Nat) (b z : Nat)
    (hE : mwedgeOK 10 (localEdge (evenPhases i) (A ++ [b]) (D ++ [z])) = true)
    (hN : mwedgeOK 10 (localEdge (evenPhases i + 1) (D ++ [z]) W) = true) :
    b ≠ 18 ∧ z ≤ 9 ∧ (seamLow (evenPhases i + 1) (D ++ [z])).2 = 0 := by
  let t := evenPhases i
  have ht : t + 1 < 456 := by have h := even_next_phases_lt i; dsimp [t]; omega
  have hQ := ((accepted_iff_nextSeam t (by omega) (A ++ [b]) (D ++ [z])).mp hE).1.1
  have hZ := ((accepted_iff_nextSeam (t + 1) ht (D ++ [z]) W).mp hN).1.1
  have hb : b ≤ 18 := hQ b (by simp)
  have hA : ∀ x ∈ A, x ≤ 18 := by intro x hx; exact hQ x (by simp [hx])
  have hD : ∀ x ∈ D, x ≤ 18 := by intro x hx; exact hZ x (by simp [hx])
  let c := (Agent120.Neutral.norm 10 A (lowInlet t)).2
  let d := (Agent120.Neutral.norm 10 D (lowInlet (t + 1))).2
  have hc : c ≤ 1 := Agent120.Neutral.norm_carry_le_one 10 (by decide) A _ hA (lowInlet_le t)
  have hd : d ≤ 1 := Agent120.Neutral.norm_carry_le_one 10 (by decide) D _ hD (lowInlet_le (t + 1))
  have hlo : (seamLow t (A ++ [b])).2 = carry b c := by
    simp only [seamLow, Agent120.Neutral.norm_append, Agent120.Neutral.norm,
      carry, c]
  have hnext : (seamLow (t + 1) (D ++ [z])).2 = carry z d := by
    simp only [seamLow, Agent120.Neutral.norm_append, Agent120.Neutral.norm,
      carry, d]
  have htail := accepted_even_tail i A D b z hE
  have hz := even_next_low_zero i (D ++ [z]) W hN
  have hzero : carry (carry b c + digit b 1) d = 0 := by
    rw [hnext, htail, hlo] at hz
    exact hz
  have hscalar := even_cut_last_ne_eighteen b c d hb hc hd hzero
  refine ⟨hscalar.1, ?_, hz⟩
  rw [htail, hlo]
  exact hscalar.2

#print axioms even_next_low_zero
#print axioms accepted_even_tail
#print axioms accepted_even_cut
end N76MovingCutPhysical
