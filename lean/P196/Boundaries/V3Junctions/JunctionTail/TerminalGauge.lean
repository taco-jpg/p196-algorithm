import P196.Boundaries.V3Junctions.JunctionTail.TailDynamics

/-! A scoped Lean realization of the already-published PAPER PROOF in
AgentW14LocalCarryGauge20k: the terminal 4/13 toggle is erased by one
overflow step. This does not identify the source lists or close a cycle. -/
namespace V3JunctionTail
open Agent120.Neutral LatticeBand MovingWall V3JunctionClosure
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

theorem phase0_terminal_gauge (t : Nat) (A : List Nat) (y : Nat)
    (ht : t % 6 = 0) (hA : ∀ v ∈ A, v ≤ 18) (hy : y = 1 ∨ y = 10) :
    mwNextJ 10 (B t) (U t) (A ++ [y, 4]) (V t) (C t) =
      mwNextJ 10 (B t) (U t) (A ++ [y, 13]) (V t) (C t) := by
  have hb4 : ∀ v ∈ A ++ [y, 4], v ≤ 18 := by
    intro v hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with hv | rfl | rfl
    · exact hA v hv
    · omega
    · decide
  have hb13 : ∀ v ∈ A ++ [y, 13], v ≤ 18 := by
    intro v hv
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with hv | rfl | rfl
    · exact hA v hv
    · omega
    · decide
  have hr : rightCarry t = 1 := by simp [rightCarry, ht]
  have hg : growth t = 1 := by unfold growth; omega
  have hv : V t = [10, 10, 4] := by simp [V, ht, N76AssemblyMod11.innerBands]
  have hH : mweJb 10 (B t) (U t) (A ++ [y, 4]) (V t) (C t) =
      mweJb 10 (B t) (U t) (A ++ [y, 13]) (V t) (C t) := by
    unfold mweJb
    rw [right_carry t (A ++ [y, 4]) hb4, right_carry t (A ++ [y, 13]) hb13, hr]
    rcases hy with rfl | rfl <;> simp [norm_cons]
  have hX : mwXUb1 10 (B t) (U t) (A ++ [y, 4]) (V t) (C t) =
      mwXUb1 10 (B t) (U t) (A ++ [y, 13]) (V t) (C t) := by
    unfold mwXUb1
    rw [hH]
  have hY : mwYUb 10 (B t) (U t) (A ++ [y, 4]) (V t) (C t) =
      mwYUb 10 (B t) (U t) (A ++ [y, 13]) (V t) (C t) := by
    unfold mwYUb mwcUb
    rw [hH]
  have hc : (norm 10 A (mwcU 10 (B t) (U t))).2 ≤ 1 :=
    norm_carry_le_one 10 (by decide) A _ hA (background_hyp t (A ++ [y, 4]) hb4).cU_le
  apply List.reverse_inj.mp
  rw [raw_reverse t (A ++ [y, 4]) hb4, raw_reverse t (A ++ [y, 13]) hb13,
    hX, hY, hr, hg, hv]
  rcases hy with rfl | rfl <;>
    rcases (by omega : (norm 10 A (mwcU 10 (B t) (U t))).2 = 0 ∨
      (norm 10 A (mwcU 10 (B t) (U t))).2 = 1) with hc0 | hc0
  all_goals simp [norm_append, norm_cons, mweJ, hc0]

#print axioms phase0_terminal_gauge
end V3JunctionTail
