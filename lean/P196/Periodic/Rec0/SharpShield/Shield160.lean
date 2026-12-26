import P196.Periodic.Rec0.SharpShield.Trace160
import P196.Periodic.Rec0.SharpShield.Lift

/-! The finite carry certificate protects one full rec0 tile through 160
ordinary steps for every bounded centre and every reserve at least eight. -/
namespace P8SharpShield
open Agent120.Neutral LatticeBand P8UniversalPump

private theorem repeat_bound (W : List Nat) (hW : ∀ v ∈ W, v ≤ 18) (k : Nat) :
    ∀ v ∈ rp W k, v ≤ 18 := by
  induction k with
  | zero => simp
  | succ k ih =>
      intro v hv
      simp only [rp_succ, List.mem_append] at hv
      exact hv.elim (hW v) (ih v)

theorem initial_frame (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (q : Nat) (hq : 8 ≤ q) :
    ∃ D, (∀ v ∈ D, v ≤ 18) ∧ template 0 q C = frame (row 0) D := by
  let k := q - 8
  let D := rp (tile 0) k ++ C ++ rp (tile 0).reverse k
  have hl := repeat_bound (tile 0) (tile_bounded 0) k
  have hr := repeat_bound (tile 0).reverse
    (fun v hv => tile_bounded 0 v (List.mem_reverse.mp hv)) k
  refine ⟨D, ?_, ?_⟩
  · intro v hv
    simp only [D, List.mem_append] at hv
    exact hv.elim (fun h => h.elim (hl v) (hC v)) (hr v)
  · have hqk : q = 8 + k := by dsimp [k]; omega
    rw [hqk, template_add_core, row_initial]
    simp only [frame, template, List.reverse_append, reverse_rp, List.append_assoc, D]

theorem protected_frames (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (q : Nat) (hq : 8 ≤ q) (n : Nat) (hn : n ≤ 160) :
    ∃ D, (∀ v ∈ D, v ≤ 18) ∧
      wordIter n (template 0 q C) = frame (row ⟨n, by omega⟩) D := by
  induction n with
  | zero => exact initial_frame C hC q hq
  | succ n ih =>
      obtain ⟨D, hD, he⟩ := ih (by omega)
      obtain ⟨E, hE, hstep⟩ := prefixStep_sound
        (row ⟨n, by omega⟩) (row ⟨n + 1, by omega⟩) D
        (trace_edges ⟨n, by omega⟩) hD
      refine ⟨E, hE, ?_⟩
      rw [wordIter, he]
      exact hstep

/-- No centre length, symmetry or presumed carry sequence is assumed. -/
theorem shield160 : RawShield 8 160 := by
  intro C hC q hq n hn
  obtain ⟨D, hD, he⟩ := protected_frames C hC q hq n hn
  let t := phaseIter 0 n
  obtain ⟨E, hE⟩ := frame_shrink (row ⟨n, by omega⟩) (cap t ++ tile t) D
    (trace_guards ⟨n, by omega⟩)
  have hout : wordIter n (template 0 q C) = frame (cap t ++ tile t) E := he.trans hE
  have hbound : ∀ v ∈ frame (row ⟨n, by omega⟩) D, v ≤ 18 := by
    intro v hv
    simp only [frame, List.mem_append, List.mem_reverse] at hv
    exact hv.elim (fun h => h.elim (trace_bounds ⟨n, by omega⟩ v) (hD v))
      (trace_bounds ⟨n, by omega⟩ v)
  have hEb : ∀ v ∈ E, v ≤ 18 := frame_inner_bound (cap t ++ tile t) E
    (by rw [← hE]; exact hbound)
  refine ⟨E, hEb, ?_⟩
  simpa only [frame, template, rp_succ, rp_zero, List.append_nil,
    List.reverse_append, List.append_assoc, t] using hout

/-- The old q160 and sharp q8 targets are exactly the same predicate on C. -/
theorem return160_iff_return8 (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18) :
    (wordIter 160 (template 0 160 C) = template 0 162 C) ↔
      (wordIter 160 (template 0 8 C) = template 0 10 C) := by
  exact reference_return_iff_le 8 160 shield160 C hC 8 160 2
    (by decide) (by decide) (phaseIter_period 0 160 (by decide))

/-- The missing raw return at the smaller reference width gives an ordinary
all-time decimal witness. This theorem does not supply a returning centre. -/
theorem sharp160_return_suffices (C : List Nat) (hC : ∀ v ∈ C, v ≤ 18)
    (hret : wordIter 160 (template 0 8 C) = template 0 10 C) :
    0 < val 10 (template 0 8 C) ∧ Lychrel 10 (val 10 (template 0 8 C)) := by
  exact reference_return_lychrel_of_dvd 8 160 shield160 C hC 8 2
    (by decide) (by decide) (by decide) hret

end P8SharpShield
