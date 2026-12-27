import P196.W20ScalarT240.PrefixWindowCaps

namespace W20ScalarT240.ActualPrefixForward
open ExceptionalPrefix PrefixWindow45
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-- A prefix transition drops the consumed head before any optional truncation. -/
def forwardPrefix (s : Nat) (src : List Nat) (c r : Nat) : List Nat :=
  ((partialRaw s src c).drop (advance s)).take r

/-- The Boolean checker supplies the actual inward bit and the full prefix output. -/
theorem partial_edge_forward (s : Nat) (src dst : List Nat) (c : Nat)
    (he : partialEdgeB s src dst c = true) :
    c ≤ 1 ∧ dst = (partialRaw s src c).drop (advance s) := by
  have h := he
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.2, ?_⟩
  by_cases hm : advance s = 1
  · have h := he
    simp only [partialEdgeB, if_pos hm, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa only [hm] using h.2.2.symm
  · have hz : advance s = 0 := by
      by_cases hmod : s % 4 = 0
      · exact False.elim (hm (by simp only [advance, if_pos hmod]))
      · simp only [advance, if_neg hmod]
    have h := he
    simp only [partialEdgeB, if_neg hm, Bool.and_eq_true, decide_eq_true_eq] at h
    simpa only [hz, List.drop_zero] using h.2.symm

/-- A reusable actual-row bridge. The witness is the same source row's omitted
suffix carry; only the finite upper bound is relaxed by downstream certificates. -/
theorem caps_forward_prefix
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (s : Nat) (hs : s ≤ 52) (k : Nat) (hk0 : 0 < k) (hkw : k ≤ width)
    (r : Nat) (hr : r ≤ k - advance s) :
    ∃ c : Fin 2,
      c.val = (norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2 ∧
      (rows.getD (b+(s+1)) []).take r =
        forwardPrefix s ((rows.getD (b+s) []).take k) c.val r := by
  let inward := (norm ((rows.getD (b+s) []).drop k).reverse (scalarCarry (b+s))).2
  have he := caps_window_partial_edge width rows hc b hb s hs k hk0 hkw
  have hf := partial_edge_forward s _ _ inward he
  refine ⟨⟨inward, Nat.lt_succ_of_le hf.1⟩, rfl, ?_⟩
  have cropped := congrArg (List.take r) hf.2
  simpa only [forwardPrefix, List.take_take, Nat.min_eq_left hr] using cropped

/-- A finite list of candidate prefixes is propagated through the same actual
edge. This uses one finite certificate, not an independently selected row. -/
theorem caps_forward_mem
    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows = true)
    (b : Nat) (hb : b = 0 ∨ b = 80 ∨ b = 160)
    (s : Nat) (hs : s ≤ 52) (k : Nat) (hk0 : 0 < k) (hkw : k ≤ width)
    (r : Nat) (hr : r ≤ k - advance s)
    (srcs dsts : List (List Nat))
    (hsrc : (rows.getD (b+s) []).take k ∈ srcs)
    (hstep : ∀ c : Fin 2,
      srcs.all (fun q => decide (forwardPrefix s q c.val r ∈ dsts)) = true) :
    (rows.getD (b+(s+1)) []).take r ∈ dsts := by
  obtain ⟨c, _, hout⟩ := caps_forward_prefix width rows hc b hb s hs k hk0 hkw r hr
  rw [hout]
  exact of_decide_eq_true (List.all_eq_true.mp (hstep c) _ hsrc)

#print axioms partial_edge_forward
#print axioms caps_forward_prefix
#print axioms caps_forward_mem
end W20ScalarT240.ActualPrefixForward

