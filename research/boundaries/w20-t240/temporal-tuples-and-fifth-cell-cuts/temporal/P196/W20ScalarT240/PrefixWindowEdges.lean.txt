import P196.W20ScalarT240.PrefixWindowForward
import P196.W20ScalarT240.JointPhysical

/-! Necessary retained temporal edges from the existing forward domains.
Only the saved source-domain rows and the two possible inward carries occur
in the definition. No new census, physical-cell proof, or encoder is added. -/
namespace W20ScalarT240.PrefixWindow45
open ExceptionalPrefix

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000

/-- Triples are right-associated: (Q,c,Z) means (Q,(c,Z)). -/
def retainedEdgeTable (s : Nat) : List (List Nat × Nat × List Nat) :=
  (forwardDomain s).flatMap fun Q =>
    ((List.range 2).filter fun c =>
      partialEdgeB s Q (observedNext s Q c) c &&
        decide (observedNext s Q c ∈ forwardDomain (s+1))).map
      (fun c => (Q, c, observedNext s Q c))

/-- Elementary output extraction from the unchanged original checker.
The carry here is the one supplied to that same accepted edge. -/
private theorem partial_edge_data (s : Nat) (Q Z : List Nat) (c : Nat)
    (h : partialEdgeB s Q Z c = true) :
    c ≤ 1 ∧ observedNext s Q c = Z := by
  have hh := h
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at hh
  refine ⟨hh.1.1.2, ?_⟩
  have hout := hh.2
  unfold observedNext
  by_cases ha : advance s = 1
  · simp only [if_pos ha, Bool.and_eq_true, decide_eq_true_eq] at hout ⊢
    exact hout.2
  · simp only [if_neg ha, decide_eq_true_eq] at hout ⊢
    exact hout

/-- An actual accepted edge between retained rows occurs in the derived table.
No independent carry or successor is selected for any field. -/
theorem retained_edge_mem_of_partial (s : Nat) (Q Z : List Nat) (c : Nat)
    (hQ : Q ∈ forwardDomain s) (hZ : Z ∈ forwardDomain (s+1))
    (h : partialEdgeB s Q Z c = true) :
    (Q, c, Z) ∈ retainedEdgeTable s := by
  obtain ⟨hc, hout⟩ := partial_edge_data s Q Z c h
  unfold retainedEdgeTable
  apply List.mem_flatMap.mpr
  refine ⟨Q, hQ, ?_⟩
  apply List.mem_map.mpr
  refine ⟨c, ?_, ?_⟩
  · apply List.mem_filter.mpr
    refine ⟨List.mem_range.mpr (by omega), ?_⟩
    change (partialEdgeB s Q (observedNext s Q c) c &&
      decide (observedNext s Q c ∈ forwardDomain (s+1))) = true
    rw [Bool.and_eq_true]
    constructor
    · simpa only [hout] using h
    · simpa only [hout, decide_eq_true_eq] using hZ
  · simp only [hout]

/-- Piecewise width arithmetic only; no tuple table is inspected. -/
private theorem retained_width_step (s : Nat) (hs0 : 45 ≤ s) (hs1 : s ≤ 52) :
    0 < profileWidth s ∧ profileWidth s ≤ 4 ∧
      profileWidth (s+1) = profileWidth s - advance s := by
  by_cases ha : s % 4 = 0
  · have hs : s = 48 ∨ s = 52 := by omega
    rcases hs with rfl | rfl <;> decide
  · by_cases hs : s ≤ 48
    · have hn : s+1 ≤ 48 := by omega
      simp only [profileWidth, if_pos hs, if_pos hn, advance, if_neg ha,
        Nat.sub_zero] <;> omega
    · have hn0 : ¬s+1 ≤ 48 := by omega
      have hn1 : s+1 ≤ 52 := by omega
      simp only [profileWidth, if_neg hs, if_neg hn0, if_pos hs1,
        if_pos hn1, advance, if_neg ha, Nat.sub_zero] <;> omega

/-- The complete original cap supplies one retained temporal triple with its
actual suffix-normalization carry. The target is cropped by the source advance. -/
theorem caps_retained_edge_mem (width : Nat) (rows : List (List Nat))
    (hw : 4 ≤ width) (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) (s : Nat)
    (hs0 : 45 ≤ s) (hs1 : s ≤ 52) :
    ((rows.getD (b+s) []).take (profileWidth s),
      JointChargeSupport.highCarry (b+s) (rows.getD (b+s) []) (profileWidth s),
      (rows.getD (b+(s+1)) []).take (profileWidth s - advance s)) ∈
        retainedEdgeTable s := by
  have hf := caps_offset_forward_profile width rows hw hc b hb
  obtain ⟨hk0, hk4, hstep⟩ := retained_width_step s hs0 hs1
  have he := caps_window_partial_edge width rows hc b hb s hs1
    (profileWidth s) hk0 (by omega)
  have hQ := hf s hs0 (by omega)
  have hZ := hf (s+1) (by omega) (by omega)
  rw [hstep] at hZ
  apply retained_edge_mem_of_partial s _ _ _ hQ hZ
  simpa only [JointChargeSupport.highCarry] using he

def flattenRetainedEdge (edge : List Nat × Nat × List Nat) : List Nat :=
  edge.1 ++ [edge.2.1] ++ edge.2.2

/-- Exact semantic order used by the saved control: source Q, carry c, target Z. -/
def retainedFlatTable (s : Nat) : List (List Nat) :=
  (retainedEdgeTable s).map flattenRetainedEdge

theorem caps_retained_flat_mem (width : Nat) (rows : List (List Nat))
    (hw : 4 ≤ width) (hc : capsB width rows = true) (b : Nat)
    (hb : b = 0 ∨ b = 80 ∨ b = 160) (s : Nat)
    (hs0 : 45 ≤ s) (hs1 : s ≤ 52) :
    (rows.getD (b+s) []).take (profileWidth s) ++
      [JointChargeSupport.highCarry (b+s) (rows.getD (b+s) []) (profileWidth s)] ++
      (rows.getD (b+(s+1)) []).take (profileWidth s - advance s) ∈
        retainedFlatTable s := by
  unfold retainedFlatTable
  exact List.mem_map.mpr
    ⟨_, caps_retained_edge_mem width rows hw hc b hb s hs0 hs1, rfl⟩

#print axioms retained_edge_mem_of_partial
#print axioms caps_retained_edge_mem
#print axioms caps_retained_flat_mem
end W20ScalarT240.PrefixWindow45

