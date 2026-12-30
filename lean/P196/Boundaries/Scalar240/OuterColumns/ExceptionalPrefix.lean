import P196.Boundaries.Scalar240.Core.Spec

/-!
Five-edge partial-prefix control at phases48..53.
Normalization, exterior ports, clocks, and consumed heads come from Spec.
Deeper carries are edge-local bits. No full low exit, scalar boundary, deeper
temporal binding, full cap, ordinary capture, or 240-step return is asserted.
The required predecessor at47 with first three coefficients[13,5,9] is
excluded below. This control is NOT a coherent extension of the saved45..48
triple path and does not resolve the missing-neighbor capture question.
-/

namespace W20ScalarT240.ExceptionalPrefix
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

/-- Observed raw cells. The source is a prefix, so no scalar cell is appended. -/
def partialRaw (t : Nat) (src : List Nat) (inward : Nat) : List Nat :=
  let low := (norm src (leftLow t (cut t))).1
  let high := (norm src.reverse inward).1.reverse
  (List.range src.length).map fun i =>
    low.getD i 0 +
      (if clock t = 0 then high.getD i 0
       else if i = 0 then leftHighDigit t (cut t + 19)
       else high.getD (i - 1) 0)

/-- Exact prefix conditions retain the actual exterior high exit. Moving
edges consume the actual next exterior coefficient at the OLD cut index. -/
def partialEdgeB (t : Nat) (src dst : List Nat) (inward : Nat) : Bool :=
  decide (t < 240) &&
  decide (0 < src.length) &&
  src.all (fun x => decide (x ≤ 18)) &&
  dst.all (fun x => decide (x ≤ 18)) &&
  decide (inward ≤ 1) &&
  decide ((norm src.reverse inward).2 = leftHigh t (cut t)) &&
  (if advance t = 1 then
     decide ((partialRaw t src inward).getD 0 0 =
       (leftRow ((t + 1) % 240)).getD (cut t % 20) 0) &&
     decide ((partialRaw t src inward).drop 1 = dst)
   else decide (partialRaw t src inward = dst))

def at48 : List Nat := [7,12,9,18,2]
def at49 : List Nat := [10,3,9,11]
def at50 : List Nat := [0,8,9,2]
def at51 : List Nat := [6,8,17,11]
def at52 : List Nat := [13,17,15,4]
def at53 : List Nat := [12,14,10]

/-- Shared intermediate lists give five coherent observed-prefix edges. -/
theorem shared_prefix_chain :
    partialEdgeB 48 at48 at49 0 = true ∧
    partialEdgeB 49 at49 at50 0 = true ∧
    partialEdgeB 50 at50 at51 0 = true ∧
    partialEdgeB 51 at51 at52 1 = true ∧
    partialEdgeB 52 at52 at53 0 = true := by decide

private theorem phase51_unique_neighbor_fin :
    ∀ x : Fin 19, ∀ c : Fin 2,
      (partialEdgeB 51 [6,8,17,x.val] [13,17,15,4] c.val = true ↔
        x.val = 11 ∧ c.val = 1) := by decide

/-- For this fixed target prefix, the fourth coefficient must be11 with
deeper carry1. Candidates10 and14 cannot realize the same observed edge. -/
theorem phase51_unique_neighbor (x c : Nat) (hx : x ≤ 18) (hc : c ≤ 1) :
    partialEdgeB 51 [6,8,17,x] [13,17,15,4] c = true ↔ x = 11 ∧ c = 1 := by
  exact phase51_unique_neighbor_fin ⟨x, by omega⟩ ⟨c, by omega⟩

private theorem phase47_no_four_cell_predecessor_fin :
    ∀ x : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,5,9,x.val] [7,12,9,18] c.val = false := by decide

/-- Third output9 needs carry1 from x, whereas fourth output18 forces x9
and inward carry0. The compatibility obstruction already uses four cells. -/
theorem phase47_no_four_cell_predecessor (x c : Nat)
    (hx : x ≤ 18) (hc : c ≤ 1) :
    partialEdgeB 47 [13,5,9,x] [7,12,9,18] c = false := by
  exact phase47_no_four_cell_predecessor_fin ⟨x, by omega⟩ ⟨c, by omega⟩

private theorem phase47_no_five_cell_predecessor_fin :
    ∀ x : Fin 19, ∀ y : Fin 19, ∀ c : Fin 2,
      partialEdgeB 47 [13,5,9,x.val,y.val] at48 c.val = false := by decide

/-- All722 bounded choices fail to join the saved phase47 head to this
particular five-cell control source at48. No full cap is excluded here. -/
theorem phase47_no_five_cell_predecessor (x y c : Nat)
    (hx : x ≤ 18) (hy : y ≤ 18) (hc : c ≤ 1) :
    partialEdgeB 47 [13,5,9,x,y] at48 c = false := by
  exact phase47_no_five_cell_predecessor_fin
    ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨c, by omega⟩

private theorem partialEdge_bounds (t : Nat) (src dst : List Nat) (c : Nat)
    (h : partialEdgeB t src dst c = true) :
    (∀ x, x ∈ src → x ≤ 18) ∧ c ≤ 1 := by
  simp only [partialEdgeB, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨_, _⟩, hs⟩, _⟩, hc⟩, _⟩, _⟩
  refine ⟨?_, hc⟩
  intro x hx
  simpa only [decide_eq_true_eq] using List.all_eq_true.mp hs x hx

private theorem phase52_backward_fin :
    ∀ x : Fin 19, ∀ c : Fin 2,
      partialEdgeB 52 [13,17,15,x.val] [12,14,10] c.val = true →
        x.val = 4 ∨ x.val = 13 := by decide

/-- The saved phase53 triple restricts the previous fourth coefficient. -/
theorem phase52_backward_fourth (x c : Nat)
    (h : partialEdgeB 52 [13,17,15,x] [12,14,10] c = true) :
    x = 4 ∨ x = 13 := by
  have hb := partialEdge_bounds 52 _ _ c h
  have hx := hb.1 x (by simp)
  exact phase52_backward_fin ⟨x, by omega⟩ ⟨c, by omega⟩ h

private theorem phase51_backward_fin :
    ∀ x : Fin 19, ∀ c : Fin 2,
      (partialEdgeB 51 [6,8,17,x.val] [13,17,15,4] c.val = true ∨
       partialEdgeB 51 [6,8,17,x.val] [13,17,15,13] c.val = true) →
        x.val = 11 ∨ x.val = 16 := by decide

theorem phase51_backward_fourth (x y c : Nat) (hy : y = 4 ∨ y = 13)
    (h : partialEdgeB 51 [6,8,17,x] [13,17,15,y] c = true) :
    x = 11 ∨ x = 16 := by
  have hb := partialEdge_bounds 51 _ _ c h
  have hx := hb.1 x (by simp)
  apply phase51_backward_fin ⟨x, by omega⟩ ⟨c, by omega⟩
  rcases hy with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

private theorem phase50_backward_fin :
    ∀ x : Fin 19, ∀ c : Fin 2,
      (partialEdgeB 50 [0,8,9,x.val] [6,8,17,11] c.val = true ∨
       partialEdgeB 50 [0,8,9,x.val] [6,8,17,16] c.val = true) →
        x.val = 2 ∨ x.val = 7 := by decide

theorem phase50_backward_fourth (x y c : Nat) (hy : y = 11 ∨ y = 16)
    (h : partialEdgeB 50 [0,8,9,x] [6,8,17,y] c = true) :
    x = 2 ∨ x = 7 := by
  have hb := partialEdge_bounds 50 _ _ c h
  have hx := hb.1 x (by simp)
  apply phase50_backward_fin ⟨x, by omega⟩ ⟨c, by omega⟩
  rcases hy with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

private theorem phase49_backward_fin :
    ∀ x : Fin 19, ∀ c : Fin 2,
      (partialEdgeB 49 [10,3,9,x.val] [0,8,9,2] c.val = true ∨
       partialEdgeB 49 [10,3,9,x.val] [0,8,9,7] c.val = true) →
        x.val = 11 ∨ x.val = 13 := by decide

theorem phase49_backward_fourth (x y c : Nat) (hy : y = 2 ∨ y = 7)
    (h : partialEdgeB 49 [10,3,9,x] [0,8,9,y] c = true) :
    x = 11 ∨ x = 13 := by
  have hb := partialEdge_bounds 49 _ _ c h
  have hx := hb.1 x (by simp)
  apply phase49_backward_fin ⟨x, by omega⟩ ⟨c, by omega⟩
  rcases hy with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

private theorem phase48_backward_fin :
    ∀ x : Fin 19, ∀ y : Fin 19, ∀ c : Fin 2,
      (partialEdgeB 48 [7,12,9,x.val,y.val] [10,3,9,11] c.val = true ∨
       partialEdgeB 48 [7,12,9,x.val,y.val] [10,3,9,13] c.val = true) →
        x.val = 18 ∧ (y.val = 2 ∨ y.val = 11 ∨ y.val = 4 ∨ y.val = 13) := by decide

/-- Every backward-compatible phase48 five-cell prefix has fourth18. -/
theorem phase48_backward_prefix (x y z c : Nat) (hz : z = 11 ∨ z = 13)
    (h : partialEdgeB 48 [7,12,9,x,y] [10,3,9,z] c = true) :
    x = 18 ∧ (y = 2 ∨ y = 11 ∨ y = 4 ∨ y = 13) := by
  have hb := partialEdge_bounds 48 _ _ c h
  have hx := hb.1 x (by simp)
  have hy := hb.1 y (by simp)
  apply phase48_backward_fin ⟨x, by omega⟩ ⟨y, by omega⟩ ⟨c, by omega⟩
  rcases hz with rfl | rfl
  · exact Or.inl h
  · exact Or.inr h

/-- The selected saved triples at47..53 admit no shared realization of these
partial-prefix edges. Carries remain independently quantified at each edge.
This is a trace obstruction only; actual cap application needs a separate
physical edge-to-prefix necessity theorem. -/
theorem no_shared_saved_prefix_chain
    (x47 x48 y48 x49 x50 x51 x52 : Nat)
    (c47 c48 c49 c50 c51 c52 : Nat)
    (h47 : partialEdgeB 47 [13,5,9,x47] [7,12,9,x48] c47 = true)
    (h48 : partialEdgeB 48 [7,12,9,x48,y48] [10,3,9,x49] c48 = true)
    (h49 : partialEdgeB 49 [10,3,9,x49] [0,8,9,x50] c49 = true)
    (h50 : partialEdgeB 50 [0,8,9,x50] [6,8,17,x51] c50 = true)
    (h51 : partialEdgeB 51 [6,8,17,x51] [13,17,15,x52] c51 = true)
    (h52 : partialEdgeB 52 [13,17,15,x52] [12,14,10] c52 = true) : False := by
  have d52 := phase52_backward_fourth x52 c52 h52
  have d51 := phase51_backward_fourth x51 x52 c51 d52 h51
  have d50 := phase50_backward_fourth x50 x51 c50 d51 h50
  have d49 := phase49_backward_fourth x49 x50 c49 d50 h49
  have d48 := phase48_backward_prefix x48 y48 x49 c48 d49 h48
  have hb := partialEdge_bounds 47 _ _ c47 h47
  have hx47 := hb.1 x47 (by simp)
  have hbad := phase47_no_four_cell_predecessor x47 c47 hx47 hb.2
  have h47' : partialEdgeB 47 [13,5,9,x47] [7,12,9,18] c47 = true := by
    simpa only [d48.1] using h47
  have impossible : false = true := hbad.symm.trans h47'
  cases impossible

#print axioms shared_prefix_chain
#print axioms phase51_unique_neighbor
#print axioms phase47_no_four_cell_predecessor
#print axioms phase47_no_five_cell_predecessor
#print axioms phase52_backward_fourth
#print axioms phase51_backward_fourth
#print axioms phase50_backward_fourth
#print axioms phase49_backward_fourth
#print axioms phase48_backward_prefix
#print axioms no_shared_saved_prefix_chain
end W20ScalarT240.ExceptionalPrefix
