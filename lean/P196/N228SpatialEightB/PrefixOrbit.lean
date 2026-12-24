import P196.N228SpatialEightB.PrefixProjection
import P196.N228SpatialEightB.Width

/-! Every complete228-edge right return supplies a closed finite-prefix
orbit. Constant width is derived from the original acceptance predicate;
the cap rows are never identified at a shorter temporal period. -/
namespace N228SpatialEightB
open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge

set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

/-- Each actual retained prefix has the requested length and physical
coefficient bounds. The width premise concerns only the root cap row. -/
theorem rightCaps228_prefix_states (R : Nat → List Nat) (s k : Nat)
    (h : RightCaps228 R s) (hw : k≤(R 0).length) :
    ∀ t, t<228 → ((R t).take k).length=k ∧ bounded ((R t).take k) := by
  intro t ht
  have hn : k≤(R t).length := by
    rw [rightCaps228_constant_width R s h t ht]
    exact hw
  refine ⟨by simp only [List.length_take,Nat.min_eq_left hn],?_⟩
  intro x hx
  exact (h t ht).1 x (List.mem_append_right _ (List.mem_of_mem_take hx))

/-- All actual228 edges project to the finite relation, including227→0.
The source's next free coefficient and reverse carry are extracted from
the same actual cap row, so no independent suffix or carry is introduced. -/
theorem rightCaps228_prefix_edges (R : Nat → List Nat) (s k : Nat)
    (h : RightCaps228 R s) (hw : k+1≤(R 0).length) :
    ∀ t, t<228 → RightPrefixEdge k t s
      ((R t).take k) ((R ((t+1)%228)).take k) := by
  intro t ht
  have hn : (t+1)%228<228 := Nat.mod_lt _ (by decide)
  have hslen : k<(R t).length := by
    rw [rightCaps228_constant_width R s h t ht]
    omega
  have htlen : k≤(R ((t+1)%228)).length := by
    rw [rightCaps228_constant_width R s h ((t+1)%228) hn]
    omega
  have hA : ((R t).take k).length=k := by
    simp only [List.length_take,Nat.min_eq_left (Nat.le_of_lt hslen)]
  have hB : ((R ((t+1)%228)).take k).length=k := by
    simp only [List.length_take,Nat.min_eq_left htlen]
  have hsrc : R t=(R t).take k++((R t)[k]::(R t).drop (k+1)) := by
    calc
      R t=(R t).take (k+1)++(R t).drop (k+1) :=
        (List.take_append_drop (k+1) (R t)).symm
      _=((R t).take k++[(R t)[k]])++(R t).drop (k+1) := by
        rw [List.take_succ_eq_append_getElem hslen]
      _=(R t).take k++((R t)[k]::(R t).drop (k+1)) := by
        simp only [List.append_assoc,List.cons_append,List.nil_append]
  have htgt : R ((t+1)%228)=
      (R ((t+1)%228)).take k++(R ((t+1)%228)).drop k :=
    (List.take_append_drop k (R ((t+1)%228))).symm
  have he := h t ht
  rw [hsrc,htgt] at he
  exact right_prefix_edge_of_accept k t s (R t)[k]
    ((R t).take k) ((R ((t+1)%228)).take k)
    ((R t).drop (k+1)) ((R ((t+1)%228)).drop k) hA hB he

#print axioms rightCaps228_prefix_states
#print axioms rightCaps228_prefix_edges
end N228SpatialEightB
