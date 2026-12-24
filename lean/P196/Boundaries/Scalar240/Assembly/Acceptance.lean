import P196.Boundaries.Scalar240.Core.Spec

/-! Bounded concrete acceptance certificates for the original cap predicate.
This introduces no candidate and changes none of the physical checks. -/
namespace W20ScalarT240
set_option autoImplicit false
set_option Elab.async false

def edgeBlockB (width : Nat) (rows : List (List Nat)) (start count : Nat) : Bool :=
  (List.range count).all fun i =>
    edgeB width (start+i) (rows.getD (start+i) [])
      (rows.getD ((start+i+1)%240) [])

theorem capsB_of_edges (width : Nat) (rows : List (List Nat))
    (hlen : rows.length=240)
    (edges : ∀ t : Fin 240,
      edgeB width t.val (rows.getD t.val [])
        (rows.getD ((t.val+1)%240) [])=true) :
    capsB width rows=true := by
  simp only [capsB, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · exact hlen
  · apply List.all_eq_true.mpr
    intro t ht
    exact edges ⟨t,List.mem_range.mp ht⟩

theorem edgeBlockB_at (width : Nat) (rows : List (List Nat))
    (start count : Nat) (h : edgeBlockB width rows start count=true)
    (i : Nat) (hi : i<count) :
    edgeB width (start+i) (rows.getD (start+i) [])
      (rows.getD ((start+i+1)%240) [])=true := by
  exact (List.all_eq_true.mp h) i (List.mem_range.mpr hi)

theorem capsB_of_twenty_edge_blocks (width : Nat) (rows : List (List Nat))
    (hlen : rows.length=240)
    (blocks : ∀ b : Fin 12, edgeBlockB width rows (20*b.val) 20=true) :
    capsB width rows=true := by
  apply capsB_of_edges width rows hlen
  intro t
  have ht := t.isLt
  let b : Fin 12 := ⟨t.val/20,by omega⟩
  have hb := edgeBlockB_at width rows (20*b.val) 20
    (blocks b) (t.val%20) (by omega)
  have hi : 20*b.val+t.val%20=t.val := by
    dsimp [b]
    omega
  simpa only [hi] using hb

#print axioms capsB_of_edges
#print axioms edgeBlockB_at
#print axioms capsB_of_twenty_edge_blocks
end W20ScalarT240
