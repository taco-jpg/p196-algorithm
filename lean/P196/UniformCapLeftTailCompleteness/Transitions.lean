import P196.UniformCapLeftTailCompleteness.Complete
import P196.LayeredDomainCompleteness.Edges

/-! Exact adjacent-pair consequences of the anchored scalar relaxation.
The existing domain tables and scalar relation are unchanged. An edge between
retained adjacent-layer values occurs on a complete 228-edge scalar loop.
This gives no physical-cap existence statement.
-/

namespace UniformCapLeftTailCompleteness
open UniformCapLeftTailDomains UniformCapLeftTailDynamics
open N76UniformCapAccounting LayeredDomainCompleteness

set_option Elab.async false
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

/-- Every scalar edge between retained adjacent-layer values occurs on a
complete anchored loop, including the closing edge from phase 227 to the
endpoint at 228 whose value equals the phase-zero value.
-/
theorem every_domain_edge (r : Fin 2) (t : Nat) (ht : t < 228)
    (x y : Nat)
    (hx : x ∈ admissibleLast r.val t)
    (hy : y ∈ admissibleLast r.val (t + 1))
    (hxy : phaseStep r.val t x y) :
    ∃ p : Nat → Nat,
      AnchoredScalarLoop r.val p ∧ p t = x ∧ p (t + 1) = y := by
  have hzero : ∀ x, x ∈ admissibleLast r.val 0 → x = uniformValue 0 r.val := by
    intro x hx
    rw [(domain_endpoints r).1] at hx
    exact List.mem_singleton.mp hx
  have hend : ∀ x, x ∈ admissibleLast r.val 228 → x = uniformValue 0 r.val := by
    intro x hx
    rw [(domain_endpoints r).2] at hx
    exact List.mem_singleton.mp hx
  obtain ⟨p, hp0, hpT, hpt, hpt1, hpD, hpE⟩ := every_edge_on_anchored_path 228
    (fun n x => x ∈ admissibleLast r.val n) (phaseStep r.val)
    (uniformValue 0 r.val) hzero hend (domain_predecessor r) (domain_successor r)
    t ht x y hx hy hxy
  refine ⟨p, ⟨hp0, hpT, ?_, hpE⟩, hpt, hpt1⟩
  intro n hn
  exact domain_bound r n hn (p n) (hpD n hn)

/-- The supported domain edges are exactly the adjacent pairs realized by
complete anchored scalar loops. No extra transition filter is necessary.
-/
theorem supported_edge_iff_realizable (r : Fin 2) (t : Nat) (ht : t < 228)
    (x y : Nat) :
    (x ∈ admissibleLast r.val t ∧
      y ∈ admissibleLast r.val (t + 1) ∧ phaseStep r.val t x y) ↔
    ∃ p : Nat → Nat,
      AnchoredScalarLoop r.val p ∧ p t = x ∧ p (t + 1) = y := by
  constructor
  · rintro ⟨hx, hy, hxy⟩
    exact every_domain_edge r t ht x y hx hy hxy
  · rintro ⟨p, hp, hpx, hpy⟩
    have hx := scalar_loop_domain r p hp t (by omega)
    have hy := scalar_loop_domain r p hp (t + 1) (by omega)
    have hxy := hp.2.2.2 t ht
    refine ⟨?_, ?_, ?_⟩
    · simpa only [hpx] using hx
    · simpa only [hpy] using hy
    · simpa only [hpx, hpy] using hxy

/-- Exact characterization of every universal condition on a specified
adjacent pair. Each witness loop may depend on the selected pair.
-/
theorem adjacent_condition_iff_domain_edges (r : Fin 2) (t : Nat) (ht : t < 228)
    (P : Nat → Nat → Prop) :
    (∀ p : Nat → Nat, AnchoredScalarLoop r.val p → P (p t) (p (t + 1))) ↔
    ∀ x ∈ admissibleLast r.val t,
      ∀ y ∈ admissibleLast r.val (t + 1), phaseStep r.val t x y → P x y := by
  constructor
  · intro h x hx y hy hxy
    obtain ⟨p, hp, hpx, hpy⟩ := every_domain_edge r t ht x y hx hy hxy
    simpa only [hpx, hpy] using h p hp
  · intro h p hp
    exact h (p t) (scalar_loop_domain r p hp t (by omega))
      (p (t + 1)) (scalar_loop_domain r p hp (t + 1) (by omega))
      (hp.2.2.2 t ht)

#print axioms every_domain_edge
#print axioms supported_edge_iff_realizable
#print axioms adjacent_condition_iff_domain_edges

end UniformCapLeftTailCompleteness
