import P196.Boundaries.Scalar240.Gauge.GaugePhysical

/-! Actual 240-row closure, including the 239-to-0 edge, and arbitrary-width
existence equivalence for the two scalar starts. Width is increased by one
in either explicit transport; no fixed-width equivalence is asserted. -/
namespace W20ScalarGauge
open W20ScalarT240
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option Elab.async false

theorem gaugeRows_getD (r shift t : Nat) (rows : List (List Nat)) (ht : t<240) :
    (gaugeRows r shift rows).getD t []=
      gaugeRow r t (rows.getD ((t+shift)%240) []) := by
  simp [gaugeRows,ht]

theorem cycle_transport_of_edge (shift delta : Nat) (he : EdgeTransport shift delta) :
    CycleTransport shift delta := by
  intro r width rows hc
  simp only [capsR,Bool.and_eq_true,decide_eq_true_eq] at hc ⊢
  refine ⟨gaugeRows_length _ _ _,?_⟩
  apply List.all_eq_true.mpr
  intro t ht
  have ht' : t<240 := List.mem_range.mp ht
  have hn : (t+1)%240<240 := by omega
  rw [gaugeRows_getD _ _ _ rows ht',gaugeRows_getD _ _ _ rows hn]
  have hu : (t+shift)%240<240 := by omega
  have hold := (List.all_eq_true.mp hc.2) ((t+shift)%240) (List.mem_range.mpr hu)
  have hindex : ((t+1)%240+shift)%240=(((t+shift)%240)+1)%240 := by omega
  rw [hindex]
  exact he r width t _ _ ht' hold

theorem forward_cycles : CycleTransport 142 1 :=
  cycle_transport_of_edge 142 1 forward_physical

theorem reverse_cycles : CycleTransport 62 5 :=
  cycle_transport_of_edge 62 5 reverse_physical

/-- Both scalar rotation classes have the same unrestricted-width existence
question. The concrete maps use independent 240-row traces and width W+1. -/
theorem exists_rotation_zero_iff_one :
    (∃width rows,capsR 0 width rows=true) ↔ (∃width rows,capsR 1 width rows=true) := by
  constructor
  · rintro ⟨width,rows,h⟩
    refine ⟨width+1,gaugeRows 1 142 rows,?_⟩
    simpa only [Nat.reduceAdd, Nat.reduceMod] using
      (forward_cycles ⟨0,by decide⟩ width rows h)
  · rintro ⟨width,rows,h⟩
    refine ⟨width+1,gaugeRows 0 62 rows,?_⟩
    simpa only [Nat.reduceAdd, Nat.reduceMod] using
      (reverse_cycles ⟨1,by decide⟩ width rows h)

#print axioms cycle_transport_of_edge
#print axioms forward_cycles
#print axioms reverse_cycles
#print axioms exists_rotation_zero_iff_one
end W20ScalarGauge
