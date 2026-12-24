import P196.UniformSixRelaxationProbe.GapBinaryProductCycle
import P196.UniformSixRelaxationProbe.EvenTripleZeroSevenTurn

/-! Universal physical separation of the actual sixth-query observations.
Only the observed w column and its actual inlet bits are matched.
No hidden fourth/deeper witness is fixed or assumed periodic.
The finite obstruction crosses the displayed period seam in actual time.
Pending strict compilation, same-object replay and imported audits. -/
namespace UniformSixRelaxationProbe.GapBinaryPhysicalSeparation
open Agent120.Neutral LatticeBand MovingWall N76AssemblyMod11 N76CycleLift
open N228Construction N76UniformTwoCap N76PhysicalBridge
open SpatialFourRigidity.PeriodFree
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 10000
set_option maxHeartbeats 6000000

/-- Only rows6..13 and source inlets8,9,11,12 are consumed. -/
theorem observed_wb_not_physical {M : Nat}
    (E : Nat → MWEdge) (h : Fields.Laws E M 13) (K : Nat)
    (hK : K+3<M)
    (ho : ∀ u, 6≤u → u≤13 → origin u+4≤K)
    (hw : ∀ i, i≤13 → Fields.column E i K=(GapBinaryProductCycle.cycle i).w)
    (hb : ∀ i, i<13 → Fields.inlet E i K=GapBinaryProductCycle.recordedInlet i) :
    False := by
  have ho' : ∀ u, 6≤u → u≤6+7 → origin u+5≤K+1 := by
    intro u hu hU
    have hou := ho u hu (by omega)
    omega
  have hs := EvenTripleZeroSevenTurn.no_even_zero_zero_zero_seven_fifteen_five_eleven_six
    E h 6 (K+1) (by decide) (by omega) (by decide) ho'
  have hcol : K+1-1=K := by omega
  rw [hcol] at hs
  exact hs
    ((hw 6 (by decide)).trans (by decide +kernel))
    ((hw 7 (by decide)).trans (by decide +kernel))
    ((hw 8 (by decide)).trans (by decide +kernel))
    ((hw 9 (by decide)).trans (by decide +kernel))
    ((hw 10 (by decide)).trans (by decide +kernel))
    ((hw 11 (by decide)).trans (by decide +kernel))
    ((hw 12 (by decide)).trans (by decide +kernel))
    ((hw 13 (by decide)).trans (by decide +kernel))
    ((hb 8 (by decide)).trans (by decide +kernel))
    ((hb 9 (by decide)).trans (by decide +kernel))
    ((hb 11 (by decide)).trans (by decide +kernel))
    ((hb 12 (by decide)).trans (by decide +kernel))

theorem first228_observed_wb_not_physical
    (Q : Nat → List Nat) (h : First228 Q) (K : Nat)
    (hK : K+3<(Q 0).length)
    (ho : ∀ u, 6≤u → u≤13 → origin u+4≤K)
    (hw : ∀ i, i≤13 →
      SpatialFourRigidity.column Q i K=(GapBinaryProductCycle.cycle i).w)
    (hb : ∀ i, i<13 →
      Fields.inlet (edge228 Q) i K=GapBinaryProductCycle.recordedInlet i) :
    False := by
  exact observed_wb_not_physical (edge228 Q)
    (First228Fields.first228_column_laws Q h 13) K hK ho hw hb

/-- The SAME observations satisfy every certified local condition forever,
yet no physical field under the finite margins matches their w,b prefix.
This excludes a realization converse; it does not decide P196. -/
theorem recurrent_relaxation_without_physical_match :
    (∀ t, GapBinaryProductCycle.Certificate
      (IntervalProductTwelveCycle.phase6 t)
      (fun i => GapBinaryProductCycle.cycle (t+i))) ∧
    (∀ t, GapBinaryProductCycle.cycle (t+12)=GapBinaryProductCycle.cycle t) ∧
    (∀ t, StationaryTripleCycle.lowWCarry (GapBinaryProductCycle.cycle t)=
      GapBinaryProductCycle.recordedInlet t) ∧
    (∀ k, (GapBinaryProductCycle.cycle (12*k+0)).x≠
      StationaryTripleCycle.uniform (12*k+0)) ∧
    ¬∃ (M : Nat) (E : Nat → MWEdge) (K : Nat),
      Fields.Laws E M 13 ∧ K+3<M ∧
      (∀ u, 6≤u → u≤13 → origin u+4≤K) ∧
      (∀ i, i≤13 → Fields.column E i K=(GapBinaryProductCycle.cycle i).w) ∧
      (∀ i, i<13 → Fields.inlet E i K=GapBinaryProductCycle.recordedInlet i) := by
  refine ⟨GapBinaryProductCycle.infinite_certificate,
    GapBinaryProductCycle.cycle_periodic,
    GapBinaryProductCycle.infinite_recorded_inlets,
    GapBinaryProductCycle.recurrent_nonreference,?_⟩
  intro hex
  rcases hex with ⟨M,E,K,h,hK,ho,hw,hb⟩
  exact observed_wb_not_physical E h K hK ho hw hb

#print axioms observed_wb_not_physical
#print axioms first228_observed_wb_not_physical
#print axioms recurrent_relaxation_without_physical_match
end UniformSixRelaxationProbe.GapBinaryPhysicalSeparation
