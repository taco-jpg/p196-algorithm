import P196.NeutralNineCap.EightBulkTwoColumnCycles
import P196.NeutralNineCap.EightBulkDepthChainProduction.Depth3
import P196.NeutralNineCap.EightBulkPrefixCertificateWalk
import P196.NeutralNineCap.RangeAssemblies.DepthTwoSource

/-! Source-only symbolic obstruction to the all-canonical first23 premise.
The two existing checked cycles are used only as prefix-relation witnesses.
No physical tail, new finite predicate, or retained-D3 membership is asserted.
All imported mathematical dependencies belong to the exact accepted615 map. -/
namespace NeutralNineCap.EightBulkFirst23CanonicalObstruction

open N152CarrySeparation.TerminalPrefixProduct.LiteralBridge
open NeutralNineCap.EightBulkFiniteCertificate
open NeutralNineCap.EightBulkPrefixReturn
open NeutralNineCap.EightBulkPrefixCertificateWalk
open NeutralNineCap.EightBulkCanonicalDomain
open NeutralNineCap.EightBulkDepthChainProduction
open P196.FiniteRankCertificate

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

def First23Good (v : Vertex) : Prop :=
  v.phase.val < 23 →
    (v.cells.getLast?.getD 0 + v.bit) / 10 =
      (EightBulkRotation.rightFrameAt v.phase.val).highIn

def CanonicalFirst23 (hI : D2Inverse) : Prop :=
  ∀ i : Fin (domain3 hI).count, First23Good ((domain3 hI).vertex i)

/-- This distinct retained-D3 premise is left unresolved. -/
def RetainedFirst23 (hI : D2Inverse) : Prop :=
  ∀ j : Fin RetainedTreeRecovered.Depth3.retainedCount,
    First23Good ((domain3 hI).vertex (kept3 hI j))

private def cycleRows (w : Nat → EightBulkTwoColumnCycles.Vertex)
    (t : Nat) : List Nat :=
  [(w t).state.x.val,(w t).state.y.val]

private def cycleBit (w : Nat → EightBulkTwoColumnCycles.Vertex)
    (t : Nat) : Nat := (w t).state.b.val

private theorem cycle_state_bit
    (w : Nat → EightBulkTwoColumnCycles.Vertex) (t : Nat) :
    (stateAt (cycleRows w) (cycleBit w) t).bit=(w t).state.b.val := by
  rfl

private theorem cycle_periodic
    (vertices : Array EightBulkTwoColumnCycles.Vertex) (t : Nat) :
    EightBulkTwoColumnCycles.periodicWalk 1 vertices (t+304) =
      EightBulkTwoColumnCycles.periodicWalk 1 vertices t := by
  simp only [EightBulkTwoColumnCycles.periodicWalk,Nat.mul_one,
    Nat.add_mod,Nat.mod_self,Nat.add_zero,Nat.mod_mod]

/-- Retain the original cycle's complete positive-lap Step statements.
The period here is the existing witness period, not a compressed physical cap. -/
private theorem cycle_prefix_walk
    (w : Nat → EightBulkTwoColumnCycles.Vertex)
    (hclosed : ∀ k : Nat, 0<k →
      EightBulkTwoColumnCycles.ClosedPrefixWalk w (304*k))
    (hperiodic : ∀ t, w (t+304)=w t) :
    PeriodicPrefixWalk 2 1 (cycleRows w) (cycleBit w) := by
  refine ⟨?_,?_,?_⟩
  · intro t
    refine ⟨rfl,?_,?_⟩
    · intro z hz
      change z ∈ [(w t).state.x.val,(w t).state.y.val] at hz
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hz
      rcases hz with rfl | rfl
      · have hx := (w t).state.x.isLt
        omega
      · have hy := (w t).state.y.isLt
        omega
    · have hb := (w t).state.b.isLt
      change (w t).state.b.val≤1
      omega
  · intro t
    have ht : t<304*(t+1) := by omega
    have he := (hclosed (t+1) (by omega)).2.1 ⟨t,ht⟩
    exact (EightBulkPrefixLift.two_cell_step_iff
      (EightBulkTwoColumnGraph.clock t) (w t).state (w (t+1)).state).2 he
  · intro t
    change cycleRows w (t+304)=cycleRows w t ∧
      cycleBit w (t+304)=cycleBit w t
    constructor
    · unfold cycleRows
      rw [hperiodic t]
    · unfold cycleBit
      rw [hperiodic t]

/-- Use the complete accepted D2 graph and its SAME guarded rank/selector. -/
private theorem cycle_rows_in_kept2
    (w : Nat → EightBulkTwoColumnCycles.Vertex)
    (hw : PeriodicPrefixWalk 2 1 (cycleRows w) (cycleBit w)) :
    ∀ t, ∃ j : Fin EightBulkDepthTwoProduction.retainedCount,
      EightBulkDepthTwoProduction.domain.vertex
        (EightBulkDepthTwoProduction.kept j) =
          stateAt (cycleRows w) (cycleBit w) t := by
  let C := EightBulkDepthTwoProduction.graph
    NeutralNineCap.RangeAssemblies.DepthTwoSource.full_range
  have hcover : ∀ t, ∃ i : Fin C.count,
      C.vertex i=stateAt (cycleRows w) (cycleBit w) t := by
    intro t
    exact EightBulkBaseDomain.base_covers (EightBulkTwoColumnGraph.clock t)
      (w t).state.x.val (w t).state.y.val (w t).state.b.val
      (by have hx := (w t).state.x.isLt; omega)
      (by have hy := (w t).state.y.isLt; omega)
      (by have hb := (w t).state.b.isLt; omega)
  exact periodic_walk_in_kept 2 1 (cycleRows w) (cycleBit w)
    (by omega) hw C EightBulkDepthTwoProduction.retainedCount
    EightBulkDepthTwoProduction.kept EightBulkDepthTwoProduction.rank_zero_cover
    hcover

/-- Both existential witnesses inhabit the SAME actual D2 retained selector.
Their opposite bits at the SAME original phase1 were previously checked. -/
theorem kept2_opposite_phase_one :
    (∃ j : Fin EightBulkDepthTwoProduction.retainedCount,
      let p := EightBulkDepthTwoProduction.domain.vertex
        (EightBulkDepthTwoProduction.kept j)
      p.phase.val=1 ∧ p.bit=0) ∧
    (∃ j : Fin EightBulkDepthTwoProduction.retainedCount,
      let p := EightBulkDepthTwoProduction.domain.vertex
        (EightBulkDepthTwoProduction.kept j)
      p.phase.val=1 ∧ p.bit=1) := by
  have ho : PeriodicPrefixWalk 2 1
      (cycleRows EightBulkTwoColumnCycles.originalWalk)
      (cycleBit EightBulkTwoColumnCycles.originalWalk) :=
    cycle_prefix_walk EightBulkTwoColumnCycles.originalWalk
      (fun k hk => (EightBulkTwoColumnCycles.original_all_positive_laps k hk).1)
      (fun t => cycle_periodic EightBulkTwoColumnCycles.originalVertices t)
  have hs : PeriodicPrefixWalk 2 1
      (cycleRows EightBulkTwoColumnCycles.spliceWalk)
      (cycleBit EightBulkTwoColumnCycles.spliceWalk) :=
    cycle_prefix_walk EightBulkTwoColumnCycles.spliceWalk
      (fun k hk => (EightBulkTwoColumnCycles.splice_all_positive_laps k hk).1)
      (fun t => cycle_periodic EightBulkTwoColumnCycles.spliceVertices t)
  constructor
  · obtain ⟨j,hj⟩ := cycle_rows_in_kept2 EightBulkTwoColumnCycles.originalWalk ho 1
    refine ⟨j,?_,?_⟩
    · have hp := congrArg (fun v : Vertex => v.phase.val) hj
      change (EightBulkDepthTwoProduction.domain.vertex
        (EightBulkDepthTwoProduction.kept j)).phase.val=1 at hp
      exact hp
    · calc
        (EightBulkDepthTwoProduction.domain.vertex
          (EightBulkDepthTwoProduction.kept j)).bit =
            (EightBulkTwoColumnCycles.originalWalk 1).state.b.val := by
          have hb := congrArg (fun v : Vertex => v.bit) hj
          exact hb.trans (cycle_state_bit EightBulkTwoColumnCycles.originalWalk 1)
        _ = 0 := EightBulkTwoColumnCycles.original_opening_bits_zero ⟨1,by omega⟩
  · obtain ⟨j,hj⟩ := cycle_rows_in_kept2 EightBulkTwoColumnCycles.spliceWalk hs 1
    refine ⟨j,?_,?_⟩
    · have hp := congrArg (fun v : Vertex => v.phase.val) hj
      change (EightBulkDepthTwoProduction.domain.vertex
        (EightBulkDepthTwoProduction.kept j)).phase.val=1 at hp
      exact hp
    · calc
        (EightBulkDepthTwoProduction.domain.vertex
          (EightBulkDepthTwoProduction.kept j)).bit =
            (EightBulkTwoColumnCycles.spliceWalk 1).state.b.val := by
          have hb := congrArg (fun v : Vertex => v.bit) hj
          exact hb.trans (cycle_state_bit EightBulkTwoColumnCycles.spliceWalk 1)
        _ = 1 := EightBulkTwoColumnCycles.splice_opening_checks.2.2.2

private theorem last_append_singleton (L : List Nat) (z : Nat) :
    (L++[z]).getLast?.getD 0=z := by
  induction L with
  | nil => rfl
  | cons a L ih =>
    cases L with
    | nil => rfl
    | cons b L => exact ih

private theorem lifted_quotient {depth k : Nat} (D : Domain depth)
    (kept : Fin k → Fin D.count) (i : Fin (19*k)) :
    ((liftVertex D kept i).cells.getLast?.getD 0 +
        (liftVertex D kept i).bit)/10 =
      (D.vertex (kept (parentIndex i))).bit := by
  change (((D.vertex (kept (parentIndex i))).cells++
      [fiberCell (bitFin D (kept (parentIndex i))) (fiberIndex i)]).getLast?.getD 0+
        fiberBit (bitFin D (kept (parentIndex i))) (fiberIndex i))/10 =
      (D.vertex (kept (parentIndex i))).bit
  rw [last_append_singleton]
  exact (carry_fiber_sound (bitFin D (kept (parentIndex i))) (fiberIndex i)).2.2

private theorem first23_at_parent {depth k : Nat} (D : Domain depth)
    (kept : Fin k → Fin D.count)
    (hall : ∀ i : Fin (19*k), First23Good (liftVertex D kept i))
    (j : Fin k) (hphase : (D.vertex (kept j)).phase.val<23) :
    (D.vertex (kept j)).bit =
      (EightBulkRotation.rightFrameAt (D.vertex (kept j)).phase.val).highIn := by
  let e : Fin 19 := ⟨0,by omega⟩
  let i := joinIndex j e
  have hp : parentIndex i=j := parent_join j e
  have ht : (liftVertex D kept i).phase=(D.vertex (kept j)).phase := by
    change (D.vertex (kept (parentIndex i))).phase=(D.vertex (kept j)).phase
    rw [hp]
  have hq := lifted_quotient D kept i
  rw [hp] at hq
  have hc := hall i
  unfold First23Good at hc
  have he := hc (by rw [ht]; exact hphase)
  rw [hq,ht] at he
  exact he

/-- Generic contradiction over two retained parents at the SAME phase.
No assertion about the retained subset at the next depth is used. -/
theorem not_all_lifted_first23_of_opposite_parents
    {depth k : Nat} (D : Domain depth) (kept : Fin k → Fin D.count)
    (h0 : ∃ j : Fin k, (D.vertex (kept j)).phase.val=1 ∧
      (D.vertex (kept j)).bit=0)
    (h1 : ∃ j : Fin k, (D.vertex (kept j)).phase.val=1 ∧
      (D.vertex (kept j)).bit=1) :
    ¬ (∀ i : Fin (19*k), First23Good (liftVertex D kept i)) := by
  intro hall
  obtain ⟨j0,hp0,hb0⟩ := h0
  obtain ⟨j1,hp1,hb1⟩ := h1
  have he0 := first23_at_parent D kept hall j0 (by rw [hp0]; omega)
  have he1 := first23_at_parent D kept hall j1 (by rw [hp1]; omega)
  rw [hp0,hb0] at he0
  rw [hp1,hb1] at he1
  omega

/-- The proposed all-canonical first23 premise is impossible for each SAME
actual domain3 hI. The retained-D3 premise above remains a separate question. -/
theorem canonical_first23_impossible (hI : D2Inverse) :
    ¬ CanonicalFirst23 hI := by
  obtain ⟨h0,h1⟩ := kept2_opposite_phase_one
  change ¬ (∀ i : Fin (19*EightBulkDepthTwoProduction.retainedCount),
    First23Good (liftVertex EightBulkDepthTwoProduction.domain
      EightBulkDepthTwoProduction.kept i))
  exact not_all_lifted_first23_of_opposite_parents
    EightBulkDepthTwoProduction.domain EightBulkDepthTwoProduction.kept h0 h1

#print axioms kept2_opposite_phase_one
#print axioms not_all_lifted_first23_of_opposite_parents
#print axioms canonical_first23_impossible
end NeutralNineCap.EightBulkFirst23CanonicalObstruction
