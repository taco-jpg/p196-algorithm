import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Definitions

/-! Factored proof interface for the unchanged RowBlock 134.
No saved array, recorded arrow, monitor predicate, or table is replaced. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

open FiniteTenRowProductSuccessorCoverage
open FiniteTenRowProductSuccessorCoverage.Query13

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private instance packedOKDecidable (q : PackedState) (x : Observation) :
    Decidable (FiniteTenRowGapMonitor.packedMonitorOK q x) := by
  unfold FiniteTenRowGapMonitor.packedMonitorOK FiniteTenRowGapMonitor.monitorOK
  infer_instance

/-- The existing observation body with its boundary supplied explicitly. -/
def boundaryObservation (r : Boundary) : Observation where
  phase := r.phase
  value := fun d =>
    if d.val=0 then r.w else if d.val=1 then r.z else r.x
  low := fun d =>
    if d.val=0 then r.b else if d.val=1 then zLow r else xLow r

def finalObservation (p : ParentId) : Observation :=
  observe (parentHistory p FiniteRetainedHistoryFold.lastIndex)

/-- Ordered local evidence for the exact supplied source and target lists. -/
inductive LocalRows (q : PackedState) : List ProductId → List ParentId → Prop
  | nil : LocalRows q [] []
  | cons {v : ProductId} {r : ParentId} {vs : List ProductId} {rs : List ParentId}
      (head : productPayload v=(r,FiniteTenRowGapMonitor.packedDelta q (finalObservation r)) ∧
        FiniteTenRowGapMonitor.packedMonitorOK q (finalObservation r))
      (tail : LocalRows q vs rs) : LocalRows q (v::vs) (r::rs)

theorem final_observation_of_lookups (p : ParentId) (i : BaseId) (b : Boundary)
    (hh : parentHistory p FiniteRetainedHistoryFold.lastIndex=i)
    (hb : row i=b) :
    finalObservation p=boundaryObservation b := by
  unfold finalObservation
  rw [hh]
  change boundaryObservation (row i)=boundaryObservation b
  exact congrArg boundaryObservation hb

/-- A transition fact contains no access to a saved array. -/
theorem pair_of_lookups (v : ProductId) (r : ParentId)
    (q q' : PackedState) (x : Observation)
    (hp : productPayload v=(r,q'))
    (hx : finalObservation r=x)
    (ht : FiniteTenRowGapMonitor.packedMonitorOK q x ∧
      FiniteTenRowGapMonitor.packedDelta q x=q') :
    productPayload v=(r,FiniteTenRowGapMonitor.packedDelta q (finalObservation r)) ∧
      FiniteTenRowGapMonitor.packedMonitorOK q (finalObservation r) := by
  have hd : FiniteTenRowGapMonitor.packedDelta q (finalObservation r)=q' :=
    (congrArg (FiniteTenRowGapMonitor.packedDelta q) hx).trans ht.2
  refine ⟨hp.trans (congrArg (fun s : PackedState => (r,s)) hd.symm), ?_⟩
  exact hx.symm ▸ ht.1

/-- This list proof preserves every supplied entry and its order.
It is used only where each original parent entry is proved allowed. -/
theorem all_allowed_map (q : PackedState)
    {vs : List ProductId} {rs : List ParentId}
    (h : LocalRows q vs rs) :
    vs.map productPayload =
      (rs.filter (fun r =>
        decide (FiniteTenRowGapMonitor.packedMonitorOK q (finalObservation r)))).map
        (fun r => (r,FiniteTenRowGapMonitor.packedDelta q (finalObservation r))) := by
  induction h with
  | nil => rfl
  | cons hr _htail ih =>
    rcases hr with ⟨hp,ha⟩
    simp [hp,ha,ih]

/-- The conclusion is the original predicate, with exact saved lists and payload. -/
theorem raw_row_of_lists (u : ProductId) (p : ParentId) (q : PackedState)
    (vs : List ProductId) (rs : List ParentId)
    (hu : productPayload u=(p,q))
    (hp : parentOutgoing p=rs)
    (hv : productOutgoing u=vs)
    (h : LocalRows q vs rs) :
    RawRowCertificate u := by
  change (productOutgoing u).map productPayload =
    ((parentOutgoing (productPayload u).1).filter (fun r =>
      decide (FiniteTenRowGapMonitor.packedMonitorOK (productPayload u).2
        (finalObservation r)))).map
        (fun r => (r,FiniteTenRowGapMonitor.packedDelta (productPayload u).2
          (finalObservation r)))
  simpa only [hu,hp,hv] using (all_allowed_map q h)

#print axioms final_observation_of_lookups
#print axioms pair_of_lookups
#print axioms all_allowed_map
#print axioms raw_row_of_lists

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows
