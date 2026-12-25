import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Small proof adapters for the unchanged remaining saved Query13 predicates.
The saved arrays, ordered adjacency, seed IDs and monitor definitions are unchanged. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup

open FiniteTenRowProductSuccessorCoverage
open FiniteTenRowProductSuccessorCoverage.Query13
open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- An arbitrary saved position, with its large lookups supplied as opaque equalities. -/
theorem observation_of_lookups (p : ParentId) (j : Fin 5) (i : BaseId) (b : Boundary)
    (hh : parentHistory p j=i) (hb : row i=b) :
    observe (parentHistory p j)=boundaryObservation b := by
  rw [hh]
  change boundaryObservation (row i)=boundaryObservation b
  exact congrArg boundaryObservation hb

/-- Exactly the five updates in the existing seedAfter definition. -/
def fiveAfter (x0 x1 x2 x3 x4 : Observation) : PackedState :=
  FiniteTenRowGapMonitor.packedDelta
    (FiniteTenRowGapMonitor.packedDelta
      (FiniteTenRowGapMonitor.packedDelta
        (FiniteTenRowGapMonitor.packedDelta
          (FiniteTenRowGapMonitor.packedDelta FiniteTenRowGapMonitor.packedReset x0)
          x1)
        x2)
      x3)
    x4

/-- This proves only the original raw seed certificate, not transition admissibility
or a physical Entry. The inherited old monitor remains absent from the finite check. -/
theorem raw_seed_of_lookups (p : ParentId) (u : ProductId) (q : PackedState)
    (x0 x1 x2 x3 x4 : Observation)
    (hid : u.val=p.val)
    (hs : canonicalSeed p=u)
    (hp : productPayload u=(p,q))
    (h0 : observe (parentHistory p (⟨0,by decide⟩ : Fin 5))=x0)
    (h1 : observe (parentHistory p (⟨1,by decide⟩ : Fin 5))=x1)
    (h2 : observe (parentHistory p (⟨2,by decide⟩ : Fin 5))=x2)
    (h3 : observe (parentHistory p (⟨3,by decide⟩ : Fin 5))=x3)
    (h4 : observe (parentHistory p (⟨4,by decide⟩ : Fin 5))=x4)
    (hq : fiveAfter x0 x1 x2 x3 x4=q) :
    RawSeedCertificate p := by
  unfold RawSeedCertificate
  rw [hs,hp]
  refine ⟨hid,rfl,?_⟩
  change q=fiveAfter
    (observe (parentHistory p (⟨0,by decide⟩ : Fin 5)))
    (observe (parentHistory p (⟨1,by decide⟩ : Fin 5)))
    (observe (parentHistory p (⟨2,by decide⟩ : Fin 5)))
    (observe (parentHistory p (⟨3,by decide⟩ : Fin 5)))
    (observe (parentHistory p (⟨4,by decide⟩ : Fin 5)))
  rw [h0,h1,h2,h3,h4]
  exact hq.symm

/-- The one excluded head is proved rejected. Every retained tail entry is still
certified by the accepted ordered LocalRows interface. -/
theorem raw_row_of_rejected_head (u : ProductId) (p : ParentId) (q : PackedState)
    (vs : List ProductId) (r : ParentId) (rs : List ParentId)
    (hu : productPayload u=(p,q))
    (hp : parentOutgoing p=r::rs)
    (hv : productOutgoing u=vs)
    (hr : ¬ FiniteTenRowGapMonitor.packedMonitorOK q (finalObservation r))
    (h : LocalRows q vs rs) :
    RawRowCertificate u := by
  have heq : vs.map productPayload =
      ((r::rs).filter (fun a =>
        decide (FiniteTenRowGapMonitor.packedMonitorOK q (finalObservation a)))).map
        (fun a => (a,FiniteTenRowGapMonitor.packedDelta q (finalObservation a))) := by
    simpa [hr] using (all_allowed_map q h)
  change (productOutgoing u).map productPayload =
    ((parentOutgoing (productPayload u).1).filter (fun a =>
      decide (FiniteTenRowGapMonitor.packedMonitorOK (productPayload u).2
        (finalObservation a)))).map
      (fun a => (a,FiniteTenRowGapMonitor.packedDelta (productPayload u).2
        (finalObservation a)))
  simpa only [hu,hp,hv] using heq

#print axioms observation_of_lookups
#print axioms raw_seed_of_lookups
#print axioms raw_row_of_rejected_head

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.RemainingLookup
