import P196.UniformSixRelaxationProbe.StationaryGraphCertificateCore
import P196.UniformSixRelaxationProbe.StationaryTripleRankData

/-!
SOURCE ONLY, UNCOMPILED.

The reference source forced by an odd one-cell shear is retained by the
existing saved159 core list at every phase. This is a lookup witness in
the unchanged accepted source data, not a new graph census or a physical
path construction. The source inlet remains uniform(p)/10.

Consequently, reference-source equality alone cannot contradict a supplied
core index. No Edge, Fields.Laws, MWEdge acceptance, full cap return, old
monitor Entry, or hidden-history return is asserted here.
-/
namespace NeutralNineCap.EightBulkD13ReferenceCoreMembership

open UniformSixRelaxationProbe.StationaryTripleCycle (Phase uniform)
open UniformSixRelaxationProbe.StationaryTripleProjection (Vertex)
open UniformSixRelaxationProbe.StationaryGraphCertificate (encode)
open UniformSixRelaxationProbe.StationaryTripleRankData (coreCount coreId)

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 4000000
set_option maxRecDepth 1000

/-- Six explicit positions in the original saved159 list. -/
private def referenceIndex (p : Phase) : Fin coreCount :=
  match p.val with
  | 0 => ⟨4,by change 4<159; omega⟩
  | 1 => ⟨45,by change 45<159; omega⟩
  | 2 => ⟨76,by change 76<159; omega⟩
  | 3 => ⟨109,by change 109<159; omega⟩
  | 4 => ⟨126,by change 126<159; omega⟩
  | _ => ⟨151,by change 151<159; omega⟩

/-- The SAME reference coefficient triple and its determined forward inlet
have an original saved-core index. The six equalities reduce directly to
the published coreIds literal; no graph predicate is recomputed. -/
theorem reference_vertex_coreId (p : Phase) :
    ∃ i : Fin coreCount,
      coreId i = encode p
        (⟨uniform p.val,uniform p.val,uniform p.val,uniform p.val/10⟩ :
          Vertex) := by
  refine ⟨referenceIndex p,?_⟩
  rcases p with ⟨p,hp⟩
  have hpCases : p=0 ∨ p=1 ∨ p=2 ∨ p=3 ∨ p=4 ∨ p=5 := by omega
  rcases hpCases with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

#print axioms reference_vertex_coreId

end NeutralNineCap.EightBulkD13ReferenceCoreMembership
