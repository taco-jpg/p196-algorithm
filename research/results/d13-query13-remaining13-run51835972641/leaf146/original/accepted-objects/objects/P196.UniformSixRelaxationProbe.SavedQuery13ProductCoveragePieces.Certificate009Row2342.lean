import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2342. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2342

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2342,by decide⟩ : ProductId)=
    (⟨2342,by decide⟩,⟨0,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2342,by decide⟩ : ParentId)=
    [] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2342,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2342 : RawRowAt 2342 := by
  change RawRowCertificate (⟨2342,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2342,by decide⟩ : ProductId) (⟨2342,by decide⟩ : ParentId)
    (⟨0,by decide⟩ : PackedState) [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2342.row_at_2342

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2342
