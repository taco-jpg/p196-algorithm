import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009LocalRows

/-! Individual original row 2300. Every large-table lookup is an opaque equality;
closed transition checks below contain only one explicit boundary and state. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2300

open UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009LocalRows

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

private theorem source_payload : productPayload (⟨2300,by decide⟩ : ProductId)=
    (⟨2300,by decide⟩,⟨196,by decide⟩) := rfl

private theorem source_parent_outgoing : parentOutgoing (⟨2300,by decide⟩ : ParentId)=
    [] := rfl

private theorem source_product_outgoing : productOutgoing (⟨2300,by decide⟩ : ProductId)=
    [] := rfl

theorem row_at_2300 : RawRowAt 2300 := by
  change RawRowCertificate (⟨2300,by decide⟩ : ProductId)
  apply raw_row_of_lists (⟨2300,by decide⟩ : ProductId) (⟨2300,by decide⟩ : ParentId)
    (⟨196,by decide⟩ : PackedState) [] []
    source_payload source_parent_outgoing source_product_outgoing
  exact LocalRows.nil

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2300.row_at_2300

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2300
