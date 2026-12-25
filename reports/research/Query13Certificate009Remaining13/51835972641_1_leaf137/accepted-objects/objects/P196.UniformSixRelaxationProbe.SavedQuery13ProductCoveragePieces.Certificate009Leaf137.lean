import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2192
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2193
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2194
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2195
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2196
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2197
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2198
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2199
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2200
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2201
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2202
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2203
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2204
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2205
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2206
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2207

/-! Reassembly of the unchanged RowBlock 137 from individual original rows.
No saved data or predicate is changed; large-array lookups are factored before transition checks. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf137

open FiniteTenRowProductSuccessorCoverage
open FiniteTenRowProductSuccessorCoverage.Query13

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem row_block_137 : RowBlock 137 := by
  change ∀ i : Fin 16, RawRowAt (2192+i.val)
  exact Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2192.row_at_2192)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2193.row_at_2193)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2194.row_at_2194)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2195.row_at_2195)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2196.row_at_2196)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2197.row_at_2197)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2198.row_at_2198)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2199.row_at_2199)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2200.row_at_2200)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2201.row_at_2201)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2202.row_at_2202)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2203.row_at_2203)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2204.row_at_2204)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2205.row_at_2205)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2206.row_at_2206)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2207.row_at_2207)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf137.row_block_137

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf137
