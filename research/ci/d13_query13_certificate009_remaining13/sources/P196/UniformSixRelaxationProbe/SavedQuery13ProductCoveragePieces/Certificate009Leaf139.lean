import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2224
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2225
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2226
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2227
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2228
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2229
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2230
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2231
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2232
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2233
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2234
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2235
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2236
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2237
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2238
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2239

/-! Reassembly of the unchanged RowBlock 139 from individual original rows.
No saved data or predicate is changed; large-array lookups are factored before transition checks. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf139

open FiniteTenRowProductSuccessorCoverage
open FiniteTenRowProductSuccessorCoverage.Query13

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem row_block_139 : RowBlock 139 := by
  change ∀ i : Fin 16, RawRowAt (2224+i.val)
  exact Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2224.row_at_2224)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2225.row_at_2225)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2226.row_at_2226)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2227.row_at_2227)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2228.row_at_2228)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2229.row_at_2229)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2230.row_at_2230)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2231.row_at_2231)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2232.row_at_2232)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2233.row_at_2233)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2234.row_at_2234)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2235.row_at_2235)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2236.row_at_2236)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2237.row_at_2237)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2238.row_at_2238)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2239.row_at_2239)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf139.row_block_139

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf139
