import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2320
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2321
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2322
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2323
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2324
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2325
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2326
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2327
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2328
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2329
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2330
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2331
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2332
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2333
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2334
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2335

/-! Reassembly of the unchanged RowBlock 145 from individual original rows.
No saved data or predicate is changed; large-array lookups are factored before transition checks. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf145

open FiniteTenRowProductSuccessorCoverage
open FiniteTenRowProductSuccessorCoverage.Query13

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem row_block_145 : RowBlock 145 := by
  change ∀ i : Fin 16, RawRowAt (2320+i.val)
  exact Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2320.row_at_2320)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2321.row_at_2321)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2322.row_at_2322)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2323.row_at_2323)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2324.row_at_2324)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2325.row_at_2325)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2326.row_at_2326)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2327.row_at_2327)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2328.row_at_2328)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2329.row_at_2329)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2330.row_at_2330)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2331.row_at_2331)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2332.row_at_2332)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2333.row_at_2333)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2334.row_at_2334)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2335.row_at_2335)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf145.row_block_145

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf145
