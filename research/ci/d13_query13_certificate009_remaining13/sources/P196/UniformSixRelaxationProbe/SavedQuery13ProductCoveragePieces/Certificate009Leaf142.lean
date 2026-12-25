import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2272
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2273
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2274
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2275
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2276
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2277
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2278
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2279
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2280
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2281
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2282
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2283
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2284
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2285
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2286
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2287

/-! Reassembly of the unchanged RowBlock 142 from individual original rows.
No saved data or predicate is changed; large-array lookups are factored before transition checks. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf142

open FiniteTenRowProductSuccessorCoverage
open FiniteTenRowProductSuccessorCoverage.Query13

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem row_block_142 : RowBlock 142 := by
  change ∀ i : Fin 16, RawRowAt (2272+i.val)
  exact Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2272.row_at_2272)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2273.row_at_2273)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2274.row_at_2274)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2275.row_at_2275)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2276.row_at_2276)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2277.row_at_2277)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2278.row_at_2278)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2279.row_at_2279)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2280.row_at_2280)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2281.row_at_2281)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2282.row_at_2282)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2283.row_at_2283)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2284.row_at_2284)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2285.row_at_2285)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2286.row_at_2286)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2287.row_at_2287)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf142.row_block_142

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf142
