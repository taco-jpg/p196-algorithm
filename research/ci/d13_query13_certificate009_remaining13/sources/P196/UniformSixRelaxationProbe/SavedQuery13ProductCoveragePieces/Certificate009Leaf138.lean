import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2208
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2209
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2210
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2211
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2212
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2213
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2214
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2215
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2216
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2217
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2218
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2219
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2220
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2221
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2222
import P196.UniformSixRelaxationProbe.SavedQuery13ProductCoveragePieces.Certificate009Row2223

/-! Reassembly of the unchanged RowBlock 138 from individual original rows.
No saved data or predicate is changed; large-array lookups are factored before transition checks. -/
namespace UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf138

open FiniteTenRowProductSuccessorCoverage
open FiniteTenRowProductSuccessorCoverage.Query13

set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

theorem row_block_138 : RowBlock 138 := by
  change ∀ i : Fin 16, RawRowAt (2208+i.val)
  exact Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2208.row_at_2208)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2209.row_at_2209)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2210.row_at_2210)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2211.row_at_2211)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2212.row_at_2212)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2213.row_at_2213)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2214.row_at_2214)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2215.row_at_2215)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2216.row_at_2216)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2217.row_at_2217)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2218.row_at_2218)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2219.row_at_2219)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2220.row_at_2220)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2221.row_at_2221)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2222.row_at_2222)
    (Fin.cases (UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Rows.Row2223.row_at_2223)
    (fun i => Fin.elim0 i))))))))))))))))

#print axioms UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf138.row_block_138

end UniformSixRelaxationProbe.SavedQuery13ProductCoverage.Certificate009Leaf138
