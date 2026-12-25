import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Periods
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase129
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase130
import P196.PeriodicCapReturn.Full684QuadCertificate.SparseCoverage

/-! Repaired numerical pilot source, not yet verified. The original full
row129 statement and both original adjacent data rows are unchanged.
The existing sparse-coverage theorem reduces the numerical obligation to
1473 stored entries, each checked by the original nodeAtB with all 38
physical successor witnesses. No global checkB is asserted. -/
namespace PeriodicCapReturn.Full684QuadCertificate.Cut2
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

def pilotRows : Nat → Array SparseEntry
  | 129 => Phase129.entries
  | 130 => Phase130.entries
  | _ => #[]

def pilotCertificate : Certificate :=
  sparseCertificate pilotRows periodEntries

theorem row129_checked : rowB pilotCertificate 2 129=true := by
  exact PeriodicCapReturn.Full684QuadCertificate.SparseCoverage.rowB_of_sparseRowB
    pilotRows periodEntries 2 129 (by decide)

#print axioms row129_checked
end PeriodicCapReturn.Full684QuadCertificate.Cut2
