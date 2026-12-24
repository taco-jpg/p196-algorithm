import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Periods
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase129
import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase130

/-! First numerical pilot only: actual row129 has1473 labelled sources.
The full rowB still checks every bounded four-tuple. This certificate has
only rows129/130, so no global checkB or head-forcing theorem is asserted. -/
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
  decide

#print axioms row129_checked
end PeriodicCapReturn.Full684QuadCertificate.Cut2
