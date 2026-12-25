import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData

namespace PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

/- Exact original2123 ordered pairs, shared with proof reads through sourceTree.
Original source SHA256 cc709d2343cb81de64b5781669ac1455e9b50c5ac0c6b8beab66fd54ededc376 is preserved separately. -/
def entries : Array SparseEntry :=
  (PeriodicCapReturn.Full684QuadCertificate.Cut2.Row128.ReadData.sourceTree.toList).toArray

end PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase128
