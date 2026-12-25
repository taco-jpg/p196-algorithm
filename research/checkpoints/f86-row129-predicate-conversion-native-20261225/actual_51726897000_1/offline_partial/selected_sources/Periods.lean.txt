import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.ReadData

namespace PeriodicCapReturn.Full684QuadCertificate.Cut2
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

/- Exact root-rank periods from root_components.json, SHA256 f5fb6276a7486bc040f6a7886560185b30e71f422d21e1a7cdcc7ae6779002cd.
All unlisted ranks use the Lookup default1. -/
/- Representation repair after the original ReadBindings stack overflow.
The same 1405 ordered literal pairs are stored in ReadData.periodTree.
The prior literal-array source is preserved; no check is assumed. -/
def periodEntries : Array PeriodEntry :=
  (ReadNormalForm.ReadTree.toList ReadData.periodTree).toArray

end PeriodicCapReturn.Full684QuadCertificate.Cut2
