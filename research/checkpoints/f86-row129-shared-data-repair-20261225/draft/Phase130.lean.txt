import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.ReadData

namespace PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase130
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

/- Exact sparse rows from phases/130.json, SHA256 a5a7b148c17da9e3bbd5596a53c784ce8fb0cdb4ab0564ab5638e6cb1b464989.
The original color column was verified zero before retaining code/rank.
These are untrusted certificate data; no check is assumed. -/
/- Representation repair after the original ReadBindings stack overflow.
The same 12086 ordered literal pairs are stored in ReadData.targetTree.
The prior literal-array source is preserved; no check is assumed. -/
def entries : Array SparseEntry :=
  (ReadNormalForm.ReadTree.toList ReadData.targetTree).toArray

end PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase130
