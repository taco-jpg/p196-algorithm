import P196.PeriodicCapReturn.Full684QuadCertificate.Cut2.ReadData

namespace PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase129
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 20000000

/- Exact sparse rows from phases/129.json, SHA256 dd8c2d2e5395594c09ca8267cdb67503b634776fbcc7f16a5edefd98c08cfe59.
The original color column was verified zero before retaining code/rank.
These are untrusted certificate data; no check is assumed. -/
/- Representation repair after the original ReadBindings stack overflow.
The same 1473 ordered literal pairs are stored in ReadData.sourceTree.
The prior literal-array source is preserved; no check is assumed. -/
def entries : Array SparseEntry :=
  (ReadNormalForm.ReadTree.toList ReadData.sourceTree).toArray

end PeriodicCapReturn.Full684QuadCertificate.Cut2.Phase129
