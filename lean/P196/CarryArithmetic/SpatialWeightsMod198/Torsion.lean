import P196.CarryArithmetic.SpatialWeightsMod198.CertificateData

namespace PaperSpatialWeightsMod198

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem torsionCertificate_tags : torsionCertificate.all (fun term => validTag term.1) = true := by
  decide +kernel

theorem torsionCertificate_checked :
    normalizeMod 4 (combine torsionCertificate equationTerms) = [(0, 2)] := by
  decide +kernel

end PaperSpatialWeightsMod198
