import P196.CarryArithmetic.SpatialWeightsMod198.CertificateData

namespace PaperSpatialWeightsMod198

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem integerCertificate1_tags : integerCertificate1.all (fun term => validTag term.1) = true := by
  decide +kernel

theorem integerCertificate1_checked :
    normalizeMod 0 (combine integerCertificate1 equationTerms) = [(0, -rhs1)] := by
  decide +kernel

end PaperSpatialWeightsMod198
