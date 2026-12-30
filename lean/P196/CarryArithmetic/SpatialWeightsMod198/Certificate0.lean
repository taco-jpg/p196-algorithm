import P196.CarryArithmetic.SpatialWeightsMod198.CertificateData

namespace PaperSpatialWeightsMod198

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem integerCertificate0_tags : integerCertificate0.all (fun term => validTag term.1) = true := by
  decide +kernel

theorem integerCertificate0_checked :
    normalizeMod 0 (combine integerCertificate0 equationTerms) = [(0, -rhs0)] := by
  decide +kernel

end PaperSpatialWeightsMod198
