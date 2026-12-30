import P196.SevenColumnCertificates.Prefix739.Rank739
import P196.SevenColumnCertificates.Prefix739.ShortWidths.ShortChecksBase
namespace SevenColumn.Certificate739
open Certificate ShortBoundary
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem shortAt12 : ShortAt ranks 12 := by decide +kernel
#print axioms shortAt12
end SevenColumn.Certificate739
