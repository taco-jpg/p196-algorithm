import P196.SevenColumnCertificates.Prefix739.Rank739
import P196.SevenColumnCertificates.Prefix739.ShortWidths.ShortChecksBase
namespace SevenColumn.Certificate739
open Certificate ShortBoundary
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem shortAt13 : ShortAt ranks 13 := by decide +kernel
#print axioms shortAt13
end SevenColumn.Certificate739
