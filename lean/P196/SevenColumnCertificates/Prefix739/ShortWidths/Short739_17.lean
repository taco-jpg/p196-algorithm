import P196.SevenColumnCertificates.Prefix739.Rank739
import P196.SevenColumnCertificates.Prefix739.ShortWidths.ShortChecksBase
namespace SevenColumn.Certificate739
open Certificate ShortBoundary
set_option maxRecDepth 100000
set_option maxHeartbeats 100000000
theorem shortAt17 : ShortAt ranks 17 := by decide +kernel
#print axioms shortAt17
end SevenColumn.Certificate739
