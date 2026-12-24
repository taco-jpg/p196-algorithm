import P196.N228SpatialEightB.PrefixCertificates.CompressedCheck
import P196.N228SpatialEightB.PrefixCertificates.Cut1Rows
import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth7.Data.Phase084
import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth7.Data.Phase085
namespace N228SpatialEightB.PrefixCertificates.Cut1Depth7.Phase084
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
def block000 : List (List Nat) := [[7,9,0,18,9,9],[7,9,0,18,9,10],[7,9,0,18,9,13],[7,9,0,18,9,18],[7,9,11,2,0,9],[7,9,11,2,0,18],[7,9,11,2,2,7],[7,9,11,2,2,9],[7,9,11,2,2,16],[7,9,11,2,2,18],[7,9,11,6,6,4],[7,9,11,6,6,5],[7,9,11,6,6,6],[7,9,11,6,6,7],[7,9,11,6,6,8],[7,9,11,6,6,9]]
theorem target_cover : priorCoverB label085 priorIndex085=true := by decide
theorem block000_optimized : optimizedRowB Cut1Rows.row084 6 85 (withPrior label084 block000) label085 priorIndex085=true := by decide
theorem block000_checked : rowCheckB Cut1Rows.row084 6 85 (withPrior label084 block000) label085=true :=
  optimizedRowB_sound Cut1Rows.row084 6 85 (withPrior label084 block000) label085 priorIndex085 target_cover block000_optimized
#print axioms block000_checked
end N228SpatialEightB.PrefixCertificates.Cut1Depth7.Phase084
