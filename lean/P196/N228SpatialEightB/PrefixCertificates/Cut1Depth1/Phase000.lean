import P196.N228SpatialEightB.PrefixCertificates.Cut1Depth1.Data
namespace N228SpatialEightB.PrefixCertificates.Cut1Depth1
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
theorem phase000_checked : rowCheckB Cut1Rows.row000 0 plateau label000 label001=true := by decide
#print axioms phase000_checked
end N228SpatialEightB.PrefixCertificates.Cut1Depth1
