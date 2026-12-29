import HCCoverData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hc_cover_dense6_head16 : hcHeadCoverCheck 6 16=true := by decide +kernel
#print axioms hc_cover_dense6_head16
theorem hc_cover_dense6_head17 : hcHeadCoverCheck 6 17=true := by decide +kernel
#print axioms hc_cover_dense6_head17
theorem hc_cover_dense6_head18 : hcHeadCoverCheck 6 18=true := by decide +kernel
#print axioms hc_cover_dense6_head18
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
