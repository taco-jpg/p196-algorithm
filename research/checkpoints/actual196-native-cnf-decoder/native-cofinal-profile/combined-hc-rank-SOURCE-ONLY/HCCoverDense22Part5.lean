import HCCoverData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hc_cover_dense22_head21 : hcHeadCoverCheck 22 21=true := by decide +kernel
#print axioms hc_cover_dense22_head21
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
