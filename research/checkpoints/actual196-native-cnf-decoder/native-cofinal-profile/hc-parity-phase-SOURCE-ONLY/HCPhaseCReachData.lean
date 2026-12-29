import HCPhaseCReachData1
import HCPhaseCReachData2
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
def hcPhaseCReachBlocks : List (List HCPhaseCReachEntry) := hcPhaseCReachPart1 ++ hcPhaseCReachPart2
def hcPhaseCReachEntry (i : Fin HCPhaseCReachCount) := fastLookup 16 hcPhaseCReachBlocks i.val
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
