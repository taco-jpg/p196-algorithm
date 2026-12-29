import HCPhaseHReachData1
import HCPhaseHReachData2
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
def hcPhaseHReachBlocks : List (List HCPhaseHReachEntry) := hcPhaseHReachPart1 ++ hcPhaseHReachPart2
def hcPhaseHReachEntry (i : Fin HCPhaseHReachCount) := fastLookup 16 hcPhaseHReachBlocks i.val
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
