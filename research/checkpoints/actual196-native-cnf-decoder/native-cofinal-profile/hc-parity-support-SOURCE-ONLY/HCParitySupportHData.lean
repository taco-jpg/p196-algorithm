import HCParitySupportHData1
import HCParitySupportHData2
import HCParitySupportHData3
import HCParitySupportHData4
import HCParitySupportHData5
import HCParitySupportHData6
import HCParitySupportHData7
import HCParitySupportHData8
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
def hcParitySupportHBlocks : List (List HCParitySupportHEntry) := hcParitySupportHPart1 ++ hcParitySupportHPart2 ++ hcParitySupportHPart3 ++ hcParitySupportHPart4 ++ hcParitySupportHPart5 ++ hcParitySupportHPart6 ++ hcParitySupportHPart7 ++ hcParitySupportHPart8
def hcParitySupportHData (i : Fin HCGraphHCount) (r : Fin 2) := fastLookup 16 hcParitySupportHBlocks (2*i.val+r.val)
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
