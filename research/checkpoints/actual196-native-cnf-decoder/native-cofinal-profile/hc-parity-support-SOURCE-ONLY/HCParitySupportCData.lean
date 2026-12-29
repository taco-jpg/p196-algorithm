import HCParitySupportCData1
import HCParitySupportCData2
import HCParitySupportCData3
import HCParitySupportCData4
import HCParitySupportCData5
import HCParitySupportCData6
import HCParitySupportCData7
import HCParitySupportCData8
import HCParitySupportCData9
import HCParitySupportCData10
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
def hcParitySupportCBlocks : List (List HCParitySupportCEntry) := hcParitySupportCPart1 ++ hcParitySupportCPart2 ++ hcParitySupportCPart3 ++ hcParitySupportCPart4 ++ hcParitySupportCPart5 ++ hcParitySupportCPart6 ++ hcParitySupportCPart7 ++ hcParitySupportCPart8 ++ hcParitySupportCPart9 ++ hcParitySupportCPart10
def hcParitySupportCData (i : Fin HCGraphCCount) (r : Fin 2) := fastLookup 16 hcParitySupportCBlocks (2*i.val+r.val)
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
