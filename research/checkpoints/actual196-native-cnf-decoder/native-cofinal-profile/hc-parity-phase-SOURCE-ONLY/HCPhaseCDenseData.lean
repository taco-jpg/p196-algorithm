import HCPhaseCDenseData1
import HCPhaseCDenseData2
import HCPhaseCDenseData3
import HCPhaseCDenseData4
import HCPhaseCDenseData5
import HCPhaseCDenseData6
import HCPhaseCDenseData7
import HCPhaseCDenseData8
import HCPhaseCDenseData9
import HCPhaseCDenseData10
import HCPhaseCDenseData11
import HCPhaseCDenseData12
import HCPhaseCDenseData13
import HCPhaseCDenseData14
import HCPhaseCDenseData15
import HCPhaseCDenseData16
import HCPhaseCDenseData17
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
def hcPhaseCDenseBlocks : List (List HCPhaseCDenseEntry) := hcPhaseCDensePart1 ++ hcPhaseCDensePart2 ++ hcPhaseCDensePart3 ++ hcPhaseCDensePart4 ++ hcPhaseCDensePart5 ++ hcPhaseCDensePart6 ++ hcPhaseCDensePart7 ++ hcPhaseCDensePart8 ++ hcPhaseCDensePart9 ++ hcPhaseCDensePart10 ++ hcPhaseCDensePart11 ++ hcPhaseCDensePart12 ++ hcPhaseCDensePart13 ++ hcPhaseCDensePart14 ++ hcPhaseCDensePart15 ++ hcPhaseCDensePart16 ++ hcPhaseCDensePart17
def hcPhaseCDenseEntry (i : Fin HCPhaseCDenseCount) := fastLookup 16 hcPhaseCDenseBlocks i.val
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
