import HCPhaseHDenseData1
import HCPhaseHDenseData2
import HCPhaseHDenseData3
import HCPhaseHDenseData4
import HCPhaseHDenseData5
import HCPhaseHDenseData6
import HCPhaseHDenseData7
import HCPhaseHDenseData8
import HCPhaseHDenseData9
import HCPhaseHDenseData10
import HCPhaseHDenseData11
import HCPhaseHDenseData12
import HCPhaseHDenseData13
import HCPhaseHDenseData14
import HCPhaseHDenseData15
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
def hcPhaseHDenseBlocks : List (List HCPhaseHDenseEntry) := hcPhaseHDensePart1 ++ hcPhaseHDensePart2 ++ hcPhaseHDensePart3 ++ hcPhaseHDensePart4 ++ hcPhaseHDensePart5 ++ hcPhaseHDensePart6 ++ hcPhaseHDensePart7 ++ hcPhaseHDensePart8 ++ hcPhaseHDensePart9 ++ hcPhaseHDensePart10 ++ hcPhaseHDensePart11 ++ hcPhaseHDensePart12 ++ hcPhaseHDensePart13 ++ hcPhaseHDensePart14 ++ hcPhaseHDensePart15
def hcPhaseHDenseEntry (i : Fin HCPhaseHDenseCount) := fastLookup 16 hcPhaseHDenseBlocks i.val
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
