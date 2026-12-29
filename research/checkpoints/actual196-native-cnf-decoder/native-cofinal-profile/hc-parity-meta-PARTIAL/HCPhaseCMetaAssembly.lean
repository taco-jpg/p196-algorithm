import HCPhaseCReachDataBatch1
import HCPhaseCDenseDataBatch1
import HCPhaseCDenseDataBatch2
import HCPhaseCDenseDataBatch3
import HCPhaseCDenseDataBatch4
import HCPhaseCDenseDataBatch5
import HCParityPhaseMeta
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
def hcPhaseCReachBlocks : List (List HCPhaseCReachEntry) := hcPhaseCReachPart1 ++ hcPhaseCReachPart2
def hcPhaseCReachEntry (i : Fin HCPhaseCReachCount) := fastLookup 16 hcPhaseCReachBlocks i.val
def hcPhaseCDenseBlocks : List (List HCPhaseCDenseEntry) := hcPhaseCDensePart1 ++ hcPhaseCDensePart2 ++ hcPhaseCDensePart3 ++ hcPhaseCDensePart4 ++ hcPhaseCDensePart5 ++ hcPhaseCDensePart6 ++ hcPhaseCDensePart7 ++ hcPhaseCDensePart8 ++ hcPhaseCDensePart9 ++ hcPhaseCDensePart10 ++ hcPhaseCDensePart11 ++ hcPhaseCDensePart12 ++ hcPhaseCDensePart13 ++ hcPhaseCDensePart14 ++ hcPhaseCDensePart15 ++ hcPhaseCDensePart16 ++ hcPhaseCDensePart17
def hcPhaseCDenseEntry (i : Fin HCPhaseCDenseCount) := fastLookup 16 hcPhaseCDenseBlocks i.val

def hcPhaseCReachPoint (i : Fin HCPhaseCReachCount) := (hcPhaseCReachEntry i).1
def hcPhaseCReachParent (i : Fin HCPhaseCReachCount) := (hcPhaseCReachEntry i).2
def hcPhaseCDensePoint (i : Fin HCPhaseCDenseCount) := (hcPhaseCDenseEntry i).1
def hcPhaseCDenseAnchor (i : Fin HCPhaseCDenseCount) := (hcPhaseCDenseEntry i).2.1
def hcPhaseCDenseParent (i : Fin HCPhaseCDenseCount) := (hcPhaseCDenseEntry i).2.2
def HCPhaseCRawReachOK (i : Fin HCPhaseCReachCount) : Prop :=
  RawReachGate hcGraphCCert hcPhaseCNewArc hcPhaseCReachPoint hcPhaseCReachParent i
instance (i : Fin HCPhaseCReachCount) : Decidable (HCPhaseCRawReachOK i) := by unfold HCPhaseCRawReachOK; infer_instance
def HCPhaseCRawDenseOK (i : Fin HCPhaseCDenseCount) : Prop :=
  RawDenseGate hcGraphCCert hcPhaseCNewArc hcPhaseCReachPoint hcPhaseCDensePoint hcPhaseCDenseAnchor hcPhaseCDenseParent i
instance (i : Fin HCPhaseCDenseCount) : Decidable (HCPhaseCRawDenseOK i) := by unfold HCPhaseCRawDenseOK; infer_instance
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
