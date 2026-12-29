import HCPhaseHReachDataBatch1
import HCPhaseHDenseDataBatch1
import HCPhaseHDenseDataBatch2
import HCPhaseHDenseDataBatch3
import HCPhaseHDenseDataBatch4
import HCParityPhaseMeta
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
def hcPhaseHReachBlocks : List (List HCPhaseHReachEntry) := hcPhaseHReachPart1 ++ hcPhaseHReachPart2
def hcPhaseHReachEntry (i : Fin HCPhaseHReachCount) := fastLookup 16 hcPhaseHReachBlocks i.val
def hcPhaseHDenseBlocks : List (List HCPhaseHDenseEntry) := hcPhaseHDensePart1 ++ hcPhaseHDensePart2 ++ hcPhaseHDensePart3 ++ hcPhaseHDensePart4 ++ hcPhaseHDensePart5 ++ hcPhaseHDensePart6 ++ hcPhaseHDensePart7 ++ hcPhaseHDensePart8 ++ hcPhaseHDensePart9 ++ hcPhaseHDensePart10 ++ hcPhaseHDensePart11 ++ hcPhaseHDensePart12 ++ hcPhaseHDensePart13 ++ hcPhaseHDensePart14 ++ hcPhaseHDensePart15
def hcPhaseHDenseEntry (i : Fin HCPhaseHDenseCount) := fastLookup 16 hcPhaseHDenseBlocks i.val

def hcPhaseHReachPoint (i : Fin HCPhaseHReachCount) := (hcPhaseHReachEntry i).1
def hcPhaseHReachParent (i : Fin HCPhaseHReachCount) := (hcPhaseHReachEntry i).2
def hcPhaseHDensePoint (i : Fin HCPhaseHDenseCount) := (hcPhaseHDenseEntry i).1
def hcPhaseHDenseAnchor (i : Fin HCPhaseHDenseCount) := (hcPhaseHDenseEntry i).2.1
def hcPhaseHDenseParent (i : Fin HCPhaseHDenseCount) := (hcPhaseHDenseEntry i).2.2
def HCPhaseHRawReachOK (i : Fin HCPhaseHReachCount) : Prop :=
  RawReachGate hcGraphHCert hcPhaseHNewArc hcPhaseHReachPoint hcPhaseHReachParent i
instance (i : Fin HCPhaseHReachCount) : Decidable (HCPhaseHRawReachOK i) := by unfold HCPhaseHRawReachOK; infer_instance
def HCPhaseHRawDenseOK (i : Fin HCPhaseHDenseCount) : Prop :=
  RawDenseGate hcGraphHCert hcPhaseHNewArc hcPhaseHReachPoint hcPhaseHDensePoint hcPhaseHDenseAnchor hcPhaseHDenseParent i
instance (i : Fin HCPhaseHDenseCount) : Decidable (HCPhaseHRawDenseOK i) := by unfold HCPhaseHRawDenseOK; infer_instance
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
