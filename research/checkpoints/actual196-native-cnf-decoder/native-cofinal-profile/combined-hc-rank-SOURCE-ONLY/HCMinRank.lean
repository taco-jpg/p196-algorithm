import HCRankHValues
import HCRankCValues
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
def hcMinRank (x : FinalCell HCStates) : Nat := min (hcRankH (cellProject hcProjH x)) (hcRankC (cellProject hcProjC x))

theorem hc_min_leH (x : FinalCell HCStates) : hcMinRank x≤hcRankH (cellProject hcProjH x) := Nat.min_le_left _ _
theorem hc_min_leC (x : FinalCell HCStates) : hcMinRank x≤hcRankC (cellProject hcProjC x) := Nat.min_le_right _ _
#print axioms hc_min_leH
#print axioms hc_min_leC
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
