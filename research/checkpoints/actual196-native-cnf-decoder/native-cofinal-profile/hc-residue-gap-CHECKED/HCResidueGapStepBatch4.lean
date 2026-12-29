import HCResidueGapData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem gap_step_36 : ∀ (a : Fin 12),
    GapStepGate (gapNodes[a.val+36]!) := by decide +kernel
#print axioms gap_step_36
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
