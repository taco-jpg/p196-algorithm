import HCPhaseCArcData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem hcPhaseC_arc_benchmark : ∀ (i : Fin 32), HCPhaseCNewArcOK ⟨i.val,by change i.val<952; have := i.isLt; omega⟩ := by decide +kernel
#print axioms hcPhaseC_arc_benchmark
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
