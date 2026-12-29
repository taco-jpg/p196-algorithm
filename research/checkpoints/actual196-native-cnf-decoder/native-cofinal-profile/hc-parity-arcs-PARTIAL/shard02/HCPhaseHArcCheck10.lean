import HCPhaseHArcData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxRecDepth 40000
set_option maxHeartbeats 5000000
theorem hcPhaseH_arc_chunk608 : ∀ (a : Fin 64), HCPhaseHNewArcOK ⟨a.val+608,by change a.val+608<810; have := a.isLt; omega⟩ := by decide +kernel
#print axioms hcPhaseH_arc_chunk608
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
