import HCCoverData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hc_cover_chunk211 : ∀ (a : Fin 8), let i : Fin 223 := ⟨a.val+211,by have := a.isLt; omega⟩; hcOldCoverCheck i=true := by decide +kernel
#print axioms hc_cover_chunk211
theorem hc_cover_chunk219 : ∀ (a : Fin 4), let i : Fin 223 := ⟨a.val+219,by have := a.isLt; omega⟩; hcOldCoverCheck i=true := by decide +kernel
#print axioms hc_cover_chunk219
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
