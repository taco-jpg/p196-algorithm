import HCCoverData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem hc_cover_chunk0 : ∀ (a : Fin 6), let i : Fin 223 := ⟨a.val+0,by have := a.isLt; omega⟩; hcOldCoverCheck i=true := by decide +kernel
#print axioms hc_cover_chunk0
theorem hc_cover_chunk7 : ∀ (a : Fin 5), let i : Fin 223 := ⟨a.val+7,by have := a.isLt; omega⟩; hcOldCoverCheck i=true := by decide +kernel
#print axioms hc_cover_chunk7
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
