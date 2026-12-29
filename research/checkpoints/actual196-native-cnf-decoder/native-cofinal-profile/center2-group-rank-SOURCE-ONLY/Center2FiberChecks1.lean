import Center2FiberData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2_fiber_chunk0 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 223 := ⟨a.val+0,by have := a.isLt; omega⟩; center2FiberCheck i q=true := by decide +kernel
#print axioms center2_fiber_chunk0
theorem center2_fiber_chunk8 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 223 := ⟨a.val+8,by have := a.isLt; omega⟩; center2FiberCheck i q=true := by decide +kernel
#print axioms center2_fiber_chunk8
theorem center2_fiber_chunk16 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 223 := ⟨a.val+16,by have := a.isLt; omega⟩; center2FiberCheck i q=true := by decide +kernel
#print axioms center2_fiber_chunk16
theorem center2_fiber_chunk24 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 223 := ⟨a.val+24,by have := a.isLt; omega⟩; center2FiberCheck i q=true := by decide +kernel
#print axioms center2_fiber_chunk24
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
