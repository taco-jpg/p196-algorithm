import Center2FiberData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2_fiber_chunk64 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 223 := ⟨a.val+64,by have := a.isLt; omega⟩; center2FiberCheck i q=true := by decide +kernel
#print axioms center2_fiber_chunk64
theorem center2_fiber_chunk72 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 223 := ⟨a.val+72,by have := a.isLt; omega⟩; center2FiberCheck i q=true := by decide +kernel
#print axioms center2_fiber_chunk72
theorem center2_fiber_chunk80 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 223 := ⟨a.val+80,by have := a.isLt; omega⟩; center2FiberCheck i q=true := by decide +kernel
#print axioms center2_fiber_chunk80
theorem center2_fiber_chunk88 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 223 := ⟨a.val+88,by have := a.isLt; omega⟩; center2FiberCheck i q=true := by decide +kernel
#print axioms center2_fiber_chunk88
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
