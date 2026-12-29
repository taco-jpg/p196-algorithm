import Center2FiberData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem center2_fiber_chunk96 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 223 := ⟨a.val+96,by have := a.isLt; omega⟩; center2FiberCheck i q=true := by decide +kernel
#print axioms center2_fiber_chunk96
theorem center2_fiber_chunk104 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 223 := ⟨a.val+104,by have := a.isLt; omega⟩; center2FiberCheck i q=true := by decide +kernel
#print axioms center2_fiber_chunk104
theorem center2_fiber_chunk112 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 223 := ⟨a.val+112,by have := a.isLt; omega⟩; center2FiberCheck i q=true := by decide +kernel
#print axioms center2_fiber_chunk112
theorem center2_fiber_chunk120 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 223 := ⟨a.val+120,by have := a.isLt; omega⟩; center2FiberCheck i q=true := by decide +kernel
#print axioms center2_fiber_chunk120
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
