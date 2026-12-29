import ProfileFiberData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem profile_fiber_cert_chunk200 : ∀ (a : Fin 10) (q : Fin 19), let i : Fin 223 := ⟨a.val+200,by have := a.isLt; omega⟩; profileFiberCheck i q := by decide +kernel
#print axioms profile_fiber_cert_chunk200
theorem profile_fiber_cert_chunk210 : ∀ (a : Fin 10) (q : Fin 19), let i : Fin 223 := ⟨a.val+210,by have := a.isLt; omega⟩; profileFiberCheck i q := by decide +kernel
#print axioms profile_fiber_cert_chunk210
theorem profile_fiber_cert_chunk220 : ∀ (a : Fin 3) (q : Fin 19), let i : Fin 223 := ⟨a.val+220,by have := a.isLt; omega⟩; profileFiberCheck i q := by decide +kernel
#print axioms profile_fiber_cert_chunk220
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
