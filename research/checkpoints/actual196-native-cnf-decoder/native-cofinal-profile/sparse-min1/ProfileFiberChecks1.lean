import ProfileFiberData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem profile_fiber_cert_chunk0 : ∀ (a : Fin 10) (q : Fin 19), let i : Fin 223 := ⟨a.val+0,by have := a.isLt; omega⟩; profileFiberCheck i q := by decide +kernel
#print axioms profile_fiber_cert_chunk0
theorem profile_fiber_cert_chunk10 : ∀ (a : Fin 10) (q : Fin 19), let i : Fin 223 := ⟨a.val+10,by have := a.isLt; omega⟩; profileFiberCheck i q := by decide +kernel
#print axioms profile_fiber_cert_chunk10
theorem profile_fiber_cert_chunk20 : ∀ (a : Fin 10) (q : Fin 19), let i : Fin 223 := ⟨a.val+20,by have := a.isLt; omega⟩; profileFiberCheck i q := by decide +kernel
#print axioms profile_fiber_cert_chunk20
theorem profile_fiber_cert_chunk30 : ∀ (a : Fin 10) (q : Fin 19), let i : Fin 223 := ⟨a.val+30,by have := a.isLt; omega⟩; profileFiberCheck i q := by decide +kernel
#print axioms profile_fiber_cert_chunk30
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
