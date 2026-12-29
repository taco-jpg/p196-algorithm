import ProfileFiberData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedTransducer Agent107.FoldedDFA.Encoding
open NativeVendor NativeEncodingCompleteness Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem profile_fiber_cert_chunk160 : ∀ (a : Fin 10) (q : Fin 19), let i : Fin 223 := ⟨a.val+160,by have := a.isLt; omega⟩; profileFiberCheck i q := by decide +kernel
#print axioms profile_fiber_cert_chunk160
theorem profile_fiber_cert_chunk170 : ∀ (a : Fin 10) (q : Fin 19), let i : Fin 223 := ⟨a.val+170,by have := a.isLt; omega⟩; profileFiberCheck i q := by decide +kernel
#print axioms profile_fiber_cert_chunk170
theorem profile_fiber_cert_chunk180 : ∀ (a : Fin 10) (q : Fin 19), let i : Fin 223 := ⟨a.val+180,by have := a.isLt; omega⟩; profileFiberCheck i q := by decide +kernel
#print axioms profile_fiber_cert_chunk180
theorem profile_fiber_cert_chunk190 : ∀ (a : Fin 10) (q : Fin 19), let i : Fin 223 := ⟨a.val+190,by have := a.isLt; omega⟩; profileFiberCheck i q := by decide +kernel
#print axioms profile_fiber_cert_chunk190
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
