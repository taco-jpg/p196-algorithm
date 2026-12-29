import Head1FullData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem full_raw_exact_chunk128 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 245 := ⟨a.val+128,by have := a.isLt; omega⟩; fullHeadRawRows (fullHeadRaw.step i q.val)=canonicalHeadMove (fullHeadRawRows i) q.val := by decide +kernel
#print axioms full_raw_exact_chunk128
theorem full_raw_exact_chunk136 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 245 := ⟨a.val+136,by have := a.isLt; omega⟩; fullHeadRawRows (fullHeadRaw.step i q.val)=canonicalHeadMove (fullHeadRawRows i) q.val := by decide +kernel
#print axioms full_raw_exact_chunk136
theorem full_raw_exact_chunk144 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 245 := ⟨a.val+144,by have := a.isLt; omega⟩; fullHeadRawRows (fullHeadRaw.step i q.val)=canonicalHeadMove (fullHeadRawRows i) q.val := by decide +kernel
#print axioms full_raw_exact_chunk144
theorem full_raw_exact_chunk152 : ∀ (a : Fin 8) (q : Fin 19), let i : Fin 245 := ⟨a.val+152,by have := a.isLt; omega⟩; fullHeadRawRows (fullHeadRaw.step i q.val)=canonicalHeadMove (fullHeadRawRows i) q.val := by decide +kernel
#print axioms full_raw_exact_chunk152
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
