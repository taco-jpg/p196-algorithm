import Head1FullData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem full_final_exact_chunk0 : ∀ (a : Fin 12) (q : Fin 11), let i : Fin 245 := ⟨a.val+0,by have := a.isLt; omega⟩; canonicalHeadFinish (fullHeadRawRows i) (slotCenter q.val)=fullHeadSignature (fullHeadMap i) (slotCenter q.val) := by decide +kernel
#print axioms full_final_exact_chunk0
theorem full_final_exact_chunk12 : ∀ (a : Fin 12) (q : Fin 11), let i : Fin 245 := ⟨a.val+12,by have := a.isLt; omega⟩; canonicalHeadFinish (fullHeadRawRows i) (slotCenter q.val)=fullHeadSignature (fullHeadMap i) (slotCenter q.val) := by decide +kernel
#print axioms full_final_exact_chunk12
theorem full_final_exact_chunk24 : ∀ (a : Fin 12) (q : Fin 11), let i : Fin 245 := ⟨a.val+24,by have := a.isLt; omega⟩; canonicalHeadFinish (fullHeadRawRows i) (slotCenter q.val)=fullHeadSignature (fullHeadMap i) (slotCenter q.val) := by decide +kernel
#print axioms full_final_exact_chunk24
theorem full_final_exact_chunk36 : ∀ (a : Fin 12) (q : Fin 11), let i : Fin 245 := ⟨a.val+36,by have := a.isLt; omega⟩; canonicalHeadFinish (fullHeadRawRows i) (slotCenter q.val)=fullHeadSignature (fullHeadMap i) (slotCenter q.val) := by decide +kernel
#print axioms full_final_exact_chunk36
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
