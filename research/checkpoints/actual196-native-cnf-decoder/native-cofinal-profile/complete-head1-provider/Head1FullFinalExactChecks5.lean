import Head1FullData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem full_final_exact_chunk192 : ∀ (a : Fin 12) (q : Fin 11), let i : Fin 245 := ⟨a.val+192,by have := a.isLt; omega⟩; canonicalHeadFinish (fullHeadRawRows i) (slotCenter q.val)=fullHeadSignature (fullHeadMap i) (slotCenter q.val) := by decide +kernel
#print axioms full_final_exact_chunk192
theorem full_final_exact_chunk204 : ∀ (a : Fin 12) (q : Fin 11), let i : Fin 245 := ⟨a.val+204,by have := a.isLt; omega⟩; canonicalHeadFinish (fullHeadRawRows i) (slotCenter q.val)=fullHeadSignature (fullHeadMap i) (slotCenter q.val) := by decide +kernel
#print axioms full_final_exact_chunk204
theorem full_final_exact_chunk216 : ∀ (a : Fin 12) (q : Fin 11), let i : Fin 245 := ⟨a.val+216,by have := a.isLt; omega⟩; canonicalHeadFinish (fullHeadRawRows i) (slotCenter q.val)=fullHeadSignature (fullHeadMap i) (slotCenter q.val) := by decide +kernel
#print axioms full_final_exact_chunk216
theorem full_final_exact_chunk228 : ∀ (a : Fin 12) (q : Fin 11), let i : Fin 245 := ⟨a.val+228,by have := a.isLt; omega⟩; canonicalHeadFinish (fullHeadRawRows i) (slotCenter q.val)=fullHeadSignature (fullHeadMap i) (slotCenter q.val) := by decide +kernel
#print axioms full_final_exact_chunk228
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
