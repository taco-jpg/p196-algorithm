import Center1Data
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem c1_final_exact_chunk0 : ∀ (a : Fin 8) (q : Fin 11), let i : Fin 25 := ⟨a.val+0,by have := a.isLt; omega⟩; canonicalCenterFinish centerObs0 (c1Rows i) (slotCenter q.val)=c1Signature (c1Map i) (slotCenter q.val) := by decide +kernel
#print axioms c1_final_exact_chunk0
theorem c1_final_exact_chunk8 : ∀ (a : Fin 8) (q : Fin 11), let i : Fin 25 := ⟨a.val+8,by have := a.isLt; omega⟩; canonicalCenterFinish centerObs0 (c1Rows i) (slotCenter q.val)=c1Signature (c1Map i) (slotCenter q.val) := by decide +kernel
#print axioms c1_final_exact_chunk8
theorem c1_final_exact_chunk16 : ∀ (a : Fin 8) (q : Fin 11), let i : Fin 25 := ⟨a.val+16,by have := a.isLt; omega⟩; canonicalCenterFinish centerObs0 (c1Rows i) (slotCenter q.val)=c1Signature (c1Map i) (slotCenter q.val) := by decide +kernel
#print axioms c1_final_exact_chunk16
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
