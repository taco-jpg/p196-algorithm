import Center2Data
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem c2_final_exact_chunk192 : ∀ (a : Fin 8) (q : Fin 11), let i : Fin 344 := ⟨a.val+192,by have := a.isLt; omega⟩; canonicalCenterFinish centerObs1 (c2Rows i) (slotCenter q.val)=c2Signature (c2Map i) (slotCenter q.val) := by decide +kernel
#print axioms c2_final_exact_chunk192
theorem c2_final_exact_chunk200 : ∀ (a : Fin 8) (q : Fin 11), let i : Fin 344 := ⟨a.val+200,by have := a.isLt; omega⟩; canonicalCenterFinish centerObs1 (c2Rows i) (slotCenter q.val)=c2Signature (c2Map i) (slotCenter q.val) := by decide +kernel
#print axioms c2_final_exact_chunk200
theorem c2_final_exact_chunk208 : ∀ (a : Fin 8) (q : Fin 11), let i : Fin 344 := ⟨a.val+208,by have := a.isLt; omega⟩; canonicalCenterFinish centerObs1 (c2Rows i) (slotCenter q.val)=c2Signature (c2Map i) (slotCenter q.val) := by decide +kernel
#print axioms c2_final_exact_chunk208
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
