import Center2Data
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem c2_final_exact_chunk288 : ∀ (a : Fin 8) (q : Fin 11), let i : Fin 344 := ⟨a.val+288,by have := a.isLt; omega⟩; canonicalCenterFinish centerObs1 (c2Rows i) (slotCenter q.val)=c2Signature (c2Map i) (slotCenter q.val) := by decide +kernel
#print axioms c2_final_exact_chunk288
theorem c2_final_exact_chunk296 : ∀ (a : Fin 8) (q : Fin 11), let i : Fin 344 := ⟨a.val+296,by have := a.isLt; omega⟩; canonicalCenterFinish centerObs1 (c2Rows i) (slotCenter q.val)=c2Signature (c2Map i) (slotCenter q.val) := by decide +kernel
#print axioms c2_final_exact_chunk296
theorem c2_final_exact_chunk304 : ∀ (a : Fin 8) (q : Fin 11), let i : Fin 344 := ⟨a.val+304,by have := a.isLt; omega⟩; canonicalCenterFinish centerObs1 (c2Rows i) (slotCenter q.val)=c2Signature (c2Map i) (slotCenter q.val) := by decide +kernel
#print axioms c2_final_exact_chunk304
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
