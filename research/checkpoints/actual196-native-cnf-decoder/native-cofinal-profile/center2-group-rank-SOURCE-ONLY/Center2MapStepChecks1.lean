import Center2Data
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem c2_map_step_chunk0 : ∀ (a : Fin 20) (q : Fin 19), let i : Fin 344 := ⟨a.val+0,by have := a.isLt; omega⟩; c2Map (c2Raw.step i q.val)=c2Min.step (c2Map i) q.val := by decide +kernel
#print axioms c2_map_step_chunk0
theorem c2_map_step_chunk20 : ∀ (a : Fin 20) (q : Fin 19), let i : Fin 344 := ⟨a.val+20,by have := a.isLt; omega⟩; c2Map (c2Raw.step i q.val)=c2Min.step (c2Map i) q.val := by decide +kernel
#print axioms c2_map_step_chunk20
theorem c2_map_step_chunk40 : ∀ (a : Fin 20) (q : Fin 19), let i : Fin 344 := ⟨a.val+40,by have := a.isLt; omega⟩; c2Map (c2Raw.step i q.val)=c2Min.step (c2Map i) q.val := by decide +kernel
#print axioms c2_map_step_chunk40
theorem c2_map_step_chunk60 : ∀ (a : Fin 20) (q : Fin 19), let i : Fin 344 := ⟨a.val+60,by have := a.isLt; omega⟩; c2Map (c2Raw.step i q.val)=c2Min.step (c2Map i) q.val := by decide +kernel
#print axioms c2_map_step_chunk60
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
