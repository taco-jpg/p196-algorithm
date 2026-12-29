import Center2Data
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem c2_map_step_chunk80 : ∀ (a : Fin 20) (q : Fin 19), let i : Fin 344 := ⟨a.val+80,by have := a.isLt; omega⟩; c2Map (c2Raw.step i q.val)=c2Min.step (c2Map i) q.val := by decide +kernel
#print axioms c2_map_step_chunk80
theorem c2_map_step_chunk100 : ∀ (a : Fin 20) (q : Fin 19), let i : Fin 344 := ⟨a.val+100,by have := a.isLt; omega⟩; c2Map (c2Raw.step i q.val)=c2Min.step (c2Map i) q.val := by decide +kernel
#print axioms c2_map_step_chunk100
theorem c2_map_step_chunk120 : ∀ (a : Fin 20) (q : Fin 19), let i : Fin 344 := ⟨a.val+120,by have := a.isLt; omega⟩; c2Map (c2Raw.step i q.val)=c2Min.step (c2Map i) q.val := by decide +kernel
#print axioms c2_map_step_chunk120
theorem c2_map_step_chunk140 : ∀ (a : Fin 20) (q : Fin 19), let i : Fin 344 := ⟨a.val+140,by have := a.isLt; omega⟩; c2Map (c2Raw.step i q.val)=c2Min.step (c2Map i) q.val := by decide +kernel
#print axioms c2_map_step_chunk140
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
