import Center2Data
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem c2_map_step_chunk160 : ∀ (a : Fin 20) (q : Fin 19), let i : Fin 344 := ⟨a.val+160,by have := a.isLt; omega⟩; c2Map (c2Raw.step i q.val)=c2Min.step (c2Map i) q.val := by decide +kernel
#print axioms c2_map_step_chunk160
theorem c2_map_step_chunk180 : ∀ (a : Fin 20) (q : Fin 19), let i : Fin 344 := ⟨a.val+180,by have := a.isLt; omega⟩; c2Map (c2Raw.step i q.val)=c2Min.step (c2Map i) q.val := by decide +kernel
#print axioms c2_map_step_chunk180
theorem c2_map_step_chunk200 : ∀ (a : Fin 20) (q : Fin 19), let i : Fin 344 := ⟨a.val+200,by have := a.isLt; omega⟩; c2Map (c2Raw.step i q.val)=c2Min.step (c2Map i) q.val := by decide +kernel
#print axioms c2_map_step_chunk200
theorem c2_map_step_chunk220 : ∀ (a : Fin 20) (q : Fin 19), let i : Fin 344 := ⟨a.val+220,by have := a.isLt; omega⟩; c2Map (c2Raw.step i q.val)=c2Min.step (c2Map i) q.val := by decide +kernel
#print axioms c2_map_step_chunk220
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
