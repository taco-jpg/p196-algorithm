import Head1FullData
namespace Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
open Agent107.FoldedDFA Agent107.FoldedDFA.Encoding Agent107.FoldedTransducer
open NativeVendor Fusion196.Forward FinitePrefixCertificate ProductTest TerminalGraph
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
theorem full_map_step_chunk200 : ∀ (a : Fin 20) (q : Fin 19), let i : Fin 245 := ⟨a.val+200,by have := a.isLt; omega⟩; fullHeadMap (fullHeadRaw.step i q.val)=fullHead29.step (fullHeadMap i) q.val := by decide +kernel
#print axioms full_map_step_chunk200
theorem full_map_step_chunk220 : ∀ (a : Fin 20) (q : Fin 19), let i : Fin 245 := ⟨a.val+220,by have := a.isLt; omega⟩; fullHeadMap (fullHeadRaw.step i q.val)=fullHead29.step (fullHeadMap i) q.val := by decide +kernel
#print axioms full_map_step_chunk220
theorem full_map_step_chunk240 : ∀ (a : Fin 5) (q : Fin 19), let i : Fin 245 := ⟨a.val+240,by have := a.isLt; omega⟩; fullHeadMap (fullHeadRaw.step i q.val)=fullHead29.step (fullHeadMap i) q.val := by decide +kernel
#print axioms full_map_step_chunk240
end Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data
