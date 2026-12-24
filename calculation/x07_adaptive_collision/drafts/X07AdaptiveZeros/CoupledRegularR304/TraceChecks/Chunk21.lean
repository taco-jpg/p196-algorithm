import P196.X07AdaptiveZeros.CoupledRegularR304.Data

/-! Kernel-checked exact numerical transitions 420 through 439.
The actual carry and ordinary-orbit interpretation is supplied separately. -/
namespace X07AdaptiveZeros.CoupledRegularR304
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem trace_chunk_21 : ∀ i : Fin 20,
    TraceStep (row (420+i.val)) (row (420+i.val+1)) := by
  decide +kernel

#print axioms trace_chunk_21
end X07AdaptiveZeros.CoupledRegularR304
