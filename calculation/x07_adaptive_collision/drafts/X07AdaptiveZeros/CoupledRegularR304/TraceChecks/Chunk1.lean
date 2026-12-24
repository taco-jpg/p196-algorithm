import P196.X07AdaptiveZeros.CoupledRegularR304.Data

/-! Kernel-checked exact numerical transitions 20 through 39.
The actual carry and ordinary-orbit interpretation is supplied separately. -/
namespace X07AdaptiveZeros.CoupledRegularR304
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem trace_chunk_1 : ∀ i : Fin 20,
    TraceStep (row (20+i.val)) (row (20+i.val+1)) := by
  decide +kernel

#print axioms trace_chunk_1
end X07AdaptiveZeros.CoupledRegularR304
