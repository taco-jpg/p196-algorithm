import P196.X07AdaptiveZeros.CoupledRegularR304.Data

/-! Kernel-checked exact numerical transitions 480 through 489.
The actual carry and ordinary-orbit interpretation is supplied separately. -/
namespace X07AdaptiveZeros.CoupledRegularR304
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem trace_chunk_24 : ∀ i : Fin 10,
    TraceStep (row (480+i.val)) (row (480+i.val+1)) := by
  decide +kernel

#print axioms trace_chunk_24
end X07AdaptiveZeros.CoupledRegularR304
