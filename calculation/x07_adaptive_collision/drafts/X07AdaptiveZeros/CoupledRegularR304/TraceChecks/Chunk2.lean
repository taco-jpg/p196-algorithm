import P196.X07AdaptiveZeros.CoupledRegularR304.Data

/-! Kernel-checked exact numerical transitions 40 through 59.
The actual carry and ordinary-orbit interpretation is supplied separately. -/
namespace X07AdaptiveZeros.CoupledRegularR304
set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 8000000

theorem trace_chunk_2 : ∀ i : Fin 20,
    TraceStep (row (40+i.val)) (row (40+i.val+1)) := by
  decide +kernel

#print axioms trace_chunk_2
end X07AdaptiveZeros.CoupledRegularR304
