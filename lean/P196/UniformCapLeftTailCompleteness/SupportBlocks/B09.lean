import P196.UniformCapLeftTailCompleteness.SupportPredicates

/-! Exact scalar support checks for phases 171 through 189, both canonical
rotations. This finite certificate uses the same underlying phaseStep. -/
namespace UniformCapLeftTailCompleteness
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 24000000

theorem support_block09_checked : ∀ r : Fin 2, ∀ k : Fin 19,
    allCheck r.val (19 * 9 + k.val) = true := by decide +kernel

#print axioms support_block09_checked
end UniformCapLeftTailCompleteness
