import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourExecution

namespace N76Construction.WidthFour

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

/-- Literal first coefficient 0; all three remaining coefficients in0..18. -/
theorem block00 : ∀ b c d : Fin 19,
    execute 0 7 [0, b.val, c.val, d.val] = none := by
  decide +kernel

#print axioms block00

end N76Construction.WidthFour
