import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourTailBridge

namespace N76Construction.WidthFour

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem block10_tail4 : ∀ b c : Fin 19,
    execute 0 7 [10, b.val, c.val, 4] = none := by
  decide +kernel

private theorem block10_tail13 : ∀ b c : Fin 19,
    execute 0 7 [10, b.val, c.val, 13] = none := by
  decide +kernel

/-- Literal first coefficient 10; all three remaining coefficients in0..18. -/
theorem block10 : ∀ b c d : Fin 19,
    execute 0 7 [10, b.val, c.val, d.val] = none := by
  intro b c d
  by_cases h4 : d.val = 4
  · simpa only [h4] using block10_tail4 b c
  by_cases h13 : d.val = 13
  · simpa only [h13] using block10_tail13 b c
  exact execute_seven_none_of_tail 10 b.val c.val d.val h4 h13

#print axioms block10

end N76Construction.WidthFour
