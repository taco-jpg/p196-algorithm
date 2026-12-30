import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourExecution

namespace N76Construction.WidthFour

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem block01_b00 : ∀ c d : Fin 19,
    execute 0 7 [1, 0, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b01 : ∀ c d : Fin 19,
    execute 0 7 [1, 1, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b02 : ∀ c d : Fin 19,
    execute 0 7 [1, 2, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b03 : ∀ c d : Fin 19,
    execute 0 7 [1, 3, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b04 : ∀ c d : Fin 19,
    execute 0 7 [1, 4, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b05 : ∀ c d : Fin 19,
    execute 0 7 [1, 5, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b06 : ∀ c d : Fin 19,
    execute 0 7 [1, 6, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b07 : ∀ c d : Fin 19,
    execute 0 7 [1, 7, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b08 : ∀ c d : Fin 19,
    execute 0 7 [1, 8, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b09 : ∀ c d : Fin 19,
    execute 0 7 [1, 9, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b10 : ∀ c d : Fin 19,
    execute 0 7 [1, 10, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b11 : ∀ c d : Fin 19,
    execute 0 7 [1, 11, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b12 : ∀ c d : Fin 19,
    execute 0 7 [1, 12, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b13 : ∀ c d : Fin 19,
    execute 0 7 [1, 13, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b14 : ∀ c d : Fin 19,
    execute 0 7 [1, 14, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b15 : ∀ c d : Fin 19,
    execute 0 7 [1, 15, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b16 : ∀ c d : Fin 19,
    execute 0 7 [1, 16, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b17 : ∀ c d : Fin 19,
    execute 0 7 [1, 17, c.val, d.val] = none := by
  decide +kernel

private theorem block01_b18 : ∀ c d : Fin 19,
    execute 0 7 [1, 18, c.val, d.val] = none := by
  decide +kernel

/-- Literal first coefficient 1; all three remaining coefficients in0..18. -/
theorem block01 : ∀ b c d : Fin 19,
    execute 0 7 [1, b.val, c.val, d.val] = none := by
  intro b c d
  refine Fin.cases (block01_b00 c d) ?_ b
  intro b
  refine Fin.cases (block01_b01 c d) ?_ b
  intro b
  refine Fin.cases (block01_b02 c d) ?_ b
  intro b
  refine Fin.cases (block01_b03 c d) ?_ b
  intro b
  refine Fin.cases (block01_b04 c d) ?_ b
  intro b
  refine Fin.cases (block01_b05 c d) ?_ b
  intro b
  refine Fin.cases (block01_b06 c d) ?_ b
  intro b
  refine Fin.cases (block01_b07 c d) ?_ b
  intro b
  refine Fin.cases (block01_b08 c d) ?_ b
  intro b
  refine Fin.cases (block01_b09 c d) ?_ b
  intro b
  refine Fin.cases (block01_b10 c d) ?_ b
  intro b
  refine Fin.cases (block01_b11 c d) ?_ b
  intro b
  refine Fin.cases (block01_b12 c d) ?_ b
  intro b
  refine Fin.cases (block01_b13 c d) ?_ b
  intro b
  refine Fin.cases (block01_b14 c d) ?_ b
  intro b
  refine Fin.cases (block01_b15 c d) ?_ b
  intro b
  refine Fin.cases (block01_b16 c d) ?_ b
  intro b
  refine Fin.cases (block01_b17 c d) ?_ b
  intro b
  refine Fin.cases (block01_b18 c d) ?_ b
  intro b
  exact Fin.elim0 b

#print axioms block01

end N76Construction.WidthFour
