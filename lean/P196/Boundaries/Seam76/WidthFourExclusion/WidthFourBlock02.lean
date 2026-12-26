import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourExecution

namespace N76Construction.WidthFour

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem block02_b00 : ∀ c d : Fin 19,
    execute 0 7 [2, 0, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b01 : ∀ c d : Fin 19,
    execute 0 7 [2, 1, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b02 : ∀ c d : Fin 19,
    execute 0 7 [2, 2, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b03 : ∀ c d : Fin 19,
    execute 0 7 [2, 3, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b04 : ∀ c d : Fin 19,
    execute 0 7 [2, 4, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b05 : ∀ c d : Fin 19,
    execute 0 7 [2, 5, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b06 : ∀ c d : Fin 19,
    execute 0 7 [2, 6, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b07 : ∀ c d : Fin 19,
    execute 0 7 [2, 7, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b08 : ∀ c d : Fin 19,
    execute 0 7 [2, 8, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b09 : ∀ c d : Fin 19,
    execute 0 7 [2, 9, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b10 : ∀ c d : Fin 19,
    execute 0 7 [2, 10, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b11 : ∀ c d : Fin 19,
    execute 0 7 [2, 11, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b12 : ∀ c d : Fin 19,
    execute 0 7 [2, 12, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b13 : ∀ c d : Fin 19,
    execute 0 7 [2, 13, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b14 : ∀ c d : Fin 19,
    execute 0 7 [2, 14, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b15 : ∀ c d : Fin 19,
    execute 0 7 [2, 15, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b16 : ∀ c d : Fin 19,
    execute 0 7 [2, 16, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b17 : ∀ c d : Fin 19,
    execute 0 7 [2, 17, c.val, d.val] = none := by
  decide +kernel

private theorem block02_b18 : ∀ c d : Fin 19,
    execute 0 7 [2, 18, c.val, d.val] = none := by
  decide +kernel

/-- Literal first coefficient 2; all three remaining coefficients in0..18. -/
theorem block02 : ∀ b c d : Fin 19,
    execute 0 7 [2, b.val, c.val, d.val] = none := by
  intro b c d
  refine Fin.cases (block02_b00 c d) ?_ b
  intro b
  refine Fin.cases (block02_b01 c d) ?_ b
  intro b
  refine Fin.cases (block02_b02 c d) ?_ b
  intro b
  refine Fin.cases (block02_b03 c d) ?_ b
  intro b
  refine Fin.cases (block02_b04 c d) ?_ b
  intro b
  refine Fin.cases (block02_b05 c d) ?_ b
  intro b
  refine Fin.cases (block02_b06 c d) ?_ b
  intro b
  refine Fin.cases (block02_b07 c d) ?_ b
  intro b
  refine Fin.cases (block02_b08 c d) ?_ b
  intro b
  refine Fin.cases (block02_b09 c d) ?_ b
  intro b
  refine Fin.cases (block02_b10 c d) ?_ b
  intro b
  refine Fin.cases (block02_b11 c d) ?_ b
  intro b
  refine Fin.cases (block02_b12 c d) ?_ b
  intro b
  refine Fin.cases (block02_b13 c d) ?_ b
  intro b
  refine Fin.cases (block02_b14 c d) ?_ b
  intro b
  refine Fin.cases (block02_b15 c d) ?_ b
  intro b
  refine Fin.cases (block02_b16 c d) ?_ b
  intro b
  refine Fin.cases (block02_b17 c d) ?_ b
  intro b
  refine Fin.cases (block02_b18 c d) ?_ b
  intro b
  exact Fin.elim0 b

#print axioms block02

end N76Construction.WidthFour
