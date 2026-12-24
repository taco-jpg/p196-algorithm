import P196.Boundaries.Seam76.WidthFourExclusion.WidthFourExecution

namespace N76Construction.WidthFour

set_option Elab.async false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

private theorem block03_b00 : ∀ c d : Fin 19,
    execute 0 7 [3, 0, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b01 : ∀ c d : Fin 19,
    execute 0 7 [3, 1, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b02 : ∀ c d : Fin 19,
    execute 0 7 [3, 2, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b03 : ∀ c d : Fin 19,
    execute 0 7 [3, 3, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b04 : ∀ c d : Fin 19,
    execute 0 7 [3, 4, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b05 : ∀ c d : Fin 19,
    execute 0 7 [3, 5, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b06 : ∀ c d : Fin 19,
    execute 0 7 [3, 6, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b07 : ∀ c d : Fin 19,
    execute 0 7 [3, 7, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b08 : ∀ c d : Fin 19,
    execute 0 7 [3, 8, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b09 : ∀ c d : Fin 19,
    execute 0 7 [3, 9, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b10 : ∀ c d : Fin 19,
    execute 0 7 [3, 10, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b11 : ∀ c d : Fin 19,
    execute 0 7 [3, 11, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b12 : ∀ c d : Fin 19,
    execute 0 7 [3, 12, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b13 : ∀ c d : Fin 19,
    execute 0 7 [3, 13, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b14 : ∀ c d : Fin 19,
    execute 0 7 [3, 14, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b15 : ∀ c d : Fin 19,
    execute 0 7 [3, 15, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b16 : ∀ c d : Fin 19,
    execute 0 7 [3, 16, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b17 : ∀ c d : Fin 19,
    execute 0 7 [3, 17, c.val, d.val] = none := by
  decide +kernel

private theorem block03_b18 : ∀ c d : Fin 19,
    execute 0 7 [3, 18, c.val, d.val] = none := by
  decide +kernel

/-- Literal first coefficient 3; all three remaining coefficients in0..18. -/
theorem block03 : ∀ b c d : Fin 19,
    execute 0 7 [3, b.val, c.val, d.val] = none := by
  intro b c d
  refine Fin.cases (block03_b00 c d) ?_ b
  intro b
  refine Fin.cases (block03_b01 c d) ?_ b
  intro b
  refine Fin.cases (block03_b02 c d) ?_ b
  intro b
  refine Fin.cases (block03_b03 c d) ?_ b
  intro b
  refine Fin.cases (block03_b04 c d) ?_ b
  intro b
  refine Fin.cases (block03_b05 c d) ?_ b
  intro b
  refine Fin.cases (block03_b06 c d) ?_ b
  intro b
  refine Fin.cases (block03_b07 c d) ?_ b
  intro b
  refine Fin.cases (block03_b08 c d) ?_ b
  intro b
  refine Fin.cases (block03_b09 c d) ?_ b
  intro b
  refine Fin.cases (block03_b10 c d) ?_ b
  intro b
  refine Fin.cases (block03_b11 c d) ?_ b
  intro b
  refine Fin.cases (block03_b12 c d) ?_ b
  intro b
  refine Fin.cases (block03_b13 c d) ?_ b
  intro b
  refine Fin.cases (block03_b14 c d) ?_ b
  intro b
  refine Fin.cases (block03_b15 c d) ?_ b
  intro b
  refine Fin.cases (block03_b16 c d) ?_ b
  intro b
  refine Fin.cases (block03_b17 c d) ?_ b
  intro b
  refine Fin.cases (block03_b18 c d) ?_ b
  intro b
  exact Fin.elim0 b

#print axioms block03

end N76Construction.WidthFour
