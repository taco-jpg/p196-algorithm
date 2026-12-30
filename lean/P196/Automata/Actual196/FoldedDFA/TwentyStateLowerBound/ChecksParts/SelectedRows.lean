import P196.Automata.Actual196.FoldedDFA.TwentyStateLowerBound.Data

/-! A checked direct selector for the unchanged lexicographically stored
unordered prefix-pair rows. This avoids existential search during kernel reduction. -/
namespace Agent104.DFASafety.TwentyStateLowerBound
set_option Elab.async false
set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

def selectedRowNumber (i j : Fin 20) : Nat :=
  let a := min i.val j.val
  let b := max i.val j.val
  if a = b then 0 else a * (39 - a) / 2 + (b - a - 1)

theorem selectedRowNumber_bound :
    ∀ i j : Fin 20, selectedRowNumber i j < 190 := by
  decide +kernel

def selectedRow (i j : Fin 20) : Fin 190 :=
  ⟨selectedRowNumber i j, selectedRowNumber_bound i j⟩

theorem selected_pair_coverage_checked :
    ∀ i j : Fin 20, i ≠ j →
      ((certificate.row (selectedRow i j)).positiveIndex = i ∧
        (certificate.row (selectedRow i j)).negativeIndex = j) ∨
      ((certificate.row (selectedRow i j)).positiveIndex = j ∧
        (certificate.row (selectedRow i j)).negativeIndex = i) := by
  decide +kernel

#print axioms selectedRowNumber_bound
#print axioms selected_pair_coverage_checked
end Agent104.DFASafety.TwentyStateLowerBound
