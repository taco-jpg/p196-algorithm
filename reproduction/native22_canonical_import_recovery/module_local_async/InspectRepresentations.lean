import Lean
open Lean
def main : IO Unit := do
  let root := "/workspace/scratch/41adaf5a294f/publication_common_repair/archives/product_witness_mismatch/"
  let (a, _) ← readModuleData (root ++ "accepted.olean")
  let (b, _) ← readModuleData (root ++ "regenerated.olean")
  IO.println s!"imports: {a.imports.map (·.module)} / {b.imports.map (·.module)}"
  IO.println s!"constant counts: {a.constants.size} / {b.constants.size}"
  IO.println s!"constant names equal: {a.constNames == b.constNames}"
  IO.println s!"extra names equal: {a.extraConstNames == b.extraConstNames}"
  for i in [:min a.constants.size b.constants.size] do
    let x := a.constants[i]!
    let y := b.constants[i]!
    if x.name != y.name || (reprStr x.type) != (reprStr y.type) || (reprStr (x.value? true)) != (reprStr (y.value? true)) then
      IO.println s!"DIFFERENCE {i}: {x.name} / {y.name}"
      IO.println s!"type equal {x.type == y.type}; value equal {x.value? true == y.value? true}"
      IO.println s!"accepted type {repr x.type}"
      IO.println s!"regenerated type {repr y.type}"
      IO.println s!"accepted value {repr (x.value? true)}"
      IO.println s!"regenerated value {repr (y.value? true)}"
  IO.println s!"extension names: {a.entries.map (·.1)}"
